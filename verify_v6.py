#!/usr/bin/env python3
# Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
"""Rebuild, audit, replay six kernels with controls, and verify the package seal."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SEAL = ROOT/'VERIFIED_SEAL.json'
REV = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
PACKAGE = 'tdoped_ic_tcount_refutation'
K = runpy.run_path(str(ROOT/'scripts/kernel_contract.py'))
CONTRACT = json.loads((ROOT/'scripts/contract.json').read_text(encoding='utf-8'))
EXPECTED_TESTS = ['pauli', 'pencil', 'obstruction', 'reserve', 'seven', 'pencil7']


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def run(*cmd):
    print('+', ' '.join(str(x) for x in cmd), flush=True)
    proc = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding='utf-8')
    # The full inventory is checked below. Keep replay transcripts compact.
    print(''.join(line for line in proc.stdout.splitlines(True) if not line.startswith('ROOT ')),
          end='', flush=True)
    proc.check_returncode()
    return proc.stdout


def sources():
    hashes = {}
    for base, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in {'.git', '.lake', '__pycache__'})
        require(not any((Path(base)/d).is_symlink() for d in dirs), 'unexpected directory symlink')
        for f in sorted(files):
            path = Path(base)/f
            rel = path.relative_to(ROOT).as_posix()
            require(not path.is_symlink() and path.is_file(), f'unsupported file: {rel}')
            if path == SEAL:
                continue
            blob = path.read_bytes()
            text = blob.decode('utf-8')
            require(chr(0x2014) not in text, f'punctuation check failed in {rel}')
            if path.suffix == '.lean':
                blocked = ('sor'+'ry', 'native'+'_decide', 'admit', 'axiom', 'implemented_by', 'unsafe')
                require(not re.search(r'\b(' + '|'.join(blocked) + r')\b|warningAsError\s+false', text),
                        f'proof policy violation in {rel}')
            hashes[rel] = hashlib.sha256(blob).hexdigest()
    return hashes


def independent():
    py = [sys.executable, '-I', '-B', '-W', 'error']
    results = {}
    def record(name, *cmd):
        out = run(*cmd)
        results[name] = hashlib.sha256(out.encode()).hexdigest()
    record('pauli', *py, 'scripts/crosscheck.py')
    record('pencil', *py, 'scripts/pencil.py')
    import tempfile
    with tempfile.TemporaryDirectory() as directory:
        for name in ('obstruction', 'reserve', 'seven', 'pencil7'):
            binary = Path(directory) / name
            run(os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
                '-Werror', f'scripts/{name}.cpp', '-o', str(binary))
            record(name, str(binary))
    return results


def digest(value):
    return hashlib.sha256(K['compact'](value)).hexdigest()


def is_hash(value):
    return isinstance(value, str) and bool(re.fullmatch('[0-9a-f]{64}', value))


def inventory(snapshot):
    required = {'LICENSE', 'README.md', 'REPORT.md', 'scripts/Audit.lean', 'lean-toolchain',
                'scripts/kernel_contract.py', 'scripts/contract.json', 'verify_v6.py'}
    require(required <= snapshot.keys(), 'missing required files')
    manifest = json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8'))
    require(manifest['name'] == PACKAGE and [p['rev'] for p in manifest['packages']
            if p['name'] == 'mathlib'] == [REV], 'manifest mismatch')
    require((ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0', 'toolchain')
    require('warningAsError = true' in (ROOT/'lakefile.toml').read_text(), 'compiler options')
    modules = sorted(f[:-5].replace('/', '.') for f in snapshot
                     if f.endswith('.lean') and not f.startswith('scripts/'))
    audit = (ROOT/'scripts/Audit.lean').read_text(encoding='utf-8')
    pinned = CONTRACT['inventory']
    require(sorted(re.findall(r'^import all (\S+)', audit, re.M)) == modules == pinned['modules'],
            'incomplete module list')
    require(re.findall(r'^#print axioms (\S+)', audit, re.M) == pinned['named_targets'], 'target drift')
    require(CONTRACT['control']['target'] == K['TARGETS'][PACKAGE] and
            CONTRACT['control']['transform'] == 'P -> Not P', 'control mismatch')
    require(CONTRACT['export']['axioms'] == sorted(K['ALLOWED']), 'axiom mismatch')
    require(is_hash(CONTRACT['export']['positive_sha256']) and
            is_hash(CONTRACT['control']['negative_sha256']) and
            CONTRACT['export']['positive_sha256'] != CONTRACT['control']['negative_sha256'],
            'control must differ from proof')
    return modules


def validate(receipt, snapshot, modules):
    require(receipt['files_sha256'] == snapshot, 'source tree does not match the seal')
    require(receipt['schema'] == 2 and receipt['package'] == PACKAGE and
            receipt['license'] == 'Apache-2.0' and receipt['lean'] == '4.36.0' and
            receipt['mathlib'] == REV and receipt['warnings_as_errors'] is True and
            receipt['permitted_axioms'] == K['ALLOWED'], 'wrong proof policy')
    require(receipt['modules_replayed'] == modules and
            receipt['declarations_audited'] == CONTRACT['inventory']['entries'], 'inventory mismatch')
    checks = receipt['independent_output_sha256']
    require(set(checks) == set(EXPECTED_TESTS) and all(map(is_hash, checks.values())), 'independent runs')
    proof = receipt['six_kernel_contract']
    require(proof['inputs'] == CONTRACT, 'contract drift')
    rows = proof['kernels']
    require(set(rows) == set(K['COMMANDS']) and len(rows) == 6, 'missing or extra kernel')
    programs = set()
    for name, spec in K['COMMANDS'].items():
        row = rows[name]
        require(row['program'] == spec[0] and is_hash(row['executable_sha256']), 'binary identity')
        programs.add(row['executable_sha256'])
        require(row['positive'] == {'exit': 0, 'verdict': 'accepted'}, 'original was not accepted')
        expected = ({'exit': 101, 'verdict': 'definitional_equality_failed'} if name == 'nanoda'
                    else {'exit': 1, 'verdict': 'declaration_type_mismatch'})
        require(row['negative'] == expected, 'control did not produce the expected kernel rejection')
    require(len(programs) == 6, 'reused kernel executable')
    body = {k: v for k, v in receipt.items() if k != 'receipt_sha256'}
    require(receipt['receipt_sha256'] == digest(body), 'receipt digest mismatch')


def self_test(receipt, snapshot, modules):
    validate(receipt, snapshot, modules)
    # Recompute the digest of each corrupted receipt so tests exercise the
    # semantic checks, not only the final checksum.
    def corrupt(field, value):
        changed = deepcopy(receipt)
        node = changed
        for key in field[:-1]:
            node = node[key]
        if value is None:
            del node[field[-1]]
        else:
            node[field[-1]] = value
        changed.pop('receipt_sha256')
        changed['receipt_sha256'] = digest(changed)
        try:
            validate(changed, snapshot, modules)
        except ValueError:
            return
        raise ValueError(f'accepted corrupted receipt: {field}')
    corrupt(['files_sha256', 'REPORT.md'], '0'*64)
    corrupt(['permitted_axioms'], [])
    corrupt(['warnings_as_errors'], False)
    corrupt(['modules_replayed'], [])
    corrupt(['independent_output_sha256'], {})
    prefix = ['six_kernel_contract']
    corrupt(prefix+['inputs', 'control', 'negative_sha256'], CONTRACT['export']['positive_sha256'])
    corrupt(prefix+['inputs', 'control', 'unchanged_proof'], -1)
    corrupt(prefix+['inputs', 'inventory', 'theorems'], 0)
    for name in K['COMMANDS']:
        path = prefix+['kernels', name]
        corrupt(path, None)
        corrupt(path+['positive', 'exit'], 1)
        corrupt(path+['negative', 'exit'], 0)
        corrupt(path+['negative', 'verdict'], 'timeout')
        for rc, text in ((1, 'parser failure'), (101, 'src/parser.rs: duplicate Expr'),
                         (-9, 'killed'), (0, 'accepted')):
            try:
                K['evidence'](name, True, rc, text, K['TARGETS'][PACKAGE])
            except ValueError:
                continue
            raise ValueError('false negative-control pass')
    print(f'SELF-TEST PASS {PACKAGE} Python {sys.version.split()[0]}: seal valid, '
          '32 altered receipts and 24 invalid diagnostics rejected', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=4, choices=range(1,5))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--record', action='store_true', help='write a seal only after full replay')
    mode.add_argument('--integrity-only', action='store_true', help='offline file and receipt checks')
    mode.add_argument('--self-test', action='store_true', help='offline receipt and failure-mode tests')
    args = ap.parse_args()
    os.environ['LEAN_NUM_THREADS'] = str(args.jobs)
    snapshot = sources()
    modules = inventory(snapshot)
    if not args.record:
        original = json.loads(SEAL.read_text(encoding='utf-8'))
        validate(original, snapshot, modules)
        if args.self_test:
            self_test(original, snapshot, modules)
            return
        if args.integrity_only:
            print('Source and seal match. No new kernel or numerical runs.')
            return
    require('version 4.36.0,' in run('lean', '--version'), 'wrong compiler')
    run('lake', '--wfail', 'build')
    log = run('lake', 'env', 'lean', f'-j{args.jobs}', '-DwarningAsError=true', 'scripts/Audit.lean')
    proof = K['replay'](ROOT, PACKAGE, log, modules, args.jobs)
    for module in modules:
        # Non-fresh replay treats the target as a prefix. Replay an umbrella
        # in a fresh environment rather than launching all children twice.
        flags = ['--fresh'] if any(m.startswith(module+'.') for m in modules) else []
        output = run('lake', 'env', 'leanchecker', '-v', *flags, module)
        require(re.search(r'^replaying ' + re.escape(module) + r'(?: with --fresh)?$', output, re.M),
                'module replay did not run: ' + module)
    tests = independent()
    require(sources() == snapshot, 'source files changed during verification')
    receipt = {'schema': 2, 'package': PACKAGE, 'license': 'Apache-2.0', 'lean': '4.36.0',
               'mathlib': REV, 'warnings_as_errors': True, 'files_sha256': snapshot,
               'permitted_axioms': K['ALLOWED'], 'declarations_audited': CONTRACT['inventory']['entries'],
               'modules_replayed': modules, 'independent_output_sha256': tests,
               'six_kernel_contract': proof}
    receipt['receipt_sha256'] = digest(receipt)
    self_test(receipt, snapshot, modules)
    if args.record:
        with tempfile.NamedTemporaryFile(mode='w', dir=ROOT/'.lake', encoding='utf-8',
                                         delete=False) as temp:
            temp.write(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
        os.chmod(temp.name, 0o644)
        os.replace(temp.name, SEAL)
    else:
        # Binary hashes identify the machine that produced the original
        # receipt. A replay on another platform may have different binaries.
        for name, row in proof['kernels'].items():
            row['executable_sha256'] = original['six_kernel_contract']['kernels'][name]['executable_sha256']
        receipt.pop('receipt_sha256')
        receipt['receipt_sha256'] = digest(receipt)
        require(receipt == original, 'full replay differs from the seal')
    print(f"PASS {PACKAGE}: {receipt['declarations_audited']} declarations, {len(modules)} modules, "
          f"{len(tests)} independent runs, 6 accepts, 6 polarity rejections")


if __name__ == '__main__':
    main()
