# Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
"""Check one complete logical export with the six Lean 4.36.0 checkers.

Only the goal of the last theorem changes in the negative stream. No
source mutation, unproved constant, truncated proof or parser failure is
used as a negative control. All proof and definition dependencies remain.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
PRIMITIVES = ('Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound '
              'Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble '
              'Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat '
              'List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam '
              'outParam Not True.intro').split()
COMMANDS = {
    'Lean default': ('leanchecker', '--from-export'),
    'Lean paranoid': ('leanchecker-paranoid', '--from-export'),
    'lean4lean': ('lean4lean', '--import'),
    'nanoda': ('nanoda_bin',),
    'con-leche': ('con-leche', '--verified'),
    'con-ron': ('con-ron', '--verified'),
}
TARGETS = {
    'tdoped_ic_tcount_refutation': 'TDopedIC.sharp_t_budget',
    'flag_barcode_turan': 'FlagBarcode.peak_attained',
    'cyclic_quadratization': 'CyclicQuadratization.Search.order_two',
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as handle:
        for chunk in iter(lambda: handle.read(1024*1024), b''):
            h.update(chunk)
    return h.hexdigest()


def compact(obj):
    return json.dumps(obj, separators=(',', ':'), sort_keys=True).encode('utf-8') + b'\n'


def parse_inventory(log, modules, target):
    rows = sorted(re.findall(r'^ROOT (\S+) (compiler|thm|decl) (\S+)$', log, re.M))
    total = re.search(r'Checked (\d+) declarations in (\d+) modules against', log)
    require(total and len(rows) == int(total[1]) and len(modules) == int(total[2]),
            'incomplete declaration inventory')
    require(all(m in modules for m, _, _ in rows), 'unexpected module in inventory')
    runtime = sorted(n for _, k, n in rows if k == 'compiler')
    logical = {n for _, k, n in rows if k != 'compiler'}
    theorems = {n for _, k, n in rows if k == 'thm'}
    require(target in theorems and not logical.intersection(runtime), 'invalid logical roots')
    metadata = {'modules': modules, 'entries': len(rows), 'logical_roots': len(logical),
                'theorems': len(theorems), 'compiler_only': runtime,
                'root_inventory_sha256': hashlib.sha256(compact(rows)).hexdigest()}
    return metadata, logical, theorems


def scan_export(path, roots, theorems, target):
    names = {0: ''}
    declarations, thms, axioms = set(), set(), []
    not_id = not_expr = last_expr = None
    header = None
    with path.open('rb') as lines:
        for raw in lines:
            if raw.startswith(b'{"meta":'):
                header = json.loads(raw)['meta']
            elif raw.startswith(b'{"in":'):
                rec = json.loads(raw)
                part = rec.get('str') or rec['num']
                pre = names[part['pre']]
                name = (pre + '.' if pre else '') + part.get('str', str(part.get('i')))
                names[rec['in']] = name
                if name == 'Not':
                    not_id = rec['in']
            elif raw.startswith((b'{"thm":', b'{"def":', b'{"axiom":', b'{"opaque":',
                                 b'{"quot":', b'{"inductive":')):
                kind, info = next(iter(json.loads(raw).items()))
                if kind == 'inductive':
                    for key in ('types', 'ctors', 'recs'):
                        for item in info[key]:
                            require(not item.get('isUnsafe'), 'unsafe inductive dependency')
                            declarations.add(names[item['name']])
                    continue
                name = names[info['name']]
                require(not info.get('isUnsafe') and info.get('safety', 'safe') == 'safe',
                        'nonlogical dependency: ' + name)
                declarations.add(name)
                if kind == 'thm':
                    thms.add(name)
                if kind == 'axiom':
                    axioms.append(name)
            if not_expr is None and not_id is not None and raw.startswith(b'{"const":'):
                rec = json.loads(raw)
                if rec['const'] == {'name': not_id, 'us': []}:
                    not_expr = rec['ie']
            if b'"ie":' in raw:
                last_expr = int(raw.split(b'"ie":', 1)[1].split(b',', 1)[0].split(b'}', 1)[0])
    require(header and header['lean']['version'] == '4.36.0' and
            header['format']['version'] == '3.1.0', 'wrong export version')
    require(not_expr and last_expr and roots <= declarations and theorems <= thms,
            'incomplete exported proof closure')
    require(sorted(axioms) == sorted(ALLOWED), 'axioms outside the fixed contract')
    tail = json.loads(raw)
    require('thm' in tail and names[tail['thm']['name']] == target, 'wrong final theorem')
    result = {'version': header, 'constants_in_closure': len(declarations),
              'theorems_in_closure': len(thms), 'axioms': sorted(axioms),
              'positive_sha256': sha(path)}
    return result, (raw, tail, not_expr, last_expr)


def reverse_goal(positive, negative, tail, target):
    raw, record, not_expr, last_expr = tail
    theorem = record['thm']
    before, proof = theorem['type'], theorem['value']
    # Reuse an interned application if present. In particular, the ODE
    # proof by contradiction already contains its negated goal.
    app = {'arg': before, 'fn': not_expr}
    marker = b'"app":' + compact(app).strip()
    after = None
    with positive.open('rb') as inp:
        for line in inp:
            if marker in line:
                node = json.loads(line)
                if node.get('app') == app:
                    after = node['ie']
                    break
    reused = after is not None
    prefix = positive.stat().st_size - len(raw)
    with positive.open('rb') as inp, negative.open('wb') as out:
        remaining = prefix
        while remaining:
            block = inp.read(min(1024*1024, remaining))
            require(block, 'short export')
            out.write(block)
            remaining -= len(block)
        require(inp.read() == raw, 'unexpected export suffix')
        if not reused:
            after = last_expr + 1
            out.write(compact({'app': app, 'ie': after}))
        theorem['type'] = after
        out.write(compact(record))
    require(before != after and theorem['value'] == proof, 'polarity did not change')
    require(dict(theorem, type=before) == json.loads(raw)['thm'], 'changed more than the goal')
    return {'target': target, 'transform': 'P -> Not P', 'type_before': before,
            'type_after': after, 'unchanged_proof': proof, 'reused_expression': reused,
            'identical_prefix_bytes': prefix, 'negative_sha256': sha(negative)}


def evidence(name, negative, rc, text, target):
    if not negative:
        require(rc == 0, name + ' failed on the original proof')
        if name in ('Lean default', 'Lean paranoid'):
            ok = 'kernel accepts the solution' in text
        elif name == 'lean4lean':
            ok = bool(re.search(r'^checked [1-9]\d* declarations$', text, re.M))
        elif name == 'nanoda':
            ok = not text.strip()
        else:
            ok = bool(re.search(re.escape(name) + r': accepted [1-9]\d* declarations \(--verified\)', text))
        require(ok, name + ' missing positive verdict')
        return 'accepted'
    # A signal, generic failure, malformed input or unsupported declaration
    # is not evidence of proof rejection. Require checker-specific diagnostics.
    if name == 'nanoda':
        require(rc == 101 and 'src/tc.rs:' in text and 'assertion failed: self.def_eq(u, v)' in text
                and 'src/parser.rs' not in text, 'nanoda did not reject by definitional equality')
        return 'definitional_equality_failed'
    require(rc == 1 and target in text, name + ' did not identify the negative target')
    if name in ('con-leche', 'con-ron'):
        require('type mismatch in ' in text and '(--verified)' in text and
                ('rejected:' in text or 'invalid:' in text), name + ' missing verified rejection')
    else:
        mismatch = "declaration type mismatch, '" + target + "' has type"
        require(mismatch in text and 'but it is expected to have type' in text,
                name + ' missing target-specific type mismatch')
        # The default pretty printer may lack an imported notation. The
        # changed type is checked structurally above, not by formatting.
        require(re.search(r'\bNot\s', text) or (name == 'Lean default' and
                'failed to pretty print expression' in text), name + ' missing goal diagnostic')
    return 'declaration_type_mismatch'


def run_checks(directory, binary, jobs, target, positive, negative):
    results = {}
    for name, spec in COMMANDS.items():
        program = binary / spec[0]
        row = {'program': spec[0], 'executable_sha256': sha(program)}
        for is_bad, stream in ((False, positive), (True, negative)):
            label = 'negative' if is_bad else 'positive'
            cmd = [str(program), *spec[1:]]
            if name == 'nanoda':
                config = {'use_stdin': False, 'export_file_path': str(stream),
                          'permitted_axioms': ALLOWED, 'unpermitted_axiom_hard_error': True,
                          'num_threads': jobs, 'nat_extension': True, 'string_extension': True}
                path = directory/'nanoda.json'
                path.write_bytes(compact(config))
                cmd.append(str(path))
            else:
                if name in ('con-leche', 'con-ron'):
                    cmd.append(f'--jobs={jobs}')
                cmd.append(str(stream))
            print(f'Checking {name}: {label}', flush=True)
            proc = subprocess.run(cmd, cwd=directory, capture_output=True, timeout=7200,
                                  env=dict(os.environ, LEAN_NUM_THREADS=str(jobs), LC_ALL='C'))
            text = (proc.stdout + proc.stderr).decode('utf-8', 'replace')
            try:
                verdict = evidence(name, is_bad, proc.returncode, text, target)
            except ValueError:
                print(text[-4096:], file=sys.stderr)
                raise
            row[label] = {'exit': proc.returncode, 'verdict': verdict}
            print(f'VERDICT {name} {label} exit={proc.returncode} {verdict}', flush=True)
        results[name] = row
    require(len({row['executable_sha256'] for row in results.values()}) == 6,
            'kernel binaries must be distinct')
    return results


def replay(root, package, log, modules, jobs):
    target = TARGETS[package]
    inventory, roots, theorems = parse_inventory(log, modules, target)
    audit = (root/'scripts/Audit.lean').read_text(encoding='utf-8')
    public = re.findall(r'^#print axioms (\S+)$', audit, re.M)
    require(set(public) <= theorems and target in public, 'missing audited targets')
    inventory['named_targets'] = public
    binary = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=root, text=True).strip())/'bin'
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        positive, negative = directory/'full.ndjson', directory/'negative.ndjson'
        with positive.open('wb') as out:
            subprocess.run(['lake', 'env', str(binary/'leanexport'), *modules, '--', *PRIMITIVES,
                            *sorted(roots - {target}), target], cwd=root, stdout=out, check=True)
        data, tail = scan_export(positive, roots, theorems, target)
        control = reverse_goal(positive, negative, tail, target)
        inputs = {'inventory': inventory, 'export': data, 'control': control}
        reference = json.loads((root/'scripts/contract.json').read_text(encoding='utf-8'))
        require(inputs == reference, 'proof export or polarity control differs from pinned contract')
        print('EXPORT', data['positive_sha256'], 'CONTROL', control['negative_sha256'], flush=True)
        results = run_checks(directory, binary, jobs, target, positive, negative)
        require(sha(positive) == data['positive_sha256'] and sha(negative) == control['negative_sha256'],
                'an input stream changed during checking')
        return {'inputs': inputs, 'kernels': results}
