# T-count thresholds: circuits, covers and a finite obstruction

Tonerio Research (@tonerio) · Apache-2.0

## 1. Statement and scope

In the single-setting model of Lo Monaco et al. [1], define `Achievable n t` to mean that some number of zero ancillas and some well-formed circuit with exactly `t` T gates give informational completeness. The permitted generators are H, S, T and CNOT on distinct control and target wires. The POVM is complete in the sense that its complex linear span is the full matrix algebra. This is not a model with several settings or adaptive measurements. `TDopedIC/Defs.lean` contains the matrices, compression and predicate.

There are two distinct thresholds:

1. `minimumT n` is the true minimum. It is a finite binary search with a proved upper cutoff, and `exact_t_count` proves its validity. `firstBreak` is the first `n` with `minimumT n < 2n`. Its numerical evaluation remains open in this package. The independent search below rules out `n ≤ 7`; the Lean upper bound is 37.
2. `recBound t (t-n) = 0` is a sufficient certificate when `n ≤ t`. Its first success below `2n` is **exactly** `(37,73)` in both coordinates. Failure of this test is not a lower bound on a general circuit.

The Lean claims in Sections 2 and 3 are checked by `scripts/Audit.lean`. The finite obstruction in Section 4 uses mathematical reductions and executable integer searches; the searches are not Lean proofs.

## 2. Eliminating the unbounded circuit quantifiers

Let `V_t = F₂^t × F₂^t` have pairing `ω((x,z),(x',z')) = x·z' + z·x'`. A good word has local symbols `I,X,Y` only: `z_i=1` implies `x_i=1`. Let `G_t` be this set of size `3^t`.

**Equivalent tests.** `achievable_iff_labels`, `achievable_iff_cover` and `achievable_iff_selected` give three alternatives to the circuit definition:

* A map `f : V_n → G_t` preserves all pairings. It need not be linear.
* `t ≥ n` and there is an isotropic subspace `L ≤ V_t` of dimension `t-n` with `L^⊥ ⊆ G_t + L`.
* A binary `n × t` matrix `U` and a symmetric binary `t × t` matrix `M` pass the test: for every `x,z ∈ F₂^n` there is `e ∈ F₂^t` with `Ue=x` and `(Uᵀz+Me)_j=1` whenever `e_j=1`. `Small.firstPair` selects a passing pair if one exists, by searching in a fixed bit order.

Here is the proof chain.

1. **Backward propagation** (`Propagation.lean`). Initially diagonal measurement projectors lie in the span of Z Paulis. Conjugating a Pauli backwards through H, S or CNOT preserves its commutation pairing. A T gate at wire `i` has a second possible term, toggling the Z bit only when the X bit is one. Append `(x_i,v)` to a tag, with `v` the branch bit. This is a good symbol. For two paths the new pairing contribution `x_i v' + v x'_i` is exactly the change of physical pairing. Induction tracks all measurement projectors in one tagged span. This proof applies to arbitrary well-formed circuits, not only the construction in this package.
2. **Compression** (`Compress.lean`). Restriction to the zero-ancilla submatrix kills terms with an X bit on an ancilla. Every surviving label loses zero pairing contribution there. Informational completeness forces all `4^n` data Pauli labels to occur: the dimension of the operator space is `4^n`, and the span dimension is bounded by the number of distinct labels. Choosing one surviving tag for each gives `f`.
3. **Isotropic extension** (`Isometry.lean`). The graph of `f` is pairwise orthogonal for the direct sum form. Extend it to a maximal such set, hence a self-orthogonal subspace `W = W^⊥`. Projection to `V_n` is onto and projection to `V_t` is injective by nondegeneracy. The physical labels above logical zero form `L`; the physical projection is exactly `L^⊥`. Rank-nullity and duality give `dim L = t-n`. Each fiber contains the good label supplied by `f`.
4. **Binary normal form** (`Symplectic.lean`). Local shears `(x_j,z_j) ↦ (x_j,z_j+x_j)` preserve goodness and pairing and can make the Z projection injective on `L`. Write the transformed space as `{(Me,e): e ∈ ker U}`. Isotropy permits a symmetric extension `M`. The cover now gives the matrix test.
5. **Synthesis** (`Circuit.lean`, `Small.lean`). A Pauli-T gadget per column, followed by readout, puts every data Pauli in the effective POVM span. The smaller circuit retains one ancilla register instead of two: the discarded register contributes zero Z labels to the relevant pairings, and the retained pivot alone distinguishes the unwanted branch under compression. `normalize_ic` gives a replacement at exactly the same T count using `t` ancillas. The selector is finite but not practical to expand at `(37,73)`; correctness does not depend on actually executing that large search.

The label criterion is closed under direct sums and padding by good zero coordinates. A two-site encoding of one logical qubit gives the universal upper bound `2n`. Hence the true threshold is the least `t` in `0..2n` for which the deterministic binary test succeeds. This proves a necessary and sufficient finite budget test, not an elementary closed expression for its value. Restriction of the logical labels proves monotonicity in `n`. Subadditivity then implies that a strict saving persists, and the first saving is at most two gates.

## 3. Rates and the averaging boundary

**Two-symbol boxes.** Any pairing-preserving map is injective by nondegeneracy, giving the elementary `4^n ≤ 3^t` (`Achievable.volume`). A sharper count uses its pairing structure, not just injectivity. Form a box by deleting one letter of `{I,X,Y}` at each site. There are `3^t` boxes and each good word belongs to `2^t` of them.

Fix a nonempty box preimage `S` under `f` and take `a ∈ S`. For `x,y ∈ S` the three local letters of `f(x),f(y),f(a)` use at most two symbols. At every site either a translated difference is zero, or the two translated differences coincide. Their local symplectic pairing is therefore zero. Summing and expanding bilinearly gives

$$\omega(x+a,y+a)=\omega(f(x)+f(a),f(y)+f(a))=0.$$

This step uses pair preservation four times, not linearity of `f`. Hence `S+a` is pairwise orthogonal and has size at most `2^n`. In `Boxes.lean`, `affine_bound` obtains that maximum directly from character orthogonality: the sum of the symplectic signs on the translated set is `|S|²` and is bounded by `2^n |S|`. Double counting gives

$$4^n 2^t\le 3^t 2^n,\qquad 2^{n+t}\le3^t.$$

`Achievable.capacity` and `Achievable.rate` apply this to arbitrary circuits. In particular, the new lower bound alone excludes a saving for `n=1,2,3` (`first_three`). It does not suffice at `(4,7)`, where `2048 < 2187`.

**Matching limit.** Fekete's lemma applied to the true cost sequence, the box bound and the averaging upper bound give

$$\lim_{n\to\infty}\tau(n)/n = \inf_{n\ge 1}\tau(n)/n = \log(2)/\log(3/2) = 1.709511\ldots.$$

`optimalRate_eq`, `tendsto_minimumT_exact` and `sharp_t_budget` prove this for the original circuit predicate. A strict eventual linear budget `t < c n` is possible exactly for `c` above this constant. The finite ceiling of the rate bound need not be attained. There is also a fully explicit, nonasymptotic sandwich. Let `ρ = log(2)/log(3/2)`. For `n ≥ 40`, `minimumT_sandwich` in `FiniteBudget.lean` gives

$$\rho n\le\tau(n)\le\left\lceil\rho\left(n+\lfloor\log_2(4n)\rfloor+9\right)\right\rceil.$$

The constructive half uses the integer implication `t ≥ 40` and `2^(t+n+floor(log₂(2t))+9) ≤ 3^t` imply `Achievable n t`. For small and moderate sizes the actual recurrence or the independent two-gate construction can do better.

For the upper bound put `B_0=4^t-3^t`, and at step `k` write `s=2^(t-k)`. Symplectic character orthogonality and averaging give the integer recurrence

$$B_{k+1}=\left\lfloor\frac{B_k^2+(s-2)B_k}{4(s^2-1)}\right\rfloor.$$

`exists_covering_isotropic` controls the uncovered cosets. The normalized recurrence has an initial near-doubling of the covered fraction, a bounded transition, and a squaring phase for the uncovered fraction. `asymptotic_recBound_zero` gives eventual success for each slope above `log(2)/log(3/2)`.

Conversely `Threshold.lean` proves `2 B_k ≤ 4^(t-k) + 4 B_(k+1)` for `t-k ≥ 2`, accounting for the floor by parity. Iteration gives `2^k (4^(t-k)-B_k) ≤ 3^t` for `k<t`. A successful certificate at positive `n` therefore requires `2^(t+n) ≤ 3^t`. `recBound_budget_iff` matches the upper rate exactly **for this certificate**. For `t<2n` the largest possible index `t-n` at fixed `t` is `floor((t-1)/2)`. Zero is absorbing. Kernel reduction of the 72 frontier tests and the witness at 73 proves `first_recBound_violation`. The frontier at `t=71` still has value 40.

### Finite single-register certificates

| Inputs | T gates | Ancillas | Lean theorem |
|---:|---:|---:|---|
| 37 | 73 | 73 | `Small.smallCircuit_spec` |
| 109 | 199 | 199 | `ic_109_199` |
| 200 | 356 | 356 | `ic_200_356` |
| 1,000 | 1,728 | 1,728 | `ic_1000_1728` |

The 109-input certificate saves another gate compared with the 200-gate example. The 1,000-input example is within 0.019 gates per input of the limiting constant. These are upper bounds, not claims of finite optimality. The kernel evaluates the recursion and verifies the circuit selector's specification, not an exponentially long list of binary matrix trials.

## 4. Executable exclusion through seven data qubits

By upward closure it suffices to exclude `t=2n-1`. Set `k=t-n=n-1`. For `n=1` the universal volume bound already suffices. Parametrize the isotropic space by `r ∈ F₂^k`. Site `j` of its word has coordinates `(a_j·r,b_j·r)`. Collectively the forms span the dual, and isotropy is `Σ a_j ∧ b_j = 0`. A zero site immediately fails: put the forbidden Z there and identity elsewhere.

### 4.1 The obstruction is a cover by forbidden events

Choose a physical word `y` with local bits `(x_j,z_j)`. Its syndrome contributions are `s_j=a_j z_j + b_j x_j`, and it belongs to `L^⊥` iff `Σ s_j=0`. It refutes the covering property iff every `r` gives Z at some site of `y+L(r)`. Set `p_j=a_j+s_j`. The required sum of the `p_j` is `A=Σ a_j`.

* At a rank-two site with plane `P=span(a,b)`, every `p ∈ P` is attainable. The forbidden tile is exactly `{r: a(b·r)+b(a·r)=p}` by independence. The linear map is basis-independent over `F₂`. The four tiles partition the parameter space.
* At a rank-one site with line generator `u`, `p=0` permits either affine half `u·r=0` or `1`, and `p=u` permits the empty event. This follows by writing `(a,b)` as `(u,0)`, `(0,u)` or `(u,u)`.

For `1 ≤ k ≤ 4`, `scripts/obstruction.cpp` enumerates sorted multisets of lines and planes with zero exterior sum. It keeps at least the lexicographically least representative under `GL(k,2)`: any map fixing the earlier columns pointwise must not decrease the next one. It may retain duplicates. For every retained multiset it checks that unions covering the entire parameter space realize every possible target `A` (a nonzero element at each plane and zero or `u` at each line). This excludes the original good-word cover. `scripts/crosscheck.py` also checks the unreduced local Pauli choices directly for `k=1,2`.

| `n` | `t` | Column types | Multisets tested after pruning | Unexcluded |
|---:|---:|---:|---:|---:|
| 2 | 3 | 1 | 1 | 0 |
| 3 | 5 | 4 | 16 | 0 |
| 4 | 7 | 14 | 732 | 0 |
| 5 | 9 | 50 | 195,108 | 0 |

### 4.2 Five-dimensional parameter space

At `n=6,t=11`, set aside a **reserve** of columns spanning the dual. After the other columns have covered all 32 parameters, the reserve can realize any remaining sum of offsets because each column permits its entire linear space of costs. Its tiles do not have to do any covering. The following cases exhaust the possibilities.

**Two disjoint planes** (intersection zero). They span dimension four; a third column gives a spanning reserve. Consider the eight remaining columns. Any line may be refined to a plane containing it: each plane tile is contained in an allowed half for that line. `scripts/reserve.cpp` checks eight-plane multisets up to the following reductions. If a plane repeats, put a repeated plane first. Otherwise put a meeting pair first whenever there is one; in the remaining case impose pairwise disjointness. Normalize the first plane to the span of 1 and 2 in bit notation. The stabilizer has 64,512 elements. A meeting pair can be put at indices 0 and 1, since all distinct meeting pairs are equivalent. Among normalized sorted representatives apply the pointwise prefix test. For the tile choices center the first tile at zero by translating the parameter. The search visits 29,851,831 residual multisets and finds 37 exceptions to unconstrained coverage. For each exception:

* Replacing any one plane by any contained line enables a cover. Further replacements only enlarge the available tiles. Thus an actual exception contains no lines.
* Enumerate all spanning triples with the necessary exterior sum. In all 23,680 tested completions an alternative spanning triple leaves eight columns that do cover. Counts include any duplicates from the orbit reduction.

**Pairwise meeting planes.** Either all share a line, or all lie in one three-space. Indeed, take two distinct meeting planes. A third missing their common line is generated by its intersections with them and lies in their sum. Any further plane outside that sum would have to meet the first two in their common line and could not meet the third. Repeated copies of just one plane have a common line.

A useful small check is that five planes in a three-dimensional dual always admit translates covering the eight parameters. The seven possible annihilator directions give the 462 multisets checked by `scripts/pencil.py`. The same conclusion holds for forms of rank at most two restricted to an affine space of dimension at most three: a zero-rank site can cover the whole restriction, a line may be refined, and dummy coordinates may be added. Consequently seven residual sites with at least two lines suffice in dimension five: take opposite halves if the lines coincide; otherwise their uncovered intersection has dimension three.

If the planes span a three-space with no common line, reserve two distinct planes and two independent complementary lines. Of the seven remaining sites either at least two are lines, as above, or at least six planes lie in the three-space and the small check applies. With only rank-one sites, reserve a basis of five. The six remaining forms are dependent, so choose the complementary half-equations inconsistently and obtain a cover.

**Common line `a`.** Write each plane as `span(a,b_i)` and work with the nonzero images of `b_i` modulo `a`. If they span rank `r`, reserve `r` basis planes and `4-r` lines to complete the span. Unless at least two residual lines remain, the number `m` of residual planes is six or seven. Normalize the basis to the unit vectors. Isotropy says that the XOR of the residual quotient vectors equals the XOR of the basis. Two disjoint dependent subfamilies of quotient vectors suffice: assign one to each half of `a·x`, and in each half choose tile equations whose complementary equations are inconsistent along the dependence. `scripts/pencil.py` checks every normalized residual multiset and, if needed, changes the reserved basis among the same planes.

For `m=6,r=4` one line remains. Use its half first. If it is `a`, the residual problem is six hyperplanes in dimension four. Otherwise quotient also by the nonzero image of the line; the script tests all 15 possibilities. A zero projected vector covers an entire half of the remaining `a` partition, and the other five vectors are dependent. For `r<4` the basis check succeeds without using the remaining line. The spanning requirement survives each basis change because the span of the planes is unchanged. No unresolved instance remains.

### 4.3 Six-dimensional parameter space: seven data qubits

Now `t=13`. Call planes independent when their sum is direct. Define the matching size to be the largest number of independent rank-two sites. The reserve principle of Section 4.2 still applies: once a set of unrestricted tiles covers the parameter space, a disjoint reserve spanning the entire dual can set the total cost arbitrarily. A line can be enlarged to a plane **only for testing unconstrained coverage**, because a chosen plane tile lies inside a permitted line tile.

**Three independent planes.** Reserve them. The other ten sites always admit a cover. Refine any lines among the ten to planes. `scripts/seven.cpp` verifies the cases of three or two independent planes in the resulting ten-plane family. If no two are disjoint, either all lie in a three-space, where five suffice, or they share a line. In the latter case ten nonzero quotient vectors live in dimension at most five. There are `1+10+45` subsets of size at most two but only 32 possible sums. A collision gives a dependence of length at most four and leaves at least six vectors, hence a disjoint dependence. The two dependences cover the two halves as in Section 4.2.

**Two independent planes but no three.** Reserve a disjoint pair and extend its span from four dimensions to six by adding two sites. Each extra site increases the rank by one, since an increase by two at the first extension would give an independent triple. The remaining nine columns have exterior sum of rank **four**. To see this, form the `6 × 8` matrix `A` whose pairs of columns are the reserve forms, allowing a zero second column for a line. Its two-dimensional kernel projects to each of the four coordinate pairs with rank at most one: deleting that site leaves rank at most five on the other six columns. Hence the kernel is isotropic for the direct sum `J` of the two-by-two exchange forms. The image of `J Aᵀ` is the symplectic orthogonal of `ker A`, and contains `ker A`. Thus `A J Aᵀ` has rank `6-2=4`. Isotropy of the full word makes the residual exterior sum the same matrix. In particular the remaining planes contain a disjoint pair, since a pencil or a three-space has alternating sum of rank at most two.

If there are two residual lines, either they admit opposite halves or their uncovered intersection has dimension four. The other seven sites suffice: `scripts/pencil7.cpp` verifies seven planes in four dimensions, normalizing the first tile by linear equivalence and translation, then testing 3,838,380 multisets of the other six. Restriction to a smaller affine space, projection to lower rank, and refinement of line sites are handled as in the three-dimensional test.

This leaves nine sites with a disjoint pair, no independent triple and at most one line. The following is the enumeration in `scripts/seven.cpp`.

1. Normalize an independent pair or triple of anchor planes to consecutive coordinate pairs. Their chosen tiles may all be centered at zero simultaneously by translation. Sort the other sites and insist that no element of the pointwise prefix stabilizer decreases the next site. The anchor groups have sizes 55,296 for the ordered pair and 1,296 for the triple including block permutations. In the two-anchor case disallow any independent triple. A sorted orbit minimum survives every such test.
2. Store uncovered point sets as 64-bit masks. When `r` sites remain, at most `r` uncovered points can always be finished one at a time. For a mask of size `r+1`, any future site whose tile can hit two of these points also guarantees success. This happens precisely when its kernel contains the difference of a pair. The test is valid for all future sites, not just the next one. A tile that hits nothing is dominated by one that does. These same reductions prove the ten-plane check above, without any isotropy assumption on the ten.
3. There are 93,036 surviving nine-site representations before isomorphism reduction. Match sites and extend a partial linear bijection of the vectors in both directions to merge only explicitly isomorphic cases. Profile comparisons merely reject possible matches. There are 859 classes; 797 have exterior sum of rank four.
4. For each such class enumerate a disjoint pair and another unordered pair as the possible reserve. Match the XOR of their wedges to the residual sum, require full span and reject independent triples throughout the thirteen sites. All 22,775,552 resulting completions (with possible duplicates) admit a **single exchange**: swap a reserve site with a residual site, keep the new reserve spanning, and check that the other nine admit a cover. A cached result for one replacement depends only on the residual row, the incoming site and the outgoing position.

**Matching size at most one.** If all sites are lines, reserve a basis, leaving seven dependent forms. If the planes are not a pencil, they lie in one three-space. Reserve two distinct planes and three complementary lines. Of the eight residual sites, either at least five are planes in the three-space or at least three are lines. In the latter case use an inconsistent set of complementary half-equations if dependent, or reduce to five sites on an affine three-space if independent.

In a pencil let `r` be the rank of the plane forms modulo the common line. Reserve `r` basis planes and `5-r` lines. As above, three or more residual lines suffice. Otherwise `m=6,7,8` planes remain with `8-m` lines. Activate those lines and restrict to their uncovered affine intersection. Dependent lines can finish the cover immediately. If the common form becomes constant, the remaining hyperplanes suffice by dependence. Otherwise the quotient vectors of the planes project to rank at most `d = min(r,m-3)`. It is sufficient to check all kernels of dimension `r-d` in the original quotient span, since further projection preserves dependencies. This kernel dimension is zero, one, or two. `scripts/pencil7.cpp` fixes a quotient basis, uses isotropy to determine the last vector of each sorted residual multiset, and checks all these projections. It finds two disjoint dependences, changing the reserved basis if necessary. A zero projected vector can cover a whole half. The remaining vectors in this case, or after a repeated pair, outnumber `d`, enough for the other half. Changing the plane basis does not change the span of the reserve.

**Conclusion of the executable argument:** `τ(n)=2n` for `1≤n≤7`. Combined with the formal upper construction, `8 ≤ firstBreak ≤ 37`. This does not assert that either endpoint is attained. In particular `(4,7)` passes the volume inequality but fails the exact cover test. The executable argument can be repeated with another C++17 compiler by setting `CXX`.

## Reference

[1] Lo Monaco, Lorenzo, Ferraro, Paternostro, Palma and Innocenti. *The non-stabilizerness cost of quantum state estimation*. [arXiv:2510.00157v2](https://arxiv.org/abs/2510.00157v2), Theorems 4 and 5 and Conjecture 2.
