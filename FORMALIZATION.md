# FORMALIZATION.md: Lean 4 formalization of part of "Compact lattices of invariant subspaces"

This file is the inventory of a Lean 4 formalization of part of T. S. Tomar, "Compact lattices of invariant subspaces",
version 3 (Zenodo 10.5281/zenodo.25581438). Numbers refer to that version. The Lean project is the folder `lean/`; paths
below are relative to `lean/`. The files of this record are `FinInv/SpecCompLat*.lean` and `FinInv/CompLat*.lean`, in
the namespace `FinInv.CompLat`; the other modules come from two other Lean records (see the README).

## 1. Summary
- **Formalized** (no result has an unproved statement as a hypothesis): Theorem 1.1 and Corollary 1.2; Proposition 2.2,
  (P1) to (P5); Proposition 4.6, (a) to (e), with (d) and (e) in the form that is used later; the other steps of the
  proof as listed in §2.
- **Not formalized:** the rest of the paper; see §4.
- **Axioms.** Every theorem depends at most on `propext`, `Classical.choice` and `Quot.sound`
  (`audit/AxiomsCompLat.lean`). There is no `sorry`, no `axiom` and no `native_decide`.

## 2. Paper-to-Lean key
The statements are `def stmt_X : Prop` in `FinInv/SpecCompLat.lean` (with the definitions `IsCompactOrderedLattice`,
`latProj`, `strongLat`, `IsDetermining`, `Below`, `gridPt`, `Grid`, `FL`, `pt`), `FinInv/SpecCompLatStep.lean` (with
`cp`), `FinInv/SpecCompLatRed.lean`, `FinInv/SpecCompLatN.lean` (with `comb`) and `FinInv/SpecCompLatFull.lean` (with
`polyWOT`).

| Result | Lean statement | Lean theorem | File |
|---|---|---|---|
| **Theorem 1.1**: the next row, and for the same `T`: every operator that commutes with `T` is in the closure `𝒲(T)` of the polynomials in `T` in the weak operator topology | `stmt_theorem11_full` | `FinInv.CompLat.theorem11_full` | `FinInv/CompLatFull.lean` |
| **Theorem 1.1** without the statement on the commutant: the next row, and for the same `T`: there are no reducing subspaces except `0` and `ℓ²`, and every bounded operator `E` on `ℓ²` with `E² = E` and `ET = TE` is `0` or `1` (the statement on `E` is not in version 3 of the paper) | `stmt_theorem11_red` | `FinInv.CompLat.theorem11_red` | `FinInv/CompLatRed.lean` |
| **Theorem 1.1** without its last sentence: for every compact ordered lattice `X` with at least two elements and every nonempty, compact and connected `Σ ⊂ ℂ` there are a bounded operator `T` on `ℓ²` with `σ(T) = Σ` and an order isomorphism of `X` onto `Lat T` that is a homeomorphism, with infinite-dimensional spaces `ℋ_b ⊖ ℋ_a` for `a < b` | `stmt_theorem11` | `FinInv.CompLat.theorem11` | `FinInv/CompLatMain.lean` |
| **Corollary 1.2**: a compact topological space `X` with a partial order is order isomorphic and homeomorphic, by one map, to `Lat T` for an operator `T` on `ℓ²` if and only if `X` is a compact ordered lattice with at least two elements | `stmt_corollary12` | `FinInv.CompLat.corollary12` | `FinInv/CompLatCor.lean` |
| Introduction: the topology of `Lat T` (strong operator topology of the projections) is the topology of pointwise convergence of the distances `dist(x, N)` | `stmt_strongLat` | `FinInv.CompLat.strongLat_eq` | `FinInv/CompLatTop.lean` |
| Subsection 2.1: countably many continuous increasing functions `χ_i : X → [0,1]` with `χ_i(0) = 0`, `χ_i(1) = 1` determine the order | `stmt_functions` | `FinInv.CompLat.functions` | `FinInv/CompLatOrder.lean` |
| **Proposition 2.2**, (P1) to (P5) | `stmt_step` | `FinInv.CompLat.step` | `FinInv/CompLatStep.lean` |
| **Proposition 4.6**, (a) to (c), and (d) in the form that is used for Proposition 7.1 (see §3) | `stmt_next` | `FinInv.CompLat.next` | `FinInv/CompLatNext.lean` |
| **Proposition 4.6**, (a) to (e), with (d) and (e) in the form that is used later (see §3) | `stmt_next2` | `FinInv.CompLat.next2` | `FinInv/CompLatNNext.lean` |

The other steps of the proof, some of them in the form in which the formal proof uses them:

| Step | Lean theorem or definition (namespace `FinInv.CompLat`) | File |
|---|---|---|
| Lemma 2.1 | `exists_interp` | `FinInv/CompLatScale.lean` |
| Subsection 2.2, the lattices `ℒ(k, N)` | `finite_FL`, `nontrivial_FL`, `below_of_pt_le` | `FinInv/CompLatGrid.lean` |
| Subsection 3.1 and Lemma 3.1 (a), arrays and the change of labels | `Arr`, `exists_arr` | `FinInv/CompLatArray.lean`, `CompLatLabels.lean` |
| Lemmas 4.4 and 4.5, joining many copies | `exists_tree`, `exists_pre` | `FinInv/CompLatJoin.lean`, `CompLatNormal.lean` |
| Proposition 4.6 (d), the main step | `exists_block` | `FinInv/CompLatBlock.lean` |
| Section 5, the recursion | `Run`, `exists_run`, `exists_limit` | `FinInv/CompLatRun.lean` |
| Section 5, the limit operator with Lemma 5.1; the spectrum | `Emt.T`, `Emt.cert`, `Emt.spectrum_eq` | `FinInv/CompLatLimit.lean` |
| Lemma 6.1 and Proposition 6.2, the projections `P_z` | `level_point`, `level_pt`, `continuous_Pz`, `le_of_Hz_le`, `not_finiteDimensional_Hz`, `Hz_mem_Lat` | `FinInv/CompLatProj.lean` |
| Lemma 6.3 and Proposition 6.4 | `exists_clus`, `mem_Hz_inf`, `Pz_sup` | `FinInv/CompLatClus.lean` |
| Proposition 7.1 | `exists_pair` | `FinInv/CompLatExcl.lean` |
| Idempotents that commute with `T`, and reducing subspaces (Proposition 8.3, first sentence) | `exists_near_both`, `eq_zero_or_one_of_idem`, `eq_bot_or_top_of_reducing` | `FinInv/CompLatRed.lean` |
| Proposition 4.6 (e), the main step | `comm_e` | `FinInv/CompLatNEnd.lean` |
| Section 5, the numbers `β_n`; the recursion with part (e) | `exists_nearComm`, `exists_coefB`, `exists_run2`, `exists_limit2` | `FinInv/CompLatKLevel.lean`, `CompLatKRun.lean` |
| Lemma 8.1, with the bounds in §4 | `exists_poly_hat`, `norm_ho_S_sub_le`, `exists_poly_comb` | `FinInv/CompLatKHat.lean`, `CompLatKComm.lean` |
| Proposition 8.2: approximation on one level by `p(T)` with `‖p(T)‖ ≤ 7`; the strong convergence `p_n(T) → B`; `B ∈ 𝒲(T)` | `exists_level_poly`, `exists_seq_poly`, `mem_polyWOT` | `FinInv/CompLatKComm.lean` |
| The set `𝒲(T)` is the closure in Mathlib's weak operator topology | `mem_polyWOT_iff` | `FinInv/CompLatFull.lean` |
| End of the proof of Theorem 1.1 | `exists_eq_Hz`, `isHomeomorph_isoLat`, `normalized` (without the last sentence); `normalized_full` | `FinInv/CompLatMain.lean`, `CompLatFull.lean` |

## 3. Encoding notes
- `IsCompactOrderedLattice X` has five parts: `X` is compact and metrizable, the order is closed, and any two elements
  have a supremum and an infimum. `X` is a topological space with a partial order in an arbitrary universe; "at least
  two elements" is `Nontrivial X`.
- `Lat T` is the set of all closed subspaces `M` with `T M ⊆ M`, ordered by inclusion, and `ell2` is `ℓ²(ℕ)` over `ℂ`.
  `strongLat T` is the coarsest topology on `Lat T` such that `N ↦ P_N x` is continuous for every `x`.
- "A homeomorphism `a ↦ ℋ_a` such that `a ≤ b` if and only if `ℋ_a ⊆ ℋ_b`" is an order isomorphism `X ≃o Lat T` that is
  a homeomorphism (`IsHomeomorph`); the topology of `Lat T` is given explicitly.
- "Nonempty, compact and connected" is `IsCompact Σ` and `IsConnected Σ`; in Mathlib connected sets are nonempty.
- In Corollary 1.2 the space `X` is assumed to be compact; that it is metrizable is a part of the conclusion.
- The functions are `χ_0, χ_1, …` instead of `χ_1, χ_2, …`, and `Below χ ε a b` is the relation `a ⪯_ε b`. `ℒ(k, N)` is
  Mathlib's completion by cuts (`DedekindCut`) of the finite set of the grid points.
- In `stmt_next`, part (d) is not stated with vectors of the auxiliary space `Y` of the paper but in the form that is
  used in the proof of Proposition 7.1; see the docstring of `FinInv/SpecCompLatStep.lean`. In `stmt_next2` the last
  inequality of part (e) is stated for the range of `V`, that is, for the sum of the copies of `E`, and not for the
  larger space of the paper; this is what the proof of Proposition 8.2 uses.
- `polyWOT T` is the set `𝒲(T)`, written out: `B` belongs to it if for finitely many pairs `(x, y)` and `ε > 0` there is
  a polynomial `q` with `|⟨y, (B - q(T)) x⟩| < ε` for all these pairs. `mem_polyWOT_iff` proves that this is the closure
  of the polynomials in `T` in the weak operator topology of Mathlib.
- A closed subspace `M` is reducing for `T` if `M` and its orthogonal complement are invariant under `T`; in
  `stmt_theorem11_red` and `stmt_theorem11_full` this is `M ∈ Lat T` and `Mᗮ ∈ Lat T`. It is equivalent to the form in
  Proposition 8.3 of the paper, that the orthogonal projection onto `M` commutes with `T`.

## 4. Not formalized
- The bounds `‖p(T)‖ ≤ ‖D'‖ + 1/(n+1)` in Lemma 8.1 and `limsup ‖p_n(T)‖ ≤ 1` in Proposition 8.2; for `‖B‖ ≤ 1` the
  polynomials in the proof satisfy only `‖p_n(T)‖ ≤ 7` (`exists_level_poly`), which is enough for Theorem 1.1. Also
  (5.4) in the form of the paper, see §5, and that `q` in the first part of Lemma 8.1 is divisible by `z²`; this is not
  needed.
- The parts of the construction that the paper needs only for reflexive operators: Lemmas 2.3 and 2.4, Lemma 3.1 (b),
  Lemmas 3.2 and 3.3, and Proposition 3.4.
- Proposition 4.6 (d) and (e) in the form of the paper, with the auxiliary space `Y`; see §3.
- Proposition 4.6 (f), which the paper uses for the reducing subspaces; the formal proof does not need it.
- Property (P6) of Proposition 2.2, which the paper uses only for function spaces, and property (2.2) of the functions
  `χ_i`, which it uses only for reflexive operators.
- The second sentence of Proposition 8.3: the only operators that belong, together with their adjoints, to the closure
  of the polynomials in `T` in the weak operator topology are the multiples of the identity. (The first sentence, on
  reducing subspaces, is formalized.)
- Theorem 1.3 and Subsection 8.2 (reflexive operators), Corollary 1.4 (Kadison–Singer algebras), Corollary 1.5 and
  Section 9 (examples and questions), Theorem 1.6 and Sections 10 and 11 (function spaces).

## 5. Proof notes
The proof is that of Sections 2 to 7 and Subsection 8.1 of the paper. The main differences are these.
- **Increasing functions.** We did not find Nachbin's results in Mathlib. Mathlib's construction for Urysohn's lemma,
  with pairs of a closed set and an open upper set, gives the functions.
- **Lemma 2.1** is proved for arbitrary sets `A` and `B`, with an ultrafilter in place of the Hausdorff metric.
- **The space `E'`** of the step is the range of a linear map into a large orthogonal sum; the norm (4.3) of the paper
  is the norm there. The summand of `E'` that the paper needs only for Proposition 4.6 (e) and (f), that is, for the
  commutant and for the reducing subspaces, is left out there and added afterwards for (e), see below. In the
  coordinates that belong to an array, the projections onto rows and columns keep some copies and drop the others.
- **Lemma 4.4** (joining two copies), in the form that is used, is a case of `exists_lift_high` in
  `FinInv/ContLatLift.lean`, for a level with one block.
- **The normal part** is added to the blocks one point of `Σ` at a time, and in the recursion only one point in every
  second step; the paper adds in every second step a finite set of points at once.
- **The recursion** uses one sequence `λ_n` in place of the numbers `Λ_n`, `δ_n`, `ε_n`, `ϱ_n` and `η_n` of the paper;
  `λ_n` is chosen when the space `E_n` is known.
- **The end of the proof.** The existence of least and greatest elements of certain closed sets replaces the convergence
  of monotone nets.
- **The summand for part (e).** To the level that `next` returns the space `W ⊕ W` is added, `W = ℂ^I` with `I` the set
  of the blocks; the new generator of the block `p` is `(w_p, 0)` with `w_p = t δ_p + ∑_q δ_q` for a small `t > 0`. Its
  norm is not that of the paper.
- **The commutant.** Instead of (5.4) the numbers `b₀`, `b₁` and the norm of `G` are bounded for operators
  `b₀ + b₁ S_n + G` of norm at most `2` (`CoefB`): `b₀` is an eigenvalue, and `b₁` is a coordinate of the image of a
  generator. The second recursion uses the same type `Run`, so that all results on the limit operator apply to it.
- **Reducing subspaces.** The paper uses Proposition 4.6 (f). Here one vector `w ≠ 0` of the block `(⊤, ⊥)` of `E_n`,
  for large odd `n`, is almost in `ℋ_a` and in `ℋ_b`, if `a` and `b` are given and not `0`. If `E` is a bounded
  idempotent that commutes with `T`, then its range and its kernel are spaces `ℋ_a` and `ℋ_b`; if both are not `0`, then
  `w` is almost in both for large `n`, which is impossible because `E` is bounded. For a reducing subspace the same
  argument is used with `M` and its orthogonal complement.
- The small polynomials on `Σ`, the nilpotent operators close to diagonal ones and the pattern of the proofs for the
  limit operator are taken from the modules of the two other records that are included here.

## 6. Checks and audits
- **Build:** the project is set up to build with `lake build` (default target `CompLat`). The verification of this
  release compiled every module (the 166 modules of `FinInv/` and `ISP/` and the root `CompLat.lean`) from source with
  `lean` in dependency order, into an empty build directory, with Lean 4 v4.35.0, the lakefile's options and Mathlib
  v4.35.0 (pinned in `lean-toolchain` and `lake-manifest.json`); `lake` itself was not run in that verification.
- **Axioms:** `audit/AxiomsCompLat.lean` (e.g. `lake env lean audit/AxiomsCompLat.lean`) prints the axioms of 47
  theorems, the 9 of the first table in §2 and 38 theorems about the steps of the proof, and checks, by `example`, that
  each of the first ones proves its statement.
- **Audits:** independent reviews compared the statements with the paper and read all 40 files of this record in full.
  They found no error in a statement or a proof, and their corrections to the documentation are applied. The modules of
  the other records were not read again in full; for them see the `FORMALIZATION.md`, §6, of those records.
