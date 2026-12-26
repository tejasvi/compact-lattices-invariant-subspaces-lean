# Lean 4 formalization of part of "Compact lattices of invariant subspaces"

**Changes.** Version 2 adds Theorem 1.3, Corollaries 1.4 and 1.5, Theorem 8.4 and Proposition 9.5, in 24 new files. The
other Lean modules are those of version 1, unchanged, except the root module and the file with the axiom checks.

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of part of T. S. Tomar, "Compact lattices of invariant subspaces", version 3
(Zenodo 10.5281/zenodo.25581438, all versions: 10.5281/zenodo.25559487; `main.tex` sha256
`eaaf3ff17ce2e0bb062396bafbc3e1b6232b623887624140bb0f080c2a72651e`, `main.pdf` sha256
`2e28ae80f41ed81c086480907e369ab60835986a18f43683cd0e21062bfca6d5`). Numbers refer to that version.

By a *compact ordered lattice* the paper means a compact metrizable space `X` with a closed partial order such that any
two elements of `X` have a supremum and an infimum; the lattice operations need not be continuous. For a bounded
operator `T` on `ℓ²` let `Lat T` be the lattice of its closed invariant subspaces, with the strong operator topology of
the orthogonal projections onto them.

**Theorem 1.1** is formalized: let `X` be a compact ordered lattice with at least two elements, and let `Σ ⊂ ℂ` be
nonempty, compact and connected. Then there are a bounded operator `T` on `ℓ²` with `σ(T) = Σ` and a homeomorphism
`a ↦ ℋ_a` of `X` onto `Lat T` such that `a ≤ b` if and only if `ℋ_a ⊆ ℋ_b`, for `a < b` the space `ℋ_b ⊖ ℋ_a` is
infinite-dimensional, every operator that commutes with `T` is in the closure `𝒲(T)` of the polynomials in `T` in the
weak operator topology, and `T` has no reducing subspaces except `0` and `ℓ²` (`FinInv.CompLat.theorem11_full`).

The Lean theorem also says that every bounded operator `E` on `ℓ²` with `E² = E` and `ET = TE` is `0` or `1`. This is
not stated in version 3 of the paper; it contains the statement on reducing subspaces. One short argument gives both
statements; it differs from the proof for reducing subspaces in the paper, see `FORMALIZATION.md`, §5. If only `0` and
`1` have complements in `X`, for instance if `X` is totally ordered, both statements are clear, since the range and the
kernel of `E` are complementary elements of `Lat T`. W. Yuan and Z. Ren proved the statements on the commutant and on
reducing subspaces for their operators (Hexagon 2612.04896, Lemmas 5.15 and 5.16). Also known was the statement on
idempotents for reflexive operators `T` for which `Lat T` consists of `0`, `ℓ²` and three pairwise incomparable spaces
(Section 7 of the same paper).

**Corollary 1.2** is formalized: let `X` be a compact topological space with a partial order. There are an operator `T`
on `ℓ²` and an order isomorphism of `X` onto `Lat T` that is a homeomorphism if and only if `X` is a compact ordered
lattice with at least two elements (`FinInv.CompLat.corollary12`).

**Theorem 1.3** is formalized. For a set `𝒮` of closed subspaces let `Alg 𝒮` be the algebra of the bounded operators
that leave all elements of `𝒮` invariant; `T` is *reflexive* if `Alg Lat T = 𝒲(T)`. A subset `S` of `X` is *splitting*
if there are `p > 0` and `q < 1` in `X` such that `x ≥ p` or `x ≤ q` for every `x ∈ S`, and otherwise *nonsplitting*.
(a) If `X` is nonsplitting, then for every `Σ` the operator `T` in Theorem 1.1 can be chosen reflexive
(`FinInv.CompLat.theorem13a`). (b) If `X` is splitting, and `T` is an operator on a Hilbert space such that `Lat T` is
order isomorphic to `X` and all spaces `ℋ₂ ⊖ ℋ₁` with `ℋ₁ ⊊ ℋ₂` in `Lat T` are infinite-dimensional, then `T` is not
reflexive (`FinInv.CompLat.theorem13b`).

**Theorem 8.4** is formalized, in a form with index spaces: let `𝔖_0 ⊆ 𝔖_1 ⊆ …` be families of nonsplitting subsets of
`X`, each given by a nonempty compact space `Λ_n` and sets `S_n(l)`, `l ∈ Λ_n`, such that the set of the `l` for which
`S_n(l)` meets `U` is open for every open `U ⊆ X`. Then the operator `T` in Theorem 1.1 can be chosen such that
`Alg {ℋ_a : a ∈ S} = 𝒲(T)` for all `S` in the union of the `𝔖_n` (`FinInv.CompLat.theorem84`). In the paper the `𝔖_n`
are sets of nonempty closed sets that are compact for the Hausdorff metric; this is the case `Λ_n = 𝔖_n`, which is not
carried out in Lean.

**Corollary 1.4** is formalized: let `Z` be a compact metrizable space with at least three points. There is an operator
`T` on `ℓ²` with `σ(T) = {0}` such that the nontrivial closed invariant subspaces of `T` are pairwise incomparable and
form a space homeomorphic to `Z`, and `𝒲(T)` is an abelian Kadison–Singer algebra with `𝒲(T) ∩ 𝒲(T)* = ℂ1`. For any
three different nontrivial closed invariant subspaces `𝒲(T)` is the algebra `Alg` of these three subspaces, and two
never suffice (`FinInv.CompLat.corollary14`).

**Corollary 1.5** is formalized: in each of the following cases there are an operator `T` on `ℓ²` and an order
isomorphism of `𝓛` onto `Lat T` that is a homeomorphism. (a) `𝓛` is a complete lattice of closed subspaces of a
separable real or complex Hilbert space `H ≠ 0` and compact in the strong operator topology
(`FinInv.CompLat.corollary15a`). (b) `𝓛` is the lattice of all linear subspaces of `ℝⁿ`, `n ≥ 1`, or of those that are
invariant under a given set of real matrices (`FinInv.CompLat.corollary15b_all`, `FinInv.CompLat.corollary15b`). (c) `𝓛`
is the lattice of all closed subgroups of a second countable locally compact Hausdorff group `G ≠ {1}` with the Chabauty
topology, or of those that are mapped into themselves by a given set of continuous endomorphisms, or of the closed
normal subgroups (`FinInv.CompLat.corollary15c_all`, `FinInv.CompLat.corollary15c`,
`FinInv.CompLat.corollary15c_normal`).

**Proposition 9.5**, which says which of several lattices are splitting, is formalized (`FinInv.CompLat.prop95a_finite`
to `FinInv.CompLat.prop95e`). So for the lattice of all linear subspaces of `ℝⁿ`, `n ≥ 2`, and for the lattice of all
closed subgroups of `ℝⁿ`, `n ≥ 1`, the operator `T` can be chosen reflexive (`FinInv.CompLat.prop95c_refl`,
`FinInv.CompLat.prop95d_refl`).

Also formalized, as steps of the proof, are the increasing functions of Subsection 2.1 with (2.2), Lemma 2.1,
Proposition 2.2 without (P6) (`FinInv.CompLat.step`), Lemmas 2.3, 2.4 and 3.1 to 3.3, Proposition 3.4 in a weaker form,
Lemma 4.5, Proposition 4.6 (a) to (e) (`FinInv.CompLat.next2`), Lemma 5.1, the results of Section 6, Proposition 7.1,
Lemma 8.1 and Proposition 8.2 without the sharp bounds for the norms of the polynomials, and Proposition 8.3, some of
them in the form that the formal proof uses; see `FORMALIZATION.md`.

None of these results has an unproved statement as a hypothesis. All theorems use at most the standard axioms `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is
**`FORMALIZATION.md`**.

**Not formalized** are some parts of the results that are used in the proof, which the formal proof does not need, and
the other results of the paper: Theorem 1.6 on function spaces with Sections 10 and 11, Corollary 8.5, and the other
results and remarks of Section 9. See `FORMALIZATION.md`, §4.

**Credits.** The results are proved in the paper; here a part of them is formalized. The paper names the following cases
of Theorem 1.1 that were known before: the interval `[0,1]` (the Volterra operator); the lattice with two elements
(Claude (Anthropic), Hexagon 2612.00240; with prescribed spectrum Y. Lin and the draft "Spectra of transitive
contractions and Halmos's third problem", which has no author's name); finite lattices with at least two elements, by
quasinilpotent operators (H. Liu and Q. Guo); algebraic lattices with at least two elements and countably many compact
elements, as ordered sets (H. Liu, Q. Guo and K. Deng), and by quasinilpotent operators and with the topology (the draft
"countable-join", which has no author's name); inverse limits of sequences of finite lattices with at least two elements
whose connecting maps are order-preserving surjections that preserve `0` and `1`, by quasinilpotent operators and with
the topology (W. Yuan and Z. Ren, Hexagon 2612.04896); continuous lattices with a countable basis and at least two
elements (T. S. Tomar, "Continuous lattices of invariant subspaces", Zenodo 10.5281/zenodo.25586428), and compact
metrizable spaces with at least two points with the smallest possible order, that is, a least element, a greatest
element and otherwise incomparable elements (T. S. Tomar, "Operators with a prescribed space of invariant subspaces",
Zenodo 10.5281/zenodo.25548935, where all Polish spaces are treated).

The method goes back to Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²" (Hexagon
2612.00240). According to the paper, the arrays, the construction in the proof of Lemma 3.1, Lemma 4.5, the space `E'`
in Proposition 4.6, Proposition 4.6 (d), Proposition 4.6 (a) to (c) for one map and `Σ = {0}`, the constants `c_n` in
Section 5, and Proposition 6.2 (b) to (d) are taken from W. Yuan and Z. Ren, sometimes with modifications, and so are
the additional summand of `E'` with Proposition 4.6 (e) (their Lemmas 5.3 and 5.4; the formal proof uses another norm on
this summand), the numbers `β_n`, and Lemma 8.1 and Proposition 8.2 (their Lemmas 5.5 and 5.15); Lemmas 4.3 and 4.4 and
the three steps in the proof of Proposition 7.1 are due to H. Liu and Q. Guo, whose work is also used for the recursion
and the limit, together with "Continuous lattices of invariant subspaces", from which also the way to add the normal
operator in Proposition 4.6 is taken; the source of Lemmas 4.1 and 4.2 and of the computation of the spectrum is the
draft "Spectra of transitive contractions and Halmos's third problem". For the results that are new in version 2 the
paper gives these credits: Theorem 1.3 for `Σ = {0}` and inverse limits of finite lattices, part (b) and the notion of a
splitting set are due to W. Yuan and Z. Ren; for `Σ = {0}`, inverse limits of finite lattices and countably many sets
Theorem 8.4 is contained in their Theorem 4(2); Corollary 1.4 for zero-dimensional `Z` is their Theorem 8, and its proof
is adapted from theirs; Lemmas 3.2 and 3.3 and the plan of the proofs of Lemma 2.3 and Proposition 3.4 are taken from
them, and graphs were first used for this purpose by Lomonosov and Nazarov. The notion of a Kadison–Singer algebra is
due to L. Ge and W. Yuan, and W. Wu and W. Yuan asked whether there are abelian ones apart from examples on `ℂ²`. For
the space of the closed subsets and the topology on the closed subgroups the paper refers to Fell and Chabauty. Known
cases of Corollary 1.5 are in (b) the lattice of all linear subspaces of `ℝ²` ("Operators with a prescribed space of
invariant subspaces"), and in (c) countable discrete groups ("Continuous lattices of invariant subspaces", Theorem A)
and, for all closed subgroups, second countable profinite groups, as inverse limits of finite lattices; for the closed
subgroups of `ℝ` the realization of the order was known, but not that of the topology. Proposition 9.5 (b) is contained
in the work of W. Yuan and Z. Ren (Section 2). The manuscripts and preprints named here, including those of the author,
have not been refereed. For ℓ² and some of these cases there are Lean 4 formalizations by others; they are named in the
README of the second Lean record cited below. We have not built these files, and nothing in this record uses them. Parts
of the project `isp-hilbert-spaces` in `github.com/anthropics/formal-math` were read as text for that record; no text or
code was copied from it.

**Modules from other records.** The proof uses 27 modules `lean/FinInv/SpecContLat*.lean` and
`lean/FinInv/ContLat*.lean` of version 3 of the Lean record of "Continuous lattices of invariant subspaces" (Zenodo
10.5281/zenodo.25611723), and 48 other modules in `lean/FinInv/` and 51 modules in `lean/ISP/` of version 6 of the Lean
record of "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25601721). They are included
unchanged. Their comments also mention results and files that are not part of the present record; for these see those
records.

## Layout
The files of this record that do not come from other records are the 64 files `lean/FinInv/SpecCompLat*.lean` and
`lean/FinInv/CompLat*.lean`:
- `SpecCompLat.lean`: definitions and the statements of Theorem 1.1 without its last sentence, Corollary 1.2 and
  Proposition 2.2 without (P6) (no proofs). `SpecCompLatStep.lean`: the statement of Proposition 4.6 (a) to (d) (no
  proofs).
- `CompLatOrder.lean`: increasing functions. `CompLatScale.lean`: Lemma 2.1 and scales. `CompLatGrid.lean`: the finite
  lattices `ℒ(k, N)`. `CompLatStep.lean`: Proposition 2.2 without (P6).
- `CompLatArray.lean`, `CompLatLabels.lean`: arrays and Lemma 3.1 (a).
- `CompLatJoin.lean`, `CompLatNormal.lean`, `CompLatAppend.lean`, `CompLatModule.lean`: joining many copies (Lemmas 4.4
  and 4.5), and the normal part.
- `CompLatGlue.lean`, `CompLatBlock.lean`, `CompLatOper.lean`, `CompLatCopies.lean`, `CompLatParts.lean`,
  `CompLatNext.lean`: the space `E'` of the step and Proposition 4.6 (a) to (d).
- `CompLatLimit.lean`: the limit operator and its spectrum. `CompLatRun.lean`: the recursion.
- `CompLatProj.lean`: the projections `P_z`. `CompLatClus.lean`: Lemma 6.3 and Proposition 6.4. `CompLatExcl.lean`:
  Proposition 7.1.
- `CompLatTop.lean`: the topology of `Lat T`. `CompLatMain.lean`: Theorem 1.1 without its last sentence.
  `SpecCompLatRed.lean`, `CompLatRed.lean`: the statement and the proof of Theorem 1.1 without the statement on the
  commutant.
- `SpecCompLatN.lean`: the statement of Proposition 4.6 (a) to (e) (no proofs). `CompLatNSpace.lean`,
  `CompLatNParts.lean`, `CompLatNComm.lean`, `CompLatNEnd.lean`, `CompLatNNext.lean`: the additional summand of `E'` and
  part (e).
- `CompLatKLevel.lean`: constants of a level, among them `β_n`. `CompLatKHat.lean`: the operators `Ĝ` and the first part
  of Lemma 8.1. `CompLatKRun.lean`: the recursion with part (e). `CompLatKComm.lean`: the second part of Lemma 8.1 and
  Proposition 8.2.
- `SpecCompLatFull.lean`: the definition of `𝒲(T)` and the statement of Theorem 1.1 (no proofs). `CompLatFull.lean`:
  Theorem 1.1. `CompLatCor.lean`: Corollary 1.2.

New in version 2 are the following 24 of them:
- `SpecCompLatRefl.lean`: splitting, `Alg Lat T` and the statements of Theorem 1.3 (no proofs). `CompLatRefl.lean`:
  Theorem 1.3 (b) and `𝒲(T) ⊆ Alg Lat T`.
- `CompLatLift.lean`, `CompLatLiftEst.lean`, `CompLatLiftArr.lean`, `CompLatLiftFour.lean`: Lemma 3.1 with part (b),
  Lemma 3.2 and its successive use.
- `SpecCompLatForce.lean`: the statement of the step with the condition for reflexivity (no proofs).
  `CompLatForceA.lean`, `CompLatForceB.lean`, `CompLatForceC.lean`, `CompLatForceD.lean`: Lemma 3.3, Proposition 3.4 in
  the form that is used, and the step.
- `SpecCompLatHull.lean`: the statement of Theorem 8.4 (no proofs). `CompLatNonsplit.lean`: (2.2), Lemmas 2.3 and 2.4.
  `CompLatHRun.lean`: the recursion for Theorem 8.4. `CompLatHull.lean`: Theorems 8.4 and 1.3 (a).
- `SpecCompLatKS.lean`: Kadison–Singer algebras and the statement of Corollary 1.4 (no proofs). `CompLatKSa.lean`,
  `CompLatKSb.lean`: its proof.
- `SpecCompLatEx.lean`, `SpecCompLatChab.lean`: the statements of Corollary 1.5 (no proofs). `CompLatEx.lean`: parts (a)
  and (b). `CompLatChab.lean`: part (c).
- `SpecCompLatSplit.lean`: the statements of Proposition 9.5 (no proofs). `CompLatSplit.lean`: its proof and the two
  examples with reflexive operators.

The other files are:
- the modules from other records, see above;
- `lean/CompLat.lean`: the root module, which imports the 64 files;
- `lean/audit/AxiomsCompLat.lean`: the axioms of 86 theorems, and checks that the 29 main ones prove their statements.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsCompLat.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 190 modules of `lean/FinInv/` and `lean/ISP/` and the root
  `lean/CompLat.lean`) was compiled from source with `lean` in dependency order (same toolchain, options and pinned
  Mathlib), and `audit/AxiomsCompLat.lean` was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
