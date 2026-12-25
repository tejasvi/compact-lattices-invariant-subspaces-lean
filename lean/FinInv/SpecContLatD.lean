import FinInv.SpecContLatB
import Mathlib.Topology.Sets.Closeds

/-!
# Lean statements: open and closed subsets, and the converse for the topology (no proofs)

Paper: T. S. Tomar, "Continuous lattices of invariant subspaces" (version 3: Zenodo 10.5281/zenodo.25586428).

* `stmt_corollaryDb`: **Corollary D(b)**. "For every nonempty second countable locally compact Hausdorff space `S`
  there is an operator `T` on `ℓ²` such that `Lat T` is isomorphic to the lattice of open subsets of `S` and `Lat T*`
  is isomorphic to the lattice of closed subsets of `S`, both ordered by inclusion."
* `stmt_basis_of_lawson`: **Proposition 9.3**, first part. "Let `L` be a continuous lattice whose Lawson topology has
  a countable base of open sets. Then `L` has a countable basis."
* `stmt_basis_of_homeomorph`: **Proposition 9.3**, second part. "In particular, this is the case if some isomorphism
  of `L` onto `Lat T`, with `T` an operator on a separable Banach space, is a homeomorphism from `L` with the Lawson
  topology onto `Lat T` with the Wijsman topology."
* `stmt_wijsmanB`: on inner product spaces the Wijsman topology defined here is the one of `FinInv/SpecContLatA.lean`.

**Stronger than the paper's wording.** In `stmt_corollaryDb` the operator can be chosen for every nonempty, compact
and connected `Σ` such that its spectrum is `Σ` and such that `T` has all properties in Theorem A(a) for the lattice
of open subsets (`IsFullRealization`). Nothing is said on such properties of `T*`.

As in the paper, the Banach spaces in `stmt_basis_of_homeomorph` are complex. Not stated: Corollary D(a), on ideals of
C*-algebras, and Corollary D(b) for the spaces `ℓ^p`, `1 < p < ∞`.

Encoding choices.
* `IsFullRealization L Σ T` is the property of `T` in `FullyRealizedWith L Σ` (`FinInv/SpecContLatA.lean`);
  `stmt_isFullRealization` says that `FullyRealizedWith L Σ` means that there is such a `T`.
* `T*` is the Hilbert space adjoint `ContinuousLinearMap.adjoint T`. The lattice of closed subsets is Mathlib's
  `TopologicalSpace.Closeds S`, ordered by inclusion.
* The Lawson topology is `Topology.lawson L`; for continuous lattices it is the one of the paper (`stmt_lawson` in
  `FinInv/SpecContLatA.lean`). "Countable base" is `SecondCountableTopology`.
* `wijsmanB 𝒩`, for a set `𝒩` of subspaces of a normed space: the coarsest topology on `𝒩` such that `N ↦ dist(x, N)`
  is continuous for every `x`.
-/

namespace FinInv.ContLat

open ISP TopologicalSpace

universe u v

/-- `T` has all properties in Theorem A(a) for the lattice `L` and the spectrum `Σ`. -/
def IsFullRealization (L : Type u) [PartialOrder L] (Sig : Set ℂ) (T : ell2 →L[ℂ] ell2) : Prop :=
  spectrum ℂ T = Sig ∧
    (∃ e : L ≃o ↥(Lat T), ∀ a b, a < b →
      ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
    (∀ e : L ≃o ↥(Lat T), @IsHomeomorph L ↥(Lat T) (Topology.lawson L) (wijsman (Lat T)) e) ∧
    ∀ M ∈ Lat T, ∃ x, orbitSpan T x = M

/-- `FullyRealizedWith` means that there is an operator with the property `IsFullRealization`. -/
def stmt_isFullRealization : Prop :=
  ∀ (L : Type u) [PartialOrder L] (Sig : Set ℂ), FullyRealizedWith L Sig ↔ ∃ T, IsFullRealization L Sig T

/-- **Corollary D(b).** -/
def stmt_corollaryDb : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] [Nonempty S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    (Sig : Set ℂ), IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, IsFullRealization (Opens S) Sig T ∧
        Nonempty (Opens S ≃o ↥(Lat T)) ∧ Nonempty (Closeds S ≃o ↥(Lat (ContinuousLinearMap.adjoint T)))

/-- **Proposition 9.3**, first part. -/
def stmt_basis_of_lawson : Prop :=
  ∀ (L : Type u) [CompleteLattice L], IsContinuousLattice L →
    @SecondCountableTopology L (Topology.lawson L) → HasCountableBasis L

/-- The Wijsman topology on a set of subspaces of a normed space. -/
@[instance_reducible]
noncomputable def wijsmanB {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] (𝒩 : Set (Submodule ℂ X)) :
    TopologicalSpace ↥𝒩 :=
  TopologicalSpace.induced (fun (N : ↥𝒩) (x : X) => Metric.infDist x ((N : Submodule ℂ X) : Set X)) Pi.topologicalSpace

/-- On inner product spaces `wijsmanB` is `wijsman`. -/
def stmt_wijsmanB : Prop :=
  ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (𝒩 : Set (Submodule ℂ H)), wijsmanB 𝒩 = wijsman 𝒩

/-- **Proposition 9.3**, second part. -/
def stmt_basis_of_homeomorph : Prop :=
  ∀ (L : Type u) [CompleteLattice L], IsContinuousLattice L →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (T : X →L[ℂ] X)
      (e : L ≃o ↥(LatB T)), @IsHomeomorph L ↥(LatB T) (Topology.lawson L) (wijsmanB (LatB T)) e → HasCountableBasis L

end FinInv.ContLat
