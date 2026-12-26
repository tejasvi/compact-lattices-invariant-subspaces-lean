import FinInv.SpecCompLat
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lean statements: examples of compact lattices of invariant subspaces (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Corollary 1.5**, (a) and (b). In each case
there are an operator `T` on `ℓ²` and an order isomorphism of the lattice onto `Lat T` that is a homeomorphism.

* `IsSubspaceLattice 𝓛`: "For a real or complex Hilbert space `H` we say that a set `𝓛` of closed subspaces of `H` is a
  *complete lattice of closed subspaces* if it contains the intersection and the closed span of each of its subsets,
  where the intersection of the empty set is `H` and its closed span is `0`."
* `sotTop 𝓛 h`: the strong operator topology of the orthogonal projections on a set `𝓛` of closed subspaces, that is,
  the coarsest topology such that `N ↦ P_N x` is continuous for every `x`.
* `stmt_corollary15a`: `𝓛` is a complete lattice of closed subspaces of a separable real or complex Hilbert space
  `H ≠ 0`, and it is compact in the strong operator topology.
* `projTop 𝓛`: for a set `𝓛` of subspaces of `ℝⁿ`, the topology of the orthogonal projections, with the norm of
  operators.
* `stmt_corollary15b`: `𝓛` is the lattice of all linear subspaces of `ℝⁿ`, `n ≥ 1`, that are invariant under a given
  set of real `n × n` matrices, with this topology. `stmt_corollary15b_all`: `𝓛` is the lattice of all linear
  subspaces of `ℝⁿ`.

This file contains statements only; they are proved in `FinInv/CompLatEx.lean`. Part (c) of the corollary, on closed
subgroups, is in `FinInv/SpecCompLatChab.lean`.
-/

namespace FinInv.CompLat

open ISP

universe u v

section Subspaces

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A complete lattice of closed subspaces. -/
structure IsSubspaceLattice (𝓛 : Set (Submodule 𝕜 H)) : Prop where
  closed : ∀ N ∈ 𝓛, IsClosed (N : Set H)
  sInf_mem : ∀ 𝓢 ⊆ 𝓛, sInf 𝓢 ∈ 𝓛
  span_mem : ∀ 𝓢 ⊆ 𝓛, (sSup 𝓢).topologicalClosure ∈ 𝓛

/-- The orthogonal projection onto a closed subspace. -/
noncomputable def cproj [CompleteSpace H] (N : Submodule 𝕜 H) (h : IsClosed (N : Set H)) : H →L[𝕜] H :=
  have _ : CompleteSpace N := h.completeSpace_coe
  N.starProjection

/-- The strong operator topology of the projections. -/
@[instance_reducible]
noncomputable def sotTop [CompleteSpace H] (𝓛 : Set (Submodule 𝕜 H)) (h : ∀ N ∈ 𝓛, IsClosed (N : Set H)) :
    TopologicalSpace ↥𝓛 :=
  TopologicalSpace.induced (fun (N : ↥𝓛) (x : H) => cproj (N : Submodule 𝕜 H) (h N N.2) x) Pi.topologicalSpace

end Subspaces

/-- **Corollary 1.5(a).** -/
def stmt_corollary15a : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Nontrivial H] (𝓛 : Set (Submodule 𝕜 H)) (h : IsSubspaceLattice 𝓛),
    @CompactSpace ↥𝓛 (sotTop 𝓛 h.closed) →
      ∃ (T : ell2 →L[ℂ] ell2) (e : ↥𝓛 ≃o ↥(Lat T)), @IsHomeomorph ↥𝓛 ↥(Lat T) (sotTop 𝓛 h.closed) (strongLat T) e

/-- The space `ℝⁿ`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The topology of the orthogonal projections, with the norm of operators, on a set of subspaces of `ℝⁿ`. -/
@[instance_reducible]
noncomputable def projTop {n : ℕ} (𝓛 : Set (Submodule ℝ (Rn n))) : TopologicalSpace ↥𝓛 :=
  TopologicalSpace.induced (fun N : ↥𝓛 => (N : Submodule ℝ (Rn n)).starProjection) inferInstance

/-- The linear subspaces of `ℝⁿ` that are invariant under all matrices in `𝒜`. -/
def matLat {n : ℕ} (𝒜 : Set (Matrix (Fin n) (Fin n) ℝ)) : Set (Submodule ℝ (Rn n)) :=
  {N | ∀ A ∈ 𝒜, ∀ x ∈ N, Matrix.toEuclideanLin A x ∈ N}

/-- **Corollary 1.5(b)**, the general form. -/
def stmt_corollary15b : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ 𝒜 : Set (Matrix (Fin n) (Fin n) ℝ),
    ∃ (T : ell2 →L[ℂ] ell2) (e : ↥(matLat 𝒜) ≃o ↥(Lat T)),
      @IsHomeomorph ↥(matLat 𝒜) ↥(Lat T) (projTop (matLat 𝒜)) (strongLat T) e

/-- **Corollary 1.5(b)** for all linear subspaces of `ℝⁿ`. -/
def stmt_corollary15b_all : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∃ (T : ell2 →L[ℂ] ell2) (e : Submodule ℝ (Rn n) ≃o ↥(Lat T)),
    @IsHomeomorph (Submodule ℝ (Rn n)) ↥(Lat T)
      (TopologicalSpace.induced (fun N : Submodule ℝ (Rn n) => N.starProjection) inferInstance) (strongLat T) e

end FinInv.CompLat
