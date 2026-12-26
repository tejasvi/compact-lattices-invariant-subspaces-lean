import FinInv.SpecCompLatRefl
import FinInv.SpecCompLatChab
import FinInv.SpecCompLatEx
import Mathlib.Topology.Sets.Opens

/-!
# Lean statements: splitting and nonsplitting lattices (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Proposition 9.5**, and the remark after
Corollary 1.5: for the lattice of all linear subspaces of `ℝⁿ`, `n ≥ 2`, and for the lattice of all closed subgroups
of `ℝⁿ`, `n ≥ 1`, the operator `T` can be chosen reflexive.

* `ReflConcl X`: the conclusion of Theorem 1.3(a) for `X`, that is, for every nonempty compact connected `Σ` there is a
  reflexive operator `T` on `ℓ²` with all properties in Theorem 1.1. `stmt_theorem13a` says that `ReflConcl X` holds for
  every nonsplitting compact ordered lattice `X` with at least two elements.
* `subTop n`: the topology of the orthogonal projections on the set of all linear subspaces of `ℝⁿ`, as in
  `stmt_corollary15b_all`.
* `stmt_prop95a_finite`, `stmt_prop95a_chain`: **Proposition 9.5(a)**. Nontrivial finite distributive lattices and
  nontrivial totally ordered sets are splitting.
* `stmt_prop95b`: **Proposition 9.5(b)**. If any two elements different from `0` and `1` are incomparable, then `X` is
  nonsplitting if and only if it has at least three such elements. For chains and in (b) the paper considers compact
  ordered lattices; the topology is not needed, and here `X` may be any partially ordered set with at least two
  elements.
* `stmt_prop95c`, `stmt_prop95c_refl`: **Proposition 9.5(c)**. The lattice of all linear subspaces of `ℝⁿ`, `n ≥ 1`, is
  nonsplitting if and only if `n ≥ 2`, and for `n ≥ 2` there are reflexive operators `T`.
* `stmt_prop95d`, `stmt_prop95d_refl`: **Proposition 9.5(d)**. The lattice of all closed subgroups of `ℝⁿ`, `n ≥ 1`,
  is nonsplitting, and there are reflexive operators `T`. The groups in `FinInv/SpecCompLatChab.lean` are written
  multiplicatively. Therefore `ℝⁿ` is written here as `Multiplicative (Rn n)`: this is the same topological space, and
  the product in this group is the sum of vectors.
* `stmt_prop95e`: **Proposition 9.5(e)**. The lattice of all open subsets of `Y` is nonsplitting if and only if `Y`
  has no isolated points. It is stated for all `T₁` spaces `Y`; the paper considers nonempty second countable locally
  compact Hausdorff spaces. The topology on this lattice, which is mentioned in the paper after the proof, is not
  considered.

This file contains definitions and statements only. The statements are proved in `FinInv/CompLatSplit.lean`. According
to the paper, part (b) is contained in Section 2 of the work of W. Yuan and Z. Ren (Hexagon 2612.04896).
-/

namespace FinInv.CompLat

open ISP Topology

universe u

/-- The conclusion of Theorem 1.3(a) for `X`. -/
def ReflConcl (X : Type u) [TopologicalSpace X] [PartialOrder X] : Prop :=
  ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
    ∃ T : ell2 →L[ℂ] ell2, algLat T = polyWOT T ∧ spectrum ℂ T = Sig ∧
      (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
        ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
      (∀ B : ell2 →L[ℂ] ell2, B * T = T * B → B ∈ polyWOT T) ∧
      (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
      ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

/-- The topology of the orthogonal projections on the linear subspaces of `ℝⁿ`. -/
@[instance_reducible]
noncomputable def subTop (n : ℕ) : TopologicalSpace (Submodule ℝ (Rn n)) :=
  TopologicalSpace.induced (fun N : Submodule ℝ (Rn n) => N.starProjection) inferInstance

/-- **Proposition 9.5(a)** for finite distributive lattices. -/
def stmt_prop95a_finite : Prop :=
  ∀ (X : Type u) [DistribLattice X] [Finite X] [Nontrivial X], Splitting X

/-- **Proposition 9.5(a)** for totally ordered sets. -/
def stmt_prop95a_chain : Prop :=
  ∀ (X : Type u) [PartialOrder X] [Nontrivial X], (∀ x y : X, x ≤ y ∨ y ≤ x) → Splitting X

/-- `a` is neither the least nor the greatest element. -/
def Inner {X : Type*} [PartialOrder X] (a : X) : Prop := ¬ IsBot a ∧ ¬ IsTop a

/-- **Proposition 9.5(b).** -/
def stmt_prop95b : Prop :=
  ∀ (X : Type u) [PartialOrder X] [Nontrivial X], (∀ x y : X, Inner x → Inner y → x ≤ y → x = y) →
    (¬ Splitting X ↔ ∃ a b c : X, Inner a ∧ Inner b ∧ Inner c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)

/-- **Proposition 9.5(c).** -/
def stmt_prop95c : Prop := ∀ n : ℕ, 1 ≤ n → (¬ Splitting (Submodule ℝ (Rn n)) ↔ 2 ≤ n)

/-- Reflexive operators for the lattice of all linear subspaces of `ℝⁿ`, `n ≥ 2`. -/
def stmt_prop95c_refl : Prop := ∀ n : ℕ, 2 ≤ n → @ReflConcl (Submodule ℝ (Rn n)) (subTop n) _

/-- **Proposition 9.5(d).** -/
def stmt_prop95d : Prop := ∀ n : ℕ, 1 ≤ n → ¬ Splitting (ClosedSubgroup (Multiplicative (Rn n)))

/-- Reflexive operators for the lattice of all closed subgroups of `ℝⁿ`, `n ≥ 1`, with the Chabauty topology. -/
def stmt_prop95d_refl : Prop :=
  ∀ n : ℕ, 1 ≤ n → @ReflConcl (ClosedSubgroup (Multiplicative (Rn n))) (chab (Multiplicative (Rn n))) _

/-- **Proposition 9.5(e).** -/
def stmt_prop95e : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T1Space Y],
    ¬ Splitting (TopologicalSpace.Opens Y) ↔ ∀ y : Y, ¬ IsOpen ({y} : Set Y)

end FinInv.CompLat
