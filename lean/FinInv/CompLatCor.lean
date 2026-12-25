import FinInv.CompLatMain
import FinInv.ContLatBSep
import FinInv.ContLatDBase
import FinInv.NecA
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The compact lattices of invariant subspaces

`corollary12 : stmt_corollary12` (`FinInv/SpecCompLat.lean`): this is Corollary 1.2 of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3. By `theorem11` for `Σ = {0}` every compact ordered lattice with at least two elements
is `Lat T` for an operator `T` on `ℓ²`. Conversely, let `Lat T` be compact.

* `metrizable_strongLat`: `Lat T` has a countable base, since it carries the Wijsman topology and `ℓ²` is separable, and
  it is a Hausdorff space. So it is metrizable if it is compact.
* `isClosed_le_strongLat`: the order is closed, since `M ⊆ N` if and only if `dist(x, N) ≤ dist(x, M)` for all `x`.
* Any two elements of `Lat T` have a supremum and an infimum, and `0 ≠ ℓ²`.
-/

namespace FinInv.CompLat

open Topology TopologicalSpace FinInv.ContLat ISP

universe u

theorem metrizable_strongLat (T : ell2 →L[ℂ] ell2) (hc : @CompactSpace ↥(Lat T) (strongLat T)) :
    @MetrizableSpace ↥(Lat T) (strongLat T) := by
  have h1 := t2_wijsman (𝒩 := Lat T) fun N hN => hN.1
  have _ := separableSpace_ell2
  have h2 : @SecondCountableTopology ↥(Lat T) (wijsman (Lat T)) := secondCountable_wijsmanB (Lat T)
  rw [strongLat_eq] at hc ⊢
  let _ := wijsman (Lat T)
  exact metrizableSpace_of_t3_secondCountable _

theorem isClosed_le_strongLat (T : ell2 →L[ℂ] ell2) :
    @IsClosed (↥(Lat T) × ↥(Lat T)) (@instTopologicalSpaceProd _ _ (strongLat T) (strongLat T)) {p | p.1 ≤ p.2} := by
  rw [strongLat_eq]
  let _ := wijsman (Lat T)
  have h1 : Continuous fun (N : ↥(Lat T)) (x : ell2) => Metric.infDist x ((N : Submodule ℂ ell2) : Set ell2) :=
    continuous_induced_dom
  have h2 : ∀ x : ell2, Continuous fun N : ↥(Lat T) => Metric.infDist x ((N : Submodule ℂ ell2) : Set ell2) := fun x =>
    (continuous_apply x).comp h1
  have h3 : {p : ↥(Lat T) × ↥(Lat T) | p.1 ≤ p.2} = ⋂ x : ell2, {p |
      Metric.infDist x ((p.2 : Submodule ℂ ell2) : Set ell2) ≤
        Metric.infDist x ((p.1 : Submodule ℂ ell2) : Set ell2)} := by
    ext p
    refine ⟨fun h => Set.mem_iInter.2 fun x => Metric.infDist_le_infDist_of_subset h ⟨0, Submodule.zero_mem _⟩,
      fun h x hx => ?_⟩
    have h4 : Metric.infDist x ((p.2 : Submodule ℂ ell2) : Set ell2) ≤ 0 :=
      (Set.mem_iInter.1 h x).trans (Metric.infDist_zero_of_mem hx).le
    exact (p.2.2.1.mem_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩).2 (le_antisymm h4 Metric.infDist_nonneg)
  rw [h3]
  exact isClosed_iInter fun x => isClosed_le ((h2 x).comp continuous_snd) ((h2 x).comp continuous_fst)

theorem nontrivial_Lat (T : ell2 →L[ℂ] ell2) : Nontrivial ↥(Lat T) := by
  refine ⟨⟨⊥, isClosed_singleton, fun x hx => ?_⟩, ⟨⊤, isClosed_univ, fun _ _ => trivial⟩, fun h => ?_⟩
  · rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact Submodule.zero_mem _
  · have h1 : (⊥ : Submodule ℂ ell2) = ⊤ := congrArg Subtype.val h
    have h2 : (lp.single 2 0 (1 : ℂ) : ell2) ∈ (⊥ : Submodule ℂ ell2) := h1 ▸ Submodule.mem_top
    have h3 := congrArg norm ((Submodule.mem_bot ℂ).1 h2)
    rw [lp.norm_single (by norm_num), norm_one, norm_zero] at h3
    exact one_ne_zero h3

/-- **Corollary 1.2.** -/
theorem corollary12 : stmt_corollary12.{u} := by
  intro X _ _ _
  constructor
  · rintro ⟨T, e, he⟩
    let _ := strongLat T
    have hc : CompactSpace ↥(Lat T) := he.homeomorph.compactSpace
    have _ := metrizable_strongLat T hc
    let _ : Lattice ↥(Lat T) := Nec.latLattice T
    refine ⟨⟨inferInstance, he.homeomorph.isEmbedding.metrizableSpace, ?_, fun a b => ?_, fun a b => ?_⟩, ?_⟩
    · have h1 := (isClosed_le_strongLat T).preimage (he.continuous.prodMap he.continuous)
      refine (congrArg IsClosed (Set.ext fun p => ?_)).mp h1
      exact e.le_iff_le
    · refine ⟨e.symm (e a ⊔ e b), ?_⟩
      have h1 : IsLUB {e a, e b} (e a ⊔ e b) := isLUB_pair
      have h2 := e.symm.isLUB_image'.2 h1
      rwa [Set.image_pair, e.symm_apply_apply, e.symm_apply_apply] at h2
    · refine ⟨e.symm (e a ⊓ e b), ?_⟩
      have h1 : IsGLB {e a, e b} (e a ⊓ e b) := isGLB_pair
      have h2 := e.symm.isGLB_image'.2 h1
      rwa [Set.image_pair, e.symm_apply_apply, e.symm_apply_apply] at h2
    · have _ := nontrivial_Lat T
      exact e.toEquiv.nontrivial
  · rintro ⟨hX, _⟩
    obtain ⟨T, -, e, he, -⟩ := theorem11 X hX {0} isCompact_singleton isConnected_singleton
    exact ⟨T, e, he⟩

end FinInv.CompLat
