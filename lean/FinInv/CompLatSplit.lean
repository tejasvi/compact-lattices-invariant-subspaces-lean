import FinInv.SpecCompLatSplit
import FinInv.CompLatHull
import FinInv.CompLatChab
import FinInv.CompLatEx
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Splitting and nonsplitting lattices

The statements of `FinInv/SpecCompLatSplit.lean`, that is, **Proposition 9.5** of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, and the reflexive operators for the subspaces and for the closed subgroups of `ℝⁿ`.
The proofs are those of the paper.

* `prop95a_finite`: let `p` be an atom and `q` the supremum of all `x` with `p ≰ x`. All these `x` are disjoint from
  `p`, and so is `q`. `prop95a_chain`: take `p = q`, or `p = 1` and `q = 0` if there are only two elements.
* `prop95b`: at most one element different from `0` and `1` is above `p`, and at most one is below `q`.
* `prop95c`: let `0 ≠ u ∈ p`. The space is not the union of `q` and the line of `u`, and for `v` outside this union
  the line of `v` does not contain `p` and is not contained in `q`.
* `prop95d`: let `0 ≠ u ∈ p`. The vectors `v` with `u ∈ ℤv` form a countable set, so there is another `v` in the
  nonempty open set `ℝⁿ \ q`, and the closed subgroup `ℤv` does not contain `p` and is not contained in `q`.
* `prop95e`: an isolated point `y` gives `p = {y}` and `q = Y \ {y}`. Conversely, if `y ∉ q`, then `p` is contained in
  all open sets that contain `y`, so `p = {y}`.
* `compactSpace_subTop`, `compactSpace_chab`: the two spaces are compact.
* `prop95c_refl`, `prop95d_refl`: by Corollary 1.5 and Corollary 1.2 the two lattices are compact ordered lattices, and
  Theorem 1.3(a) applies.
-/

namespace FinInv.CompLat

open Topology TopologicalSpace ISP

universe u

/-! ### Ordered sets -/

section Order

variable {X : Type u} [PartialOrder X]

theorem prop95a_finite : stmt_prop95a_finite.{u} := by
  intro X _ _ _
  have _ := Fintype.ofFinite X
  let _ : BoundedOrder X := Fintype.toBoundedOrder X
  obtain ⟨p, hp⟩ := IsAtomic.exists_atom (α := X)
  classical
  have h1 : Disjoint p ((Finset.univ.filter fun x : X => ¬ p ≤ x).sup id) :=
    Finset.disjoint_sup_right.2 fun x hx => hp.not_le_iff_disjoint.1 (Finset.mem_filter.1 hx).2
  refine ⟨p, (Finset.univ.filter fun x : X => ¬ p ≤ x).sup id, fun h => hp.1 (isBot_iff_eq_bot.1 h), fun h => ?_,
    fun x => ?_⟩
  · exact hp.not_le_iff_disjoint.2 h1 (h p)
  · by_cases hx : p ≤ x
    · exact Or.inl hx
    · exact Or.inr (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩))

/-- If every element is a least or a greatest element, then the set is splitting. -/
theorem splitting_of_no_inner [Nontrivial X] (h : ∀ x : X, ¬ Inner x) : Splitting X := by
  have h1 : ∀ x : X, IsBot x ∨ IsTop x := fun x => by
    by_contra h2
    exact h x (not_or.1 h2)
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have key : ∀ a b : X, a ≠ b → IsBot a → Splitting X := fun a b hab ha =>
    ⟨b, a, fun hb => hab (le_antisymm (ha b) (hb a)), fun ha' => hab (le_antisymm (ha b) (ha' b)),
      fun x => (h1 x).elim (fun hx => Or.inr (hx a)) fun hx => Or.inl (hx b)⟩
  rcases h1 a with ha | ha
  · exact key a b hab ha
  · rcases h1 b with hb | hb
    · exact key b a hab.symm hb
    · exact absurd (le_antisymm (hb a) (ha b)) hab

theorem prop95a_chain : stmt_prop95a_chain.{u} := by
  intro X _ _ h
  by_cases h1 : ∃ a : X, Inner a
  · obtain ⟨a, ha⟩ := h1
    exact ⟨a, a, ha.1, ha.2, fun x => h a x⟩
  · exact splitting_of_no_inner (not_exists.1 h1)

theorem prop95b : stmt_prop95b.{u} := by
  intro X _ _ h
  constructor
  · intro hns
    by_contra h1
    by_cases h2 : ∃ a : X, Inner a
    swap
    · exact hns (splitting_of_no_inner (not_exists.1 h2))
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb, hab⟩ : ∃ b : X, Inner b ∧ ∀ x, Inner x → x = a ∨ x = b := by
      by_cases h3 : ∃ b : X, Inner b ∧ a ≠ b
      · obtain ⟨b, hb, hab⟩ := h3
        refine ⟨b, hb, fun x hx => ?_⟩
        by_contra h4
        rw [not_or] at h4
        exact h1 ⟨a, b, x, ha, hb, hx, hab, Ne.symm h4.1, Ne.symm h4.2⟩
      · refine ⟨a, ha, fun x hx => Or.inl ?_⟩
        by_contra h4
        exact h3 ⟨x, hx, Ne.symm h4⟩
    refine hns ⟨a, b, ha.1, hb.2, fun x => ?_⟩
    by_cases h3 : IsBot x
    · exact Or.inr (h3 b)
    by_cases h4 : IsTop x
    · exact Or.inl (h4 a)
    exact (hab x ⟨h3, h4⟩).imp (fun h5 => h5.ge) fun h5 => h5.le
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ ⟨p, q, hp, hq, h1⟩
    have hpe : ∀ x, Inner x → p ≤ x → p = x := fun x hx h2 =>
      h p x ⟨hp, fun h3 => hx.2 fun y => (h3 y).trans h2⟩ hx h2
    have hqe : ∀ x, Inner x → x ≤ q → x = q := fun x hx h2 =>
      h x q hx ⟨fun h3 => hx.1 fun y => h2.trans (h3 y), hq⟩ h2
    have h2 : ∀ x, Inner x → p = x ∨ x = q := fun x hx => (h1 x).imp (hpe x hx) (hqe x hx)
    rcases h2 a ha with h3 | h3 <;> rcases h2 b hb with h4 | h4 <;> rcases h2 c hc with h5 | h5
    · exact hab (h3.symm.trans h4)
    · exact hab (h3.symm.trans h4)
    · exact hac (h3.symm.trans h5)
    · exact hbc (h4.trans h5.symm)
    · exact hbc (h4.symm.trans h5)
    · exact hac (h3.trans h5.symm)
    · exact hab (h3.trans h4.symm)
    · exact hab (h3.trans h4.symm)

theorem prop95e : stmt_prop95e.{u} := by
  intro Y _ _
  rw [← not_exists, not_iff_not]
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    obtain ⟨y, hy⟩ : ∃ y, y ∉ q := by
      by_contra h1
      exact hq fun U x _ => by_contra fun h2 => h1 ⟨x, h2⟩
    have h1 : ∀ U : Opens Y, y ∈ U → p ≤ U := fun U hU => (h U).resolve_right fun h2 => hy (h2 hU)
    obtain ⟨z, hz⟩ : ∃ z, z ∈ p := by
      by_contra h2
      exact hp fun U x hx => absurd ⟨x, hx⟩ h2
    have h2 : ∀ x ∈ p, x = y := fun x hx => by
      by_contra h3
      exact h1 ⟨{x}ᶜ, isOpen_compl_singleton⟩ (fun h4 => h3 (Eq.symm h4)) hx rfl
    have h3 : (p : Set Y) = {y} := by
      ext x
      exact ⟨fun hx => h2 x hx, fun hx => by rw [Set.mem_singleton_iff.1 hx, ← h2 z hz]; exact hz⟩
    exact ⟨y, h3 ▸ p.isOpen⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨{y}, hy⟩, ⟨{y}ᶜ, isOpen_compl_singleton⟩, fun h => ?_, fun h => ?_, fun U => ?_⟩
    · exact h ⊥ (show y ∈ ({y} : Set Y) from rfl)
    · exact h ⊤ (show y ∈ (Set.univ : Set Y) from trivial) rfl
    · by_cases h1 : y ∈ U
      · refine Or.inl fun x hx => ?_
        have h2 : x = y := hx
        rw [h2]
        exact h1
      · refine Or.inr fun x hx h2 => h1 ?_
        have h3 : x = y := h2
        rw [← h3]
        exact hx

end Order

/-! ### Linear subspaces of `ℝⁿ` -/

/-- The space is not the union of two proper subspaces. -/
theorem exists_notMem_two {E : Type*} [AddCommGroup E] [Module ℝ E] {q r : Submodule ℝ E} (hq : ∃ w, w ∉ q)
    (hr : ∃ z, z ∉ r) : ∃ v, v ∉ q ∧ v ∉ r := by
  obtain ⟨w, hw⟩ := hq
  obtain ⟨z, hz⟩ := hr
  by_cases h1 : w ∈ r
  swap
  · exact ⟨w, hw, h1⟩
  by_cases h2 : z ∈ q
  swap
  · exact ⟨z, h2, hz⟩
  exact ⟨w + z, fun h => hw ((q.add_mem_iff_left h2).1 h), fun h => hz ((r.add_mem_iff_right h1).1 h)⟩

theorem not_splitting_submodule {n : ℕ} (hn : 2 ≤ n) : ¬ Splitting (Submodule ℝ (Rn n)) := by
  rintro ⟨p, q, hp, hq, h⟩
  rw [isBot_iff_eq_bot] at hp
  rw [isTop_iff_eq_top] at hq
  obtain ⟨u, hu, hu0⟩ := p.ne_bot_iff.1 hp
  have h1 : ∃ w, w ∉ q := by
    by_contra h2
    exact hq (eq_top_iff.2 fun x _ => by_contra fun h3 => h2 ⟨x, h3⟩)
  have h2 : ∃ z, z ∉ Submodule.span ℝ {u} := by
    by_contra h3
    have h4 : Submodule.span ℝ {u} = ⊤ := eq_top_iff.2 fun x _ => by_contra fun h5 => h3 ⟨x, h5⟩
    have h5 := finrank_span_singleton (K := ℝ) hu0
    rw [h4, finrank_top, finrank_euclideanSpace_fin] at h5
    omega
  obtain ⟨v, hv1, hv2⟩ := exists_notMem_two h1 h2
  rcases h (Submodule.span ℝ {v}) with h3 | h3
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h3 hu)
    have hc0 : c ≠ 0 := fun h4 => hu0 (by rw [← hc, h4, zero_smul])
    exact hv2 (Submodule.mem_span_singleton.2 ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
  · exact hv1 (h3 (Submodule.mem_span_singleton_self v))

theorem prop95c : stmt_prop95c := by
  intro n hn
  refine ⟨fun h => ?_, not_splitting_submodule⟩
  by_contra h1
  obtain rfl : n = 1 := by omega
  have h2 : IsSimpleModule ℝ (Rn 1) := isSimpleModule_iff_finrank_eq_one.2 finrank_euclideanSpace_fin
  have h3 : IsSimpleOrder (Submodule ℝ (Rn 1)) := (isSimpleModule_iff ℝ (Rn 1)).1 h2
  refine h ⟨⊤, ⊥, fun h4 => top_ne_bot (isBot_iff_eq_bot.1 h4), fun h4 => bot_ne_top (isTop_iff_eq_top.1 h4),
    fun x => ?_⟩
  exact (h3.eq_bot_or_eq_top x).symm.imp (fun h4 => h4.ge) fun h4 => h4.le

theorem compactSpace_subTop (n : ℕ) : @CompactSpace (Submodule ℝ (Rn n)) (subTop n) := by
  let _ := subTop n
  have h1 : IsInducing fun N : Submodule ℝ (Rn n) => N.starProjection := ⟨rfl⟩
  refine ⟨h1.isCompact_iff.2 ?_⟩
  have h2 := isCompact_range_proj (∅ : Set (Matrix (Fin n) (Fin n) ℝ))
  have h3 : (Set.range fun N : ↥(matLat (∅ : Set (Matrix (Fin n) (Fin n) ℝ))) =>
      (N : Submodule ℝ (Rn n)).starProjection) = (fun N : Submodule ℝ (Rn n) => N.starProjection) '' Set.univ := by
    ext P
    constructor
    · rintro ⟨N, rfl⟩
      exact ⟨N, trivial, rfl⟩
    · rintro ⟨N, _, rfl⟩
      exact ⟨⟨N, fun A hA => absurd hA (Set.notMem_empty A)⟩, rfl⟩
  rwa [h3] at h2

theorem prop95c_refl : stmt_prop95c_refl := by
  intro n hn
  let _ := subTop n
  have _ := compactSpace_subTop n
  have h1 := (corollary12 (Submodule ℝ (Rn n))).1 (corollary15b_all n (by omega))
  have _ := h1.2
  exact theorem13a (Submodule ℝ (Rn n)) h1.1 (not_splitting_submodule hn)

/-! ### Closed subgroups of `ℝⁿ` -/

/-- The closed subgroup `ℤv`. -/
theorem exists_zmul {n : ℕ} {v : Rn n} (hv : v ≠ 0) : ∃ C : ClosedSubgroup (Multiplicative (Rn n)),
    ∀ x : Rn n, Multiplicative.ofAdd x ∈ C ↔ ∃ k : ℤ, (k : ℝ) • v = x := by
  have h1 : IsClosed (Set.range fun k : ℤ => (k : ℝ) • v) := by
    have h2 := ((isClosedEmbedding_smul_left (𝕜 := ℝ) hv).comp Int.isClosedEmbedding_coe_real).isClosed_range
    exact h2
  let C : ClosedSubgroup (Multiplicative (Rn n)) :=
    { carrier := Multiplicative.toAdd ⁻¹' Set.range fun k : ℤ => (k : ℝ) • v
      mul_mem' := by
        rintro a b ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        have h2 : ((k + l : ℤ) : ℝ) • v = Multiplicative.toAdd a + Multiplicative.toAdd b := by
          rw [← hk, ← hl, Int.cast_add, add_smul]
        exact h2
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by
        rintro a ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        have h2 : ((-k : ℤ) : ℝ) • v = -Multiplicative.toAdd a := by
          rw [← hk, Int.cast_neg, neg_smul]
        exact h2
      isClosed' := h1.preimage continuous_toAdd }
  exact ⟨C, fun x => Iff.rfl⟩

theorem prop95d : stmt_prop95d := by
  rintro n hn ⟨p, q, hp, hq, h⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu, hu0⟩ : ∃ u : Rn n, Multiplicative.ofAdd u ∈ p ∧ u ≠ 0 := by
    by_contra h1
    refine hp fun A x hx => ?_
    have h2 : Multiplicative.toAdd x = 0 := by_contra fun h3 => h1 ⟨Multiplicative.toAdd x, hx, h3⟩
    have h3 : x = 1 := h2
    rw [h3]
    exact one_mem A
  obtain ⟨w, hw⟩ : ∃ w : Rn n, Multiplicative.ofAdd w ∉ q := by
    by_contra h1
    exact hq fun A x _ => by_contra fun h2 => h1 ⟨Multiplicative.toAdd x, h2⟩
  have h1 : IsOpen {v : Rn n | Multiplicative.ofAdd v ∉ q} := (q.isClosed'.preimage continuous_ofAdd).isOpen_compl
  have h2 : (Set.range fun k : ℤ => (k : ℝ)⁻¹ • u).Countable := Set.countable_range _
  obtain ⟨v, hv1, hv2⟩ := (h2.dense_compl ℝ).inter_open_nonempty _ h1 ⟨w, hw⟩
  have hv0 : v ≠ 0 := fun h3 => hv1 (by rw [h3]; exact one_mem q)
  obtain ⟨C, hC⟩ := exists_zmul hv0
  rcases h C with h3 | h3
  · obtain ⟨k, hk⟩ := (hC u).1 (h3 hu)
    have hk0 : (k : ℝ) ≠ 0 := fun h4 => hu0 (by rw [← hk, h4, zero_smul])
    refine hv2 ⟨k, ?_⟩
    change (k : ℝ)⁻¹ • u = v
    rw [← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  · exact hv1 (h3 ((hC v).2 ⟨1, by rw [Int.cast_one, one_smul]⟩))

theorem compactSpace_chab (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] : @CompactSpace (ClosedSubgroup G) (chab G) := by
  let _ := fell G
  let _ := chab G
  have h1 : IsInducing fun A : ClosedSubgroup G => (A : Set G) := ⟨rfl⟩
  refine ⟨h1.isCompact_iff.2 ?_⟩
  have h2 := isCompact_endLat (G := G) (Φ := ∅) fun φ hφ => absurd hφ (Set.notMem_empty φ)
  have h3 : (Set.range fun A : ↥(endLat (∅ : Set (G →* G))) => ((A : ClosedSubgroup G) : Set G)) =
      (fun A : ClosedSubgroup G => (A : Set G)) '' Set.univ := by
    ext S
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨A, trivial, rfl⟩
    · rintro ⟨A, _, rfl⟩
      exact ⟨⟨A, fun φ hφ => absurd hφ (Set.notMem_empty φ)⟩, rfl⟩
  rwa [h3] at h2

theorem prop95d_refl : stmt_prop95d_refl := by
  intro n hn
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : SecondCountableTopology (Multiplicative (Rn n)) := inferInstanceAs (SecondCountableTopology (Rn n))
  let _ := chab (Multiplicative (Rn n))
  have _ := compactSpace_chab (Multiplicative (Rn n))
  have h1 := (corollary12 (ClosedSubgroup (Multiplicative (Rn n)))).1 (corollary15c_all (Multiplicative (Rn n)))
  have _ := h1.2
  exact theorem13a (ClosedSubgroup (Multiplicative (Rn n))) h1.1 (prop95d n hn)

end FinInv.CompLat
