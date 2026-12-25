import FinInv.SpecContLatD
import FinInv.ContLatATop
import FinInv.ContLatEBase

/-!
# A countable base of the Lawson topology gives a countable basis

* `basis_of_lawson : stmt_basis_of_lawson`. Let `𝒰` be a countable base of the Lawson topology. The elements `inf U`,
  `U ∈ 𝒰`, are join-dense: if `a ≪ b`, there is `U ∈ 𝒰` with `b ∈ U ⊆ {x : a ≪ x}`, and then `a ≤ inf U ≤ b`. Now
  Lemma 12.2 (`lem_base`) gives a countable basis. (The paper shows that these elements themselves form a basis.)
* `secondCountable_wijsmanB`: the Wijsman topology on a set of subspaces of a separable space has a countable base,
  because it is given by the numbers `dist(x_k, N)` for a dense sequence `x_k`.
* `basis_of_homeomorph : stmt_basis_of_homeomorph`, and `wijsmanB_eq : stmt_wijsmanB`.
-/

namespace FinInv.ContLat

open ISP TopologicalSpace

universe u v

/-- **Proposition 9.3**, first part. -/
theorem basis_of_lawson : stmt_basis_of_lawson.{u} := by
  intro L _ hL hsc
  refine (lem_base L hL).2 ?_
  let _ := Topology.lawson L
  refine ⟨sInf '' countableBasis L, (countable_countableBasis L).image _, fun b =>
    ⟨{c | c ∈ sInf '' countableBasis L ∧ c ≤ b}, fun c hc => hc.1, fun c hc => hc.2, fun c hc => ?_⟩⟩
  refine (hL b).2 fun a ha => ?_
  obtain ⟨U, hU, hbU, hUa⟩ := (isBasis_countableBasis L).exists_subset_of_mem_open
    (show b ∈ {g | WayBelow a g} from ha) (isOpen_wayBelow (basis_univ hL) a)
  exact (le_sInf fun x hx => (hUa hx).le).trans (hc ⟨⟨U, hU, rfl⟩, sInf_le hbU⟩)

/-- On inner product spaces `wijsmanB` is `wijsman`. -/
theorem wijsmanB_eq : stmt_wijsmanB.{v} := fun _ _ _ _ => rfl

/-- The Wijsman topology on a set of subspaces of a separable space has a countable base. -/
theorem secondCountable_wijsmanB {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] [SeparableSpace X]
    (𝒩 : Set (Submodule ℂ X)) : @SecondCountableTopology ↥𝒩 (wijsmanB 𝒩) := by
  let F : ↥𝒩 → ℕ → ℝ := fun N k => Metric.infDist (denseSeq X k) ((N : Submodule ℂ X) : Set X)
  have h1 : wijsmanB 𝒩 = TopologicalSpace.induced F Pi.topologicalSpace := by
    refine le_antisymm ?_ ?_
    · let _ := wijsmanB 𝒩
      have h2 : Continuous fun (N : ↥𝒩) (x : X) => Metric.infDist x ((N : Submodule ℂ X) : Set X) :=
        continuous_induced_dom
      exact continuous_iff_le_induced.1 (continuous_pi fun k => (continuous_apply (denseSeq X k)).comp h2)
    · let _ := TopologicalSpace.induced F Pi.topologicalSpace
      have h2 : Continuous F := continuous_induced_dom
      refine continuous_iff_le_induced.1 (continuous_pi fun x => ?_)
      refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
      obtain ⟨ε, hε, h3⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨k, hk⟩ := (denseRange_denseSeq X).exists_dist_lt x hε
      refine ⟨fun N => F N k, (continuous_apply k).comp h2, fun N => h3 ?_⟩
      have h4 := Metric.infDist_le_infDist_add_dist (s := ((N : Submodule ℂ X) : Set X)) (x := x) (y := denseSeq X k)
      have h5 := Metric.infDist_le_infDist_add_dist (s := ((N : Submodule ℂ X) : Set X)) (x := denseSeq X k) (y := x)
      rw [dist_comm (denseSeq X k) x] at h5
      rw [Real.dist_eq, abs_lt]
      constructor <;> dsimp only [F] <;> linarith
  rw [h1]
  exact secondCountableTopology_induced _ _ F

/-- **Proposition 9.3**, second part. -/
theorem basis_of_homeomorph : stmt_basis_of_homeomorph.{u, v} := by
  intro L _ hL X _ _ _ _ T e he
  refine basis_of_lawson L hL ?_
  let _ := Topology.lawson L
  let _ := wijsmanB (LatB T)
  have _ : SecondCountableTopology ↥(LatB T) := secondCountable_wijsmanB (LatB T)
  exact he.isInducing.secondCountableTopology

end FinInv.ContLat
