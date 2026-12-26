import FinInv.SpecCompLatEx
import FinInv.CompLatCor

/-!
# Examples: compact lattices of subspaces

The statements of `FinInv/SpecCompLatEx.lean`, that is, Corollary 1.5, (a) and (b), of T. S. Tomar, "Compact lattices
of invariant subspaces", version 3. By `corollary12` one has to show that the lattice is a compact ordered lattice
with at least two elements.

* `isEmbedding_seq`: let `x_k` be a dense sequence in `H`. The strong operator topology on a set `𝓛` of closed subspaces
  is the topology of the map `N ↦ (P_N x_k)_k` into the product of countably many copies of `H`. So it is metrizable.
* `isClosed_le_sot`: the order is closed, since `M ⊆ N` if and only if `‖P_M x‖ ≤ ‖P_N x‖` for all `x`.
* `corollary15a : stmt_corollary15a`.
* `isCompact_range_proj`: the orthogonal projections onto the invariant subspaces of `ℝⁿ` are the operators `P` with
  `P = P² = P*` and `A P = P A P` for the given matrices `A`. They form a closed bounded set, and this is compact.
* `corollary15b : stmt_corollary15b`: on this compact set the topology of the norm is the strong operator topology.
  `corollary15b_all : stmt_corollary15b_all` is the case without matrices.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology TopologicalSpace ISP

universe u v

section Sot

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

theorem norm_cproj_le (N : Submodule 𝕜 H) (h : IsClosed (N : Set H)) (x : H) : ‖cproj N h x‖ ≤ ‖x‖ := by
  have _ : CompleteSpace N := h.completeSpace_coe
  exact N.norm_starProjection_apply_le x

theorem mem_iff_cproj {N : Submodule 𝕜 H} (h : IsClosed (N : Set H)) {x : H} : x ∈ N ↔ cproj N h x = x := by
  have _ : CompleteSpace N := h.completeSpace_coe
  exact (Submodule.starProjection_eq_self_iff (K := N)).symm

theorem mem_iff_norm_cproj {N : Submodule 𝕜 H} (h : IsClosed (N : Set H)) {x : H} : x ∈ N ↔ ‖cproj N h x‖ = ‖x‖ := by
  have _ : CompleteSpace N := h.completeSpace_coe
  exact N.mem_iff_norm_starProjection x

theorem cproj_cproj {M N : Submodule 𝕜 H} (hM : IsClosed (M : Set H)) (hN : IsClosed (N : Set H)) (h : M ≤ N) (x : H) :
    cproj M hM (cproj N hN x) = cproj M hM x := by
  have _ : CompleteSpace M := hM.completeSpace_coe
  have _ : CompleteSpace N := hN.completeSpace_coe
  exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) x

theorem le_iff_cproj {M N : Submodule 𝕜 H} (hM : IsClosed (M : Set H)) (hN : IsClosed (N : Set H)) :
    M ≤ N ↔ ∀ x, ‖cproj M hM x‖ ≤ ‖cproj N hN x‖ := by
  refine ⟨fun h x => ?_, fun h x hx => (mem_iff_norm_cproj hN).2 (le_antisymm (norm_cproj_le N hN x) ?_)⟩
  · rw [← cproj_cproj hM hN h]
    exact norm_cproj_le M hM _
  · have h1 := h x
    rwa [(mem_iff_cproj hM).1 hx] at h1

variable (𝓛 : Set (Submodule 𝕜 H)) (h : ∀ N ∈ 𝓛, IsClosed (N : Set H))

theorem continuous_cproj (x : H) :
    @Continuous ↥𝓛 H (sotTop 𝓛 h) _ fun N => cproj (N : Submodule 𝕜 H) (h N N.2) x := by
  let _ := sotTop 𝓛 h
  have h1 : Continuous fun (N : ↥𝓛) (x : H) => cproj (N : Submodule 𝕜 H) (h N N.2) x := continuous_induced_dom
  exact (continuous_apply x).comp h1

/-- The strong operator topology is given by the values at a dense sequence. -/
theorem isEmbedding_seq [SeparableSpace H] : @IsEmbedding ↥𝓛 (ℕ → H) (sotTop 𝓛 h) _
    fun N k => cproj (N : Submodule 𝕜 H) (h N N.2) (denseSeq H k) := by
  obtain ⟨F, hF⟩ : ∃ F : ↥𝓛 → ℕ → H, F = fun (N : ↥𝓛) k => cproj (N : Submodule 𝕜 H) (h N N.2) (denseSeq H k) :=
    ⟨_, rfl⟩
  rw [← hF]
  have h1 : sotTop 𝓛 h = TopologicalSpace.induced F Pi.topologicalSpace := by
    refine le_antisymm ?_ ?_
    · let _ := sotTop 𝓛 h
      refine continuous_iff_le_induced.1 (continuous_pi fun k => ?_)
      rw [hF]
      exact continuous_cproj 𝓛 h _
    · let _ := TopologicalSpace.induced F Pi.topologicalSpace
      have h2 : Continuous F := continuous_induced_dom
      refine continuous_iff_le_induced.1 (continuous_pi fun x => ?_)
      refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
      obtain ⟨ε, hε, h3⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨k, hk⟩ := (denseRange_denseSeq H).exists_dist_lt x hε
      refine ⟨fun N => F N k, (continuous_apply k).comp h2, fun N => h3 ?_⟩
      rw [hF]
      change dist (cproj (N : Submodule 𝕜 H) (h N N.2) x) (cproj (N : Submodule 𝕜 H) (h N N.2) (denseSeq H k)) < ε
      rw [dist_eq_norm, ← map_sub]
      refine lt_of_le_of_lt (norm_cproj_le _ _ _) ?_
      rwa [← dist_eq_norm]
  let _ := sotTop 𝓛 h
  refine ⟨⟨h1⟩, fun M N hMN => Subtype.ext ?_⟩
  have h2 : ∀ x, cproj (M : Submodule 𝕜 H) (h M M.2) x = cproj (N : Submodule 𝕜 H) (h N N.2) x := fun x => by
    refine congrFun ((denseRange_denseSeq H).equalizer (cproj (M : Submodule 𝕜 H) (h M M.2)).continuous
      (cproj (N : Submodule 𝕜 H) (h N N.2)).continuous (funext fun k => ?_)) x
    rw [hF] at hMN
    exact congrFun hMN k
  refine le_antisymm ((le_iff_cproj (h M M.2) (h N N.2)).2 fun x => (h2 x ▸ le_rfl))
    ((le_iff_cproj (h N N.2) (h M M.2)).2 fun x => (h2 x ▸ le_rfl))

theorem isClosed_le_sot : @IsClosed (↥𝓛 × ↥𝓛) (@instTopologicalSpaceProd _ _ (sotTop 𝓛 h) (sotTop 𝓛 h))
    {p | p.1 ≤ p.2} := by
  let _ := sotTop 𝓛 h
  have h1 : {p : ↥𝓛 × ↥𝓛 | p.1 ≤ p.2} = ⋂ x : H, {p | ‖cproj (p.1 : Submodule 𝕜 H) (h p.1 p.1.2) x‖ ≤
      ‖cproj (p.2 : Submodule 𝕜 H) (h p.2 p.2.2) x‖} := by
    ext p
    rw [Set.mem_iInter]
    exact le_iff_cproj (h p.1 p.1.2) (h p.2 p.2.2)
  rw [h1]
  exact isClosed_iInter fun x => isClosed_le (((continuous_cproj 𝓛 h x).comp continuous_fst).norm)
    (((continuous_cproj 𝓛 h x).comp continuous_snd).norm)

variable {𝓛}

theorem exists_sup (hL : IsSubspaceLattice 𝓛) (a b : ↥𝓛) :
    ∃ c : ↥𝓛, a ≤ c ∧ b ≤ c ∧ ∀ d : ↥𝓛, a ≤ d → b ≤ d → c ≤ d := by
  have h1 : ({(a : Submodule 𝕜 H), (b : Submodule 𝕜 H)} : Set (Submodule 𝕜 H)) ⊆ 𝓛 :=
    Set.insert_subset a.2 (Set.singleton_subset_iff.2 b.2)
  have h2 := hL.span_mem _ h1
  rw [sSup_pair] at h2
  have h3 := Submodule.le_topologicalClosure ((a : Submodule 𝕜 H) ⊔ (b : Submodule 𝕜 H))
  exact ⟨⟨_, h2⟩, (le_sup_left (a := (a : Submodule 𝕜 H)) (b := (b : Submodule 𝕜 H))).trans h3,
    (le_sup_right (a := (a : Submodule 𝕜 H)) (b := (b : Submodule 𝕜 H))).trans h3, fun d had hbd =>
      Submodule.topologicalClosure_minimal _ (sup_le had hbd) (hL.closed d d.2)⟩

theorem exists_inf (hL : IsSubspaceLattice 𝓛) (a b : ↥𝓛) :
    ∃ c : ↥𝓛, c ≤ a ∧ c ≤ b ∧ ∀ d : ↥𝓛, d ≤ a → d ≤ b → d ≤ c := by
  have h1 : ({(a : Submodule 𝕜 H), (b : Submodule 𝕜 H)} : Set (Submodule 𝕜 H)) ⊆ 𝓛 :=
    Set.insert_subset a.2 (Set.singleton_subset_iff.2 b.2)
  have h2 := hL.sInf_mem _ h1
  rw [sInf_pair] at h2
  exact ⟨⟨_, h2⟩, inf_le_left (a := (a : Submodule 𝕜 H)) (b := (b : Submodule 𝕜 H)),
    inf_le_right (a := (a : Submodule 𝕜 H)) (b := (b : Submodule 𝕜 H)), fun d had hbd =>
      SemilatticeInf.le_inf (d : Submodule 𝕜 H) (a : Submodule 𝕜 H) (b : Submodule 𝕜 H) had hbd⟩

theorem isLUB_of_forall {X : Type*} [Preorder X] {a b c : X} (h1 : a ≤ c) (h2 : b ≤ c)
    (h3 : ∀ d, a ≤ d → b ≤ d → c ≤ d) : IsLUB {a, b} c :=
  ⟨by rintro x (rfl | rfl); exacts [h1, h2],
    fun d hd => h3 d (hd (Set.mem_insert _ _)) (hd (Set.mem_insert_of_mem _ rfl))⟩

theorem isGLB_of_forall {X : Type*} [Preorder X] {a b c : X} (h1 : c ≤ a) (h2 : c ≤ b)
    (h3 : ∀ d, d ≤ a → d ≤ b → d ≤ c) : IsGLB {a, b} c :=
  ⟨by rintro x (rfl | rfl); exacts [h1, h2],
    fun d hd => h3 d (hd (Set.mem_insert _ _)) (hd (Set.mem_insert_of_mem _ rfl))⟩

/-- A compact complete lattice of closed subspaces is a compact ordered lattice. -/
theorem isCompactOrderedLattice_sot [SeparableSpace H] (hL : IsSubspaceLattice 𝓛)
    (hc : @CompactSpace ↥𝓛 (sotTop 𝓛 hL.closed)) : @IsCompactOrderedLattice ↥𝓛 (sotTop 𝓛 hL.closed) _ := by
  let _ := sotTop 𝓛 hL.closed
  refine ⟨hc, (isEmbedding_seq 𝓛 hL.closed).metrizableSpace, isClosed_le_sot 𝓛 hL.closed, fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨c, h1, h2, h3⟩ := exists_sup hL a b
    exact ⟨c, isLUB_of_forall h1 h2 h3⟩
  · obtain ⟨c, h1, h2, h3⟩ := exists_inf hL a b
    exact ⟨c, isGLB_of_forall h1 h2 h3⟩

theorem nontrivial_subspaceLattice [Nontrivial H] (hL : IsSubspaceLattice 𝓛) : Nontrivial ↥𝓛 := by
  have h1 := hL.sInf_mem ∅ (Set.empty_subset _)
  have h2 := hL.span_mem ∅ (Set.empty_subset _)
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, fun h3 => ?_⟩
  have h4 : sInf ∅ = (sSup ∅ : Submodule 𝕜 H).topologicalClosure := congrArg Subtype.val h3
  rw [sInf_empty, sSup_empty, (Submodule.closed_of_finiteDimensional ⊥).submodule_topologicalClosure_eq] at h4
  exact top_ne_bot h4

end Sot

/-- **Corollary 1.5(a).** -/
theorem corollary15a : stmt_corollary15a.{u, v} := by
  intro 𝕜 _ H _ _ _ _ _ 𝓛 hL hc
  let _ := sotTop 𝓛 hL.closed
  exact (corollary12 ↥𝓛).2 ⟨isCompactOrderedLattice_sot hL hc, nontrivial_subspaceLattice hL⟩

/-! ### Subspaces of `ℝⁿ` -/

section Rn

variable {n : ℕ} (𝒜 : Set (Matrix (Fin n) (Fin n) ℝ))

theorem mem_matLat_iff {N : Submodule ℝ (Rn n)} : N ∈ matLat 𝒜 ↔ ∀ A ∈ 𝒜, N ≤ N.comap (Matrix.toEuclideanLin A) :=
  Iff.rfl

theorem isSubspaceLattice_matLat : IsSubspaceLattice (matLat 𝒜) where
  closed N _ := N.closed_of_finiteDimensional
  sInf_mem 𝓢 h𝓢 := fun A hA x hx => (Submodule.mem_sInf).2 fun N hN =>
    h𝓢 hN A hA x ((Submodule.mem_sInf).1 hx N hN)
  span_mem 𝓢 h𝓢 := by
    rw [(Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq, mem_matLat_iff]
    exact fun A hA => sSup_le fun N hN => ((mem_matLat_iff 𝒜).1 (h𝓢 hN) A hA).trans
      (Submodule.comap_mono (le_sSup hN))

/-- The projections form a compact set. -/
theorem isCompact_range_proj : IsCompact (Set.range fun N : ↥(matLat 𝒜) =>
    (N : Submodule ℝ (Rn n)).starProjection) := by
  have h1 : (Set.range fun N : ↥(matLat 𝒜) => (N : Submodule ℝ (Rn n)).starProjection) =
      {P : Rn n →L[ℝ] Rn n | P * P = P} ∩ {P | star P = P} ∩ ⋂ A ∈ 𝒜, ⋂ x : Rn n,
        {P | P (Matrix.toEuclideanLin A (P x)) = Matrix.toEuclideanLin A (P x)} := by
    ext P
    constructor
    · rintro ⟨N, rfl⟩
      refine ⟨⟨?_, ?_⟩, Set.mem_iInter₂.2 fun A hA => Set.mem_iInter.2 fun x => ?_⟩
      · exact (isStarProjection_starProjection (U := (N : Submodule ℝ (Rn n)))).isIdempotentElem
      · exact (isStarProjection_starProjection (U := (N : Submodule ℝ (Rn n)))).isSelfAdjoint
      · exact Submodule.starProjection_eq_self_iff.2 (N.2 A hA _ (Submodule.starProjection_apply_mem _ x))
    · rintro ⟨⟨h2, h3⟩, h4⟩
      obtain ⟨K, hK, h5⟩ := isStarProjection_iff_eq_starProjection.1 (⟨h2, h3⟩ : IsStarProjection P)
      refine ⟨⟨K, fun A hA x hx => ?_⟩, h5.symm⟩
      have h6 := Set.mem_iInter.1 (Set.mem_iInter₂.1 h4 A hA) x
      have h7 : P x = x := by
        rw [h5]
        exact Submodule.starProjection_eq_self_iff.2 hx
      change P (Matrix.toEuclideanLin A (P x)) = Matrix.toEuclideanLin A (P x) at h6
      rw [h7, h5] at h6
      exact Submodule.starProjection_eq_self_iff.1 h6
  have _ : ProperSpace (Rn n →L[ℝ] Rn n) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Rn n →L[ℝ] Rn n))
    (r := 1)).subset ?_)
  · rw [h1]
    refine ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_eq continuous_star continuous_id)).inter (isClosed_biInter fun A _ => isClosed_iInter fun x => ?_)
    have hx : Continuous fun P : Rn n →L[ℝ] Rn n => Matrix.toEuclideanLin A (P x) :=
      (LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.clm_apply continuous_const)
    exact isClosed_eq (continuous_id.clm_apply hx) hx
  · rintro _ ⟨N, rfl⟩
    exact mem_closedBall_zero_iff.2 (Submodule.starProjection_norm_le _)

theorem compactSpace_projTop : @CompactSpace ↥(matLat 𝒜) (projTop (matLat 𝒜)) := by
  let _ := projTop (matLat 𝒜)
  have h1 : IsInducing fun N : ↥(matLat 𝒜) => (N : Submodule ℝ (Rn n)).starProjection := ⟨rfl⟩
  refine ⟨h1.isCompact_iff.2 ?_⟩
  rw [Set.image_univ]
  exact isCompact_range_proj 𝒜

/-- The topology of the norm is the strong operator topology. -/
theorem projTop_eq : projTop (matLat 𝒜) = sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed := by
  have h1 : projTop (matLat 𝒜) ≤ sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed := by
    let _ := projTop (matLat 𝒜)
    have h2 : Continuous fun N : ↥(matLat 𝒜) => (N : Submodule ℝ (Rn n)).starProjection := continuous_induced_dom
    exact continuous_iff_le_induced.1 (continuous_pi fun x => h2.clm_apply continuous_const)
  have h2 : @T2Space _ (sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed) := by
    let _ := sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed
    exact (isEmbedding_seq (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed).t2Space
  have h3 := compactSpace_projTop 𝒜
  refine le_antisymm h1 ?_
  have h4 : @Continuous _ _ (projTop (matLat 𝒜)) (sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed) id :=
    continuous_id_iff_le.2 h1
  have h5 := (@isHomeomorph_iff_continuous_bijective _ _ (projTop (matLat 𝒜))
    (sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed) id h3 h2).2 ⟨h4, Function.bijective_id⟩
  refine TopologicalSpace.le_def.2 fun U hU => ?_
  have h6 := @IsHomeomorph.isOpenMap _ _ (projTop (matLat 𝒜))
    (sotTop (matLat 𝒜) (isSubspaceLattice_matLat 𝒜).closed) id h5 U hU
  rwa [Set.image_id] at h6

theorem corollary15b : stmt_corollary15b := by
  intro n hn 𝒜
  have _ : Nontrivial (Rn n) := by
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact inferInstance
  have h1 := compactSpace_projTop 𝒜
  rw [projTop_eq] at h1 ⊢
  exact corollary15a ℝ (Rn n) (matLat 𝒜) (isSubspaceLattice_matLat 𝒜) h1

theorem corollary15b_all : stmt_corollary15b_all := by
  intro n hn
  obtain ⟨T, e, he⟩ := corollary15b n hn ∅
  have h0 : ∀ N : Submodule ℝ (Rn n), N ∈ matLat (∅ : Set (Matrix (Fin n) (Fin n) ℝ)) := fun N A hA =>
    absurd hA (Set.notMem_empty A)
  let i : Submodule ℝ (Rn n) ≃o ↥(matLat (∅ : Set (Matrix (Fin n) (Fin n) ℝ))) :=
    { toFun := fun N => ⟨N, h0 N⟩, invFun := fun N => N, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_rel_iff' := Iff.rfl }
  let _ : TopologicalSpace (Submodule ℝ (Rn n)) :=
    TopologicalSpace.induced (fun N : Submodule ℝ (Rn n) => N.starProjection) inferInstance
  let _ := projTop (matLat (∅ : Set (Matrix (Fin n) (Fin n) ℝ)))
  let _ := strongLat T
  have h1 : IsInducing i := ⟨(induced_compose (f := i)
    (g := fun N : ↥(matLat (∅ : Set (Matrix (Fin n) (Fin n) ℝ))) => (N : Submodule ℝ (Rn n)).starProjection)).symm⟩
  have h2 : IsHomeomorph i := (Equiv.toHomeomorphOfIsInducing i.toEquiv h1).isHomeomorph
  exact ⟨T, i.trans e, he.comp h2⟩

end Rn

end FinInv.CompLat
