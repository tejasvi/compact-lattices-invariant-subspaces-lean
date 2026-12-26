import CompLat

/-! Axioms of the main theorems and of the main steps of the proof, and checks that the main theorems prove their
statements. -/

universe u v

#print axioms FinInv.CompLat.theorem11_full
#print axioms FinInv.CompLat.theorem11_red
#print axioms FinInv.CompLat.theorem11
#print axioms FinInv.CompLat.corollary12
#print axioms FinInv.CompLat.strongLat_eq
#print axioms FinInv.CompLat.functions
#print axioms FinInv.CompLat.step
#print axioms FinInv.CompLat.next
#print axioms FinInv.CompLat.next2
#print axioms FinInv.CompLat.theorem13a
#print axioms FinInv.CompLat.theorem13b
#print axioms FinInv.CompLat.polyWOT_subset
#print axioms FinInv.CompLat.theorem84
#print axioms FinInv.CompLat.corollary14
#print axioms FinInv.CompLat.corollary15a
#print axioms FinInv.CompLat.corollary15b
#print axioms FinInv.CompLat.corollary15b_all
#print axioms FinInv.CompLat.corollary15c
#print axioms FinInv.CompLat.corollary15c_all
#print axioms FinInv.CompLat.corollary15c_normal
#print axioms FinInv.CompLat.prop95a_finite
#print axioms FinInv.CompLat.prop95a_chain
#print axioms FinInv.CompLat.prop95b
#print axioms FinInv.CompLat.prop95c
#print axioms FinInv.CompLat.prop95c_refl
#print axioms FinInv.CompLat.prop95d
#print axioms FinInv.CompLat.prop95d_refl
#print axioms FinInv.CompLat.prop95e
#print axioms FinInv.CompLat.next3
#print axioms FinInv.CompLat.splitting_iff
#print axioms FinInv.CompLat.exists_flat
#print axioms FinInv.CompLat.exists_witness
#print axioms FinInv.CompLat.exists_forcing
#print axioms FinInv.CompLat.exists_arr_lab
#print axioms FinInv.CompLat.lift_est
#print axioms FinInv.CompLat.exists_lift_arr
#print axioms FinInv.CompLat.exists_lifts
#print axioms FinInv.CompLat.exists_four
#print axioms FinInv.CompLat.exists_mw
#print axioms FinInv.CompLat.exists_forced
#print axioms FinInv.CompLat.exists_varpi
#print axioms FinInv.CompLat.exists_limit3
#print axioms FinInv.CompLat.exists_W
#print axioms FinInv.CompLat.comm_of_algOf
#print axioms FinInv.CompLat.diagOf_polyWOT
#print axioms FinInv.CompLat.exists_comm_two
#print axioms FinInv.CompLat.kadisonSinger_of
#print axioms FinInv.CompLat.isCompact_closeds
#print axioms FinInv.CompLat.exists_interp
#print axioms FinInv.CompLat.finite_FL
#print axioms FinInv.CompLat.nontrivial_FL
#print axioms FinInv.CompLat.below_of_pt_le
#print axioms FinInv.CompLat.exists_arr
#print axioms FinInv.CompLat.exists_tree
#print axioms FinInv.CompLat.exists_pre
#print axioms FinInv.CompLat.exists_block
#print axioms FinInv.CompLat.exists_run
#print axioms FinInv.CompLat.exists_limit
#print axioms FinInv.CompLat.Emt.cert
#print axioms FinInv.CompLat.Emt.spectrum_eq
#print axioms FinInv.CompLat.level_pt
#print axioms FinInv.CompLat.continuous_Pz
#print axioms FinInv.CompLat.le_of_Hz_le
#print axioms FinInv.CompLat.not_finiteDimensional_Hz
#print axioms FinInv.CompLat.Hz_mem_Lat
#print axioms FinInv.CompLat.exists_clus
#print axioms FinInv.CompLat.mem_Hz_inf
#print axioms FinInv.CompLat.Pz_sup
#print axioms FinInv.CompLat.exists_pair
#print axioms FinInv.CompLat.comm_e
#print axioms FinInv.CompLat.exists_nearComm
#print axioms FinInv.CompLat.exists_coefB
#print axioms FinInv.CompLat.exists_run2
#print axioms FinInv.CompLat.exists_limit2
#print axioms FinInv.CompLat.exists_poly_hat
#print axioms FinInv.CompLat.exists_poly_comb
#print axioms FinInv.CompLat.exists_seq_poly
#print axioms FinInv.CompLat.mem_polyWOT
#print axioms FinInv.CompLat.mem_polyWOT_iff
#print axioms FinInv.CompLat.theorem11_red_of_full
#print axioms FinInv.CompLat.exists_near_both
#print axioms FinInv.CompLat.eq_zero_or_one_of_idem
#print axioms FinInv.CompLat.eq_bot_or_top_of_reducing
#print axioms FinInv.CompLat.exists_eq_Hz
#print axioms FinInv.CompLat.isHomeomorph_isoLat
#print axioms FinInv.CompLat.normalized

example : FinInv.CompLat.stmt_theorem11_full.{u} := FinInv.CompLat.theorem11_full
example : FinInv.CompLat.stmt_theorem11_red.{u} := FinInv.CompLat.theorem11_red
example : FinInv.CompLat.stmt_theorem11.{u} := FinInv.CompLat.theorem11
example : FinInv.CompLat.stmt_corollary12.{u} := FinInv.CompLat.corollary12
example : FinInv.CompLat.stmt_strongLat.{u} := FinInv.CompLat.strongLat_eq
example : FinInv.CompLat.stmt_functions.{u} := FinInv.CompLat.functions
example : FinInv.CompLat.stmt_step.{u} := FinInv.CompLat.step
example : FinInv.CompLat.stmt_next := FinInv.CompLat.next
example : FinInv.CompLat.stmt_next2 := FinInv.CompLat.next2
example : FinInv.CompLat.stmt_theorem13a.{u} := FinInv.CompLat.theorem13a
example : FinInv.CompLat.stmt_theorem13b.{u, v} := FinInv.CompLat.theorem13b
example : FinInv.CompLat.stmt_polyWOT_subset.{u} := FinInv.CompLat.polyWOT_subset
example : FinInv.CompLat.stmt_theorem84.{u, v} := FinInv.CompLat.theorem84
example : FinInv.CompLat.stmt_corollary14.{u} := FinInv.CompLat.corollary14
example : FinInv.CompLat.stmt_corollary15a.{u, v} := FinInv.CompLat.corollary15a
example : FinInv.CompLat.stmt_corollary15b := FinInv.CompLat.corollary15b
example : FinInv.CompLat.stmt_corollary15b_all := FinInv.CompLat.corollary15b_all
example : FinInv.CompLat.stmt_corollary15c.{u} := FinInv.CompLat.corollary15c
example : FinInv.CompLat.stmt_corollary15c_all.{u} := FinInv.CompLat.corollary15c_all
example : FinInv.CompLat.stmt_corollary15c_normal.{u} := FinInv.CompLat.corollary15c_normal
example : FinInv.CompLat.stmt_prop95a_finite.{u} := FinInv.CompLat.prop95a_finite
example : FinInv.CompLat.stmt_prop95a_chain.{u} := FinInv.CompLat.prop95a_chain
example : FinInv.CompLat.stmt_prop95b.{u} := FinInv.CompLat.prop95b
example : FinInv.CompLat.stmt_prop95c := FinInv.CompLat.prop95c
example : FinInv.CompLat.stmt_prop95c_refl := FinInv.CompLat.prop95c_refl
example : FinInv.CompLat.stmt_prop95d := FinInv.CompLat.prop95d
example : FinInv.CompLat.stmt_prop95d_refl := FinInv.CompLat.prop95d_refl
example : FinInv.CompLat.stmt_prop95e.{u} := FinInv.CompLat.prop95e
example : FinInv.CompLat.stmt_next3 := FinInv.CompLat.next3
