import CompLat

/-! Axioms of the main theorems and of the main steps of the proof, and checks that the main theorems prove their
statements. -/

universe u

#print axioms FinInv.CompLat.theorem11_full
#print axioms FinInv.CompLat.theorem11_red
#print axioms FinInv.CompLat.theorem11
#print axioms FinInv.CompLat.corollary12
#print axioms FinInv.CompLat.strongLat_eq
#print axioms FinInv.CompLat.functions
#print axioms FinInv.CompLat.step
#print axioms FinInv.CompLat.next
#print axioms FinInv.CompLat.next2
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
