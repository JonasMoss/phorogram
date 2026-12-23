import LinearTime.Path

/-! A constant-size arithmetic expression for each predecessor after forming
prefix sums of empirical masses, pilot masses and pilot squared integrals. -/
open OracleCount OracleCount.GeneralPilot OracleCount.GridGeneral OracleCount.SharpRisk
  MeasureTheory Set
noncomputable section
namespace LinearTime

variable {G M i j n : ℕ}

def area (G : ℕ) (a b : ℝ) := (a+b)/(2*G)
def energy (G : ℕ) (a b : ℝ) := (a^2+a*b+b^2)/(3*G)

theorem area_formula (hi : i < G) (c : ℕ → ℝ) :
    (∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), hatSum G c x) = area G (c i) (c (i+1)) := by
  have hG : 0 < G := by omega
  have hg : 0 < (G:ℝ) := by positivity
  let a := c i - (c (i+1)-c i)*i
  let b := (c (i+1)-c i)*G
  have e : (∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), hatSum G c x) =
      ∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), a + b*x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (cell_le G i)] at hx
    obtain ⟨hl,hr⟩ := (cell_mem hG).mp hx
    rw [hatSum_cell hi c hl hr]
    unfold a b
    ring
  rw [e,intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun x : ℝ => b*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id]
  unfold a b area
  field_simp
  ring

def accumulate (A : ℕ → ℝ → ℝ → ℝ) (G : ℕ) (q : ℝ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, A G (q (gp G i)) (q (gp G (i+1)))

/-- The selected spline may be refined without changing any integral. -/
theorem prefix_integral {q : ℝ → ℝ} (hq : Continuous q) (hG : 0 < G)
    (hc : ∃ c, ∀ x ∈ Icc (0:ℝ) 1, q x = hatSum G c x)
    {A : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (ha : ∀ i < G, ∀ c, (∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), F (hatSum G c x)) =
      A G (c i) (c (i+1))) (hj : j ≤ G) :
    accumulate A G q j = prim (fun x => F (q x)) (gp G j) := by
  obtain ⟨c,he⟩ := hc
  have node (i : ℕ) (hi : i ≤ G) : q (gp G i) = c i :=
    (he _ ⟨gp_nonneg _ _,(gp_le_one hG).mpr hi⟩).trans (hatSum_node hG hi c)
  unfold accumulate prim
  have hi : ∀ i < j, IntervalIntegrable (fun x => F (q x)) volume
      (gp G i) (gp G (i+1)) := fun _ _ => (hF.comp hq).intervalIntegrable _ _
  have h0 : gp G 0 = 0 := by simp [gp]
  rw [← h0,← intervalIntegral.sum_integral_adjacent_intervals (a := gp G) hi]
  apply Finset.sum_congr rfl
  intro i hi
  have hil := (Finset.mem_range.mp hi).trans_le hj
  rw [node i hil.le,node (i+1) hil,← ha i hil c]
  simp only [gp,Nat.cast_add,Nat.cast_one]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (cell_le G i)] at hx
  rw [he x (cell_subset hil hx)]

def masses (G : ℕ) (X : Fin n → ℝ) (j : ℕ) :=
  ∑ k ∈ Finset.range j, sampleMass X (gp G k) (gp G (k+1))

theorem masses_eq (hG : 0 < G) (X : Fin n → ℝ) (j : ℕ) :
    masses G X j = leftCDF X (gp G j) - leftCDF X (gp G 0) := by
  induction j with
  | zero => simp [masses]
  | succ j ih =>
    rw [masses,Finset.sum_range_succ,← masses,ih,sampleMass_eq X
      ((gp_le hG).mpr (Nat.le_succ j))]
    ring

def lookup (G : ℕ) (P U V : ℕ → ℝ) : Cost := fun i j =>
  V j - V i + ((P j-P i) - (U j-U i))^2 / (gp G j-gp G i)
    - (U j-U i)^2 / (gp G j-gp G i)

theorem lookup_eq (hG : 0 < G) {q : ℝ → ℝ} (hq : Continuous q)
    (hc : ∃ c, ∀ x ∈ Icc (0:ℝ) 1, q x = hatSum G c x)
    (X : Fin n → ℝ) (hi : i < j) (hj : j ≤ G) :
    lookup G (masses G X) (accumulate area G q) (accumulate energy G q) i j =
      edge G q X i j := by
  have hU (k : ℕ) (hk : k ≤ G) : accumulate area G q k = prim q (gp G k) :=
    prefix_integral hq hG hc (F := id) continuous_id (fun _ hi => area_formula hi) hk
  have hV (k : ℕ) (hk : k ≤ G) : accumulate energy G q k =
      prim (fun x => q x^2) (gp G k) := by
    apply prefix_integral hq hG hc (F := fun t => t^2) (by fun_prop) _ hk
    intro a ha c
    rw [hatSum_sq_cell ha]
    unfold energy
    ring
  have h := (gp_lt hG).mpr hi
  rw [lookup,edge,hU j hj,hU i (hi.le.trans hj),hV i (hi.le.trans hj),hV j hj,
    prim_sub (f := fun x => q x ^ 2) (hq.pow 2),masses_eq hG,masses_eq hG,sub_sub_sub_cancel_right,
    loss_centered hq h 0,massErr,sampleMass_eq X h.le]
  simp

theorem path_congr {c d : Cost} (h : ∀ i j, i < j → j ≤ G → c i j = d i j)
    (hj : j ≤ G) : path G c j = path G d j := by
  have hopt (i : ℕ) (hi : i ≤ G) : opt c i = opt d i := le_antisymm
    (opt_mono fun a b hab hb => (h a b hab (hb.trans hi)).le)
    (opt_mono fun a b hab hb => (h a b hab (hb.trans hi)).ge)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [path,path]
    | succ j =>
      have hp : parent c j = parent d j := by
        apply congrArg (best (m := j))
        funext i
        rw [hopt i (i.isLt.le.trans hj),h i _ i.isLt hj]
      rw [path,path,hp,ih _ (parent d j).isLt ((parent d j).isLt.le.trans hj)]

end LinearTime
