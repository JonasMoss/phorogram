module
public import RegularSecond.AIC.LogShare

/-! # Gaussian likelihood tails across the integer menu
See oracle/notes/regular-ranking.md sections 13.2 and 15.13. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

theorem menu_eventual {P : ℕ → Prop} (hp : ∀ᶠ m in atTop, P m) :
    ∀ᶠ n in atTop, ∀ m ∈ menu n, P m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [menu_ge (r := 0) (by norm_num) N] with n h m hm
  have b := h m hm
  rw [rpow_zero,mul_one] at b
  exact hN m (by exact_mod_cast b)

theorem vector_bound (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hn : 0 < n)
    (hmM : m ≤ M) (hd : m ∣ M)
    (u : good f m ∧ cross f m m ≤ fisher f f'/12+1)
    (v : good f M ∧ cross f M M ≤ fisher f f'/12+1) :
    ∑ i, vec f n M m i * vec f n M m i ≤
      (6*(fisher f f'/12+1)) * (1/((n:ℝ)*m^2)) := by
  have hM := hm.trans_le hmM
  have q : (m:ℝ)/M ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hmM)
  have jp := fisher_pos hf hc hb
  set J := fisher f f'/12+1
  have hp : 0 < J := by unfold J; positivity
  have a : -(2*J) ≤ (m:ℝ)/M * cross f m M := by
    have b := (abs_le.mp (cross_bound hf u.1 v.1)).1
    nlinarith [mul_le_mul_of_nonneg_left (show -(2*J) ≤ cross f m M by linarith [u.2,v.2])
      (by positivity : 0 ≤ (m:ℝ)/M)]
  have b : -(2*J) ≤ (m:ℝ)/M * cross f M m := by
    have b := (abs_le.mp (cross_bound hf v.1 u.1)).1
    nlinarith [mul_le_mul_of_nonneg_left (show -(2*J) ≤ cross f M m by linarith [u.2,v.2])
      (by positivity : 0 ≤ (m:ℝ)/M)]
  have d : (m:ℝ)/M*(m/M)*cross f M M ≤ J := by
    calc
      _ ≤ 1*1*J := by
        refine (mul_le_mul_of_nonneg_left v.2 (by positivity : 0 ≤ (m:ℝ)/M*(m/M))).trans ?_
        gcongr
      _ = _ := by ring
  have l : fineCross f n M m m ≤ 6*J := by
    rw [fine_eq hf hc hb hm hm hM hd hd hn u.1 u.1 v.1]
    linarith [u.2]
  unfold fineCross at l
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  convert l using 1
  ring

theorem fluct_tail (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (t : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ m ∈ menu n, ∀ z : ℝ,
      (normalLaw (Fin n.factorial)).real
        {w | z * (D * √(vSize n m)) ≤ |fluct f n n.factorial m t w|} ≤
        2 * exp (1-z) := by
  set C := (1+t)^2 + 6*(fisher f f'/12+1)
  have hj := fisher_pos hf hc hb
  have cp : 0 < C := by unfold C; positivity
  set D := √C + 4*|1+t|
  have dp : 0 < D := by unfold D; positivity
  have u := eventually_good hf hc hb
  have top : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  refine ⟨D,dp,?_⟩
  filter_upwards [menu_eventual u,top.eventually u,menu_facts,eventually_gt_atTop 0]
    with n b v a hn m hm z
  obtain ⟨mp,mn⟩ := a.2 m hm
  have hd := Nat.dvd_factorial mp mn
  have mo : (1:ℝ) ≤ m := by exact_mod_cast mp
  have vp : 0 < vSize n m := by unfold vSize; positivity
  have h1 : 1 / n ≤ √(vSize n m) := by
    refine le_sqrt_of_sq_le ?_
    rw [vSize, div_pow, one_pow]
    have : (1:ℝ) / n ^ 2 ≤ m / n ^ 2 := by gcongr
    linarith [(by positivity : (0:ℝ) ≤ 1 / (n * m ^ 2))]
  have eq : D * √(vSize n m) = √(D^2 * vSize n m) := by
    rw [sqrt_mul (by positivity),sqrt_sq dp.le]
  rw [eq]
  refine gauss_tail (by rw [tiltMat,Matrix.IsSymm,Matrix.transpose_smul,mat_symm])
    (tilt_op hf hc hb mp (Nat.factorial_pos _) hd n t) _ (by positivity) ?_ ?_ z
  · rw [← eq]
    calc
      _ = 4*|1+t| * (1/n) := by ring
      _ ≤ _ := by gcongr; unfold D; linarith [sqrt_nonneg C]
  · rw [gVar,tilt_cov,← gVar,matrix_var hf hc hb mp (Nat.factorial_pos _) hd]
    have hvec := vector_bound hf hc hb mp hn (mn.trans (Nat.self_le_factorial _)) hd (b m hm) v
    have d : C ≤ D^2 := by
      calc C = √C ^ 2 := (sq_sqrt cp.le).symm
           _ ≤ _ := by gcongr; unfold D; linarith [abs_nonneg (1+t)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right d vp.le)
    have w : (m:ℝ)/(2*n^2) ≤ vSize n m := by
      unfold vSize
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      gcongr; nlinarith
    have x : 1/((n:ℝ)*m^2) ≤ vSize n m := le_add_of_nonneg_left (by positivity)
    unfold C
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left w (sq_nonneg _))
      (hvec.trans (mul_le_mul_of_nonneg_left x (by positivity)))

def bridgeNoise (f : ℝ → ℝ) (n M m : ℕ) (t : ℝ) (w : Fin M → ℝ) :=
  fluct f n M m t w - white f n M w M / n * bias f m

theorem menu_tail (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (t : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ z : ℝ, 0 ≤ z →
      (normalLaw (Fin n.factorial)).real
        {w | ∃ m ∈ menu n, z * (D * √(vSize n m)) <
          |bridgeNoise f n n.factorial m t w|} ≤ (n+1:ℝ) * (2 * exp (1-z)) := by
  obtain ⟨D,dp,hu⟩ := fluct_tail hf hc hb t
  refine ⟨D+1,by positivity,?_⟩
  have hv := (scaled_bias_zero hf hc hb).abs.eventually_lt_const
    (show |(0:ℝ)| < 1 by norm_num)
  filter_upwards [hu,menu_eventual hv,menu_facts,eventually_gt_atTop 0] with n u v a hn z hz
  let E (m : ℕ) := {w | z * (D * √(vSize n m)) ≤ |fluct f n n.factorial m t w|}
  let F := {w | z * √n ≤ |white f n n.factorial w n.factorial|}
  let μ := normalLaw (Fin n.factorial)
  have b : μ.real (⋃ m ∈ menuF n, E m) ≤ n * (2 * exp (1-z)) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum (fun m hm => u m (mem_menuF.mp hm).2 z)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    gcongr
    exact card_menuF n
  rw [add_mul,one_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le (⋃ m ∈ menuF n, E m) F).trans
    (add_le_add b (white_tail hf hn (Nat.factorial_pos _) z)))
  rintro w ⟨m,hm,hw⟩
  have mp : (0:ℝ) < m := by exact_mod_cast (a.2 m hm).1
  have np : (0:ℝ) < n := by positivity
  by_cases fw : w ∈ F
  · exact .inr fw
  left
  refine Set.mem_iUnion₂.mpr ⟨m,mem_menuF.mpr ⟨a.2 m hm,hm⟩,?_⟩
  have r : √n / n * (1/m:ℝ) ≤ √(vSize n m) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,div_pow,sq_sqrt np.le,div_pow,one_pow,vSize]
    exact le_trans (le_of_eq (show (n:ℝ)/n^2 * (1/m^2) = 1/(n*m^2) by field_simp))
      (le_add_of_nonneg_left (by positivity))
  have hb' : |bias f m| ≤ 1/m := by
    have d : |(m:ℝ) * bias f m| < 1 := v m hm
    rw [abs_mul,abs_of_pos mp,mul_comm] at d
    exact (le_div_iff₀ mp).mpr d.le
  have e : |white f n n.factorial w n.factorial / n * bias f m| ≤ z * √(vSize n m) := by
    rw [abs_mul,abs_div,abs_of_pos np]
    calc
      _ ≤ z * √n / n * (1/m:ℝ) := by
        have h : |white f n n.factorial w n.factorial| ≤ z * √n := (not_le.mp fw).le
        gcongr
      _ = z * (√n / n * (1/m:ℝ)) := by ring
      _ ≤ _ := by gcongr
  unfold bridgeNoise at hw
  change z * (D * √(vSize n m)) ≤ _
  have p := hw.trans_le (abs_sub _ _)
  linarith

end OracleCount.RegularSecond.AIC.LogScore
