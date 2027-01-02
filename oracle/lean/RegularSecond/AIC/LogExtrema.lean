module
public import RegularSecond.AIC.LogWindow
public import Mathlib.Combinatorics.Pigeonhole
/-! # Both extremes of the centered likelihood forms
See oracle/notes/regular-ranking.md sections 13.3 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {a : ℕ → ℝ} {R : ℕ → ℕ} {W : ℕ → Finset ℕ} {s t : ℝ}

theorem win_op (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (hr : refines a R) (hw : LocalWindow a W) (s t : ℝ) :
    ∀ᶠ n in atTop, ∀ m ∈ W n, (winA f a W s t n (R n) m).IsSymm ∧
      OpBound (winA f a W s t n (R n) m) (((W n).card:ℝ)^(-(1/4):ℝ)) := by
  obtain ⟨L, -, hL⟩ := (nearF_basis _).eventually_iff.mp
    (hr.and ((nearF_m ha).eventually_gt_atTop 0))
  have hd := residual_pos t
  have big := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp hw.large
  filter_upwards [hw.close L, hw.close 1, ha.eventually_gt_atTop 0,
    hw.large.eventually_gt_atTop 0, eventually_gt_atTop 0,
    big.eventually_ge_atTop (2*|s| * |1+t|/√(residual t))] with n u v p q hn h m hm
  have hcard : ((W n).card:ℝ) ≤ 2*a n := by
    have sub : W n ⊆ Icc 1 ⌊2*a n⌋₊ := by
      intro i hi
      have h := (v i hi).2
      simp only [Nat.cast_one,one_mul] at h
      exact mem_Icc.mpr ⟨(hL (u i hi)).2, Nat.le_floor (by linarith [(le_abs_self ((i:ℝ)-a n))])⟩
    have h := card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  constructor
  · apply cenA_symm _ hm
    intro i _
    rw [rawA, tiltMat, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_smul, mat_symm]
  have ho (i) (hi : i ∈ W n) := Maxima.opBound_smul
    (tilt_op hf hc hb (hL (u i hi)).2 (hn.trans_le (hL (u i hi)).1.1)
      (hL (u i hi)).1.2 n t) (factor a s t n)
  have hq : 2 * (|factor a s t n| * (|1+t|/(2*n:ℝ))) ≤
      ((W n).card:ℝ)^(-(1/4):ℝ) := by
    set N := ((W n).card:ℝ)
    change 2*|s| * |1+t|/√(residual t) ≤ N ^ (1/4:ℝ) at h
    have hsqrt : √N ≤ 2 * √(a n / 2) := by
      rw [← Real.sqrt_mul_self (show (0:ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt (by change N ≤ 2*a n at hcard; linarith)
    have hn' : (0:ℝ) < n := by positivity
    rw [factor, abs_div, abs_of_pos (sqrt_pos.mpr (mul_pos (by positivity) hd)),
      show a n / (2*(n:ℝ)^2) = a n / 2 / (n:ℝ)^2 by ring,
      sqrt_mul (by positivity), sqrt_div (by positivity), sqrt_sq hn'.le]
    calc
      _ = (2*|s| * |1+t|/√(residual t)) / (2 * √(a n / 2)) := by field_simp
      _ ≤ N ^ (1/4:ℝ) / √N := by gcongr
      _ = _ := by rw [sqrt_eq_rpow, ← rpow_sub q]; norm_num
  have h0 : OpBound (winA f a W s t n (R n) m)
      (2 * (|factor a s t n| * (|1+t|/(2*n:ℝ)))) := opBound_cen ho hm
  exact ⟨h0.1.trans hq, fun w => (h0.2 w).trans (by gcongr)⟩

def Y (f : ℝ → ℝ) (a : ℕ → ℝ) (W : ℕ → Finset ℕ) (s t : ℝ) (n M m : ℕ) :=
  gForm (winA f a W s t n M m) (winB f a W s t n M m)

theorem win_upper (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    (hw : LocalWindow a W) (hs : s ^ 2 = 1) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ∃ m : ↥(W n), (1+ε)*gLevel (W n).card < Y f a W s t n (R n) m w})
      atTop (𝓝 0) := by
  have op := win_op hf hc hb ha hr hw s t
  simpa only [Y, mul_one] using maxima_upper_tendsto
    (κ := fun n => Fin (R n)) (ι := fun n => ↥(W n))
    (A := fun n i => winA f a W s t n (R n) i)
    (b := fun n i => winB f a W s t n (R n) i)
    (q := fun n => ((W n).card:ℝ)^(-(1/4):ℝ)) (c := 1/4)
    one_pos (by norm_num) hw.large (by simp)
    (by filter_upwards [op] with n h i; exact (h i i.2).1)
    (by filter_upwards [op] with n h i; exact (h i i.2).2)
    (Eventually.of_forall fun _ => le_rfl)
    (fun δ hδ => by
      obtain ⟨T,hT⟩ := win_cov hf hc hb ha cube hr hw hs t hδ
      filter_upwards [hT] with n h i
      have u := (abs_le.mp (h i i.2 i i.2 (.inl rfl))).2
      rw [ite_eq_left rfl] at u
      rw [gVar, one_pow, mul_one]
      linarith) he

private theorem thin (I : Finset ℕ) (T : ℕ) (h : T+1 ≤ I.card) :
    ∃ J ⊆ I, I.card ≤ (2*(T+1))*J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (T:ℝ) ≤ |(i:ℝ)-j| := by
  let d := T+1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := I) (t := range d) (f := fun i => i % d) (n := I.card / d)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hd)) (nonempty_range_iff.mpr hd.ne')
    (by rw [card_range]; exact Nat.mul_div_le _ _)
  let J := I.filter fun i => i % d = y
  refine ⟨J,filter_subset _ _,?_,?_⟩
  · have h1 : 1 ≤ J.card := (Nat.div_pos h hd).trans_le hy
    have h2 : d * (I.card / d) ≤ d * J.card := Nat.mul_le_mul_left _ hy
    have h3 : d ≤ d * J.card := Nat.le_mul_of_pos_right _ h1
    change I.card ≤ 2*d*J.card
    rw [mul_assoc]
    have := Nat.mod_add_div I.card d
    have := Nat.mod_lt I.card hd
    omega
  have aux (i) (hi : i ∈ J) (j) (hj : j ∈ J) (lt : i < j) : (T:ℝ) ≤ (j:ℝ)-i := by
    have heq : Nat.ModEq d i j :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) heq.dvd'
    rw [le_sub_iff_add_le]
    exact_mod_cast (show T+i ≤ j by omega)
  intro i hi j hj ne
  rcases ne.lt_or_gt with lt|lt
  · rw [abs_sub_comm]; exact (aux i hi j hj lt).trans (le_abs_self _)
  · exact (aux j hj i hi lt).trans (le_abs_self _)

private theorem levels {N K C e : ℝ} (he : 0 < e) (he1 : e < 1)
    (hK : 1 ≤ K) (hKN : K ≤ N) (hC : 0 < C) (hN : N ≤ C*K)
    (hbig : log C / e ≤ log N) :
    (1-e) * gLevel N ≤ gLevel K ∧ gLevel K ≤ gLevel N := by
  have pk : 0 < K := by linarith
  have pn : 0 < N := pk.trans_le hKN
  have hl := log_le_log pn hN
  rw [log_mul hC.ne' pk.ne'] at hl
  rw [div_le_iff₀ he] at hbig
  constructor
  · apply (abs_le_of_sq_le_sq' _ (gLevel_nonneg K)).2
    rw [mul_pow, gLevel_sq hK, gLevel_sq (hK.trans hKN)]
    have aux : (1-e)^2 ≤ 1-e := by nlinarith
    exact (mul_le_mul_of_nonneg_right aux
      (mul_nonneg zero_le_two (log_nonneg (hK.trans hKN)))).trans (by linarith)
  · exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (log_le_log pk hKN) zero_le_two)

theorem win_lower (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    (hw : LocalWindow a W) (hs : s ^ 2 = 1) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ∀ m : ↥(W n), Y f a W s t n (R n) m w < (1-ε)*gLevel (W n).card})
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun _ =>
    hx.trans_le measureReal_nonneg, fun x hx => ?_⟩
  set e := min (ε/2) (min (1/2) (x/2))
  have ep : 0 < e := by positivity
  have e1 : e < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have ex : e < x := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨δ,hδ,N₀,hmax⟩ := maximaLower e ⟨ep,e1⟩
  obtain ⟨T,hT⟩ := win_cov hf hc hb ha cube hr hw hs t hδ
  set C := (↑(2*(T+1) : ℕ):ℝ)
  have cp : 0 < C := by unfold C; positivity
  have op := win_op hf hc hb ha hr hw s t
  have small := opNorm_mul_level (c := 1/4) (q := fun n => ((W n).card:ℝ)^(-(1/4):ℝ))
    (by norm_num) hw.large (Eventually.of_forall fun _ => le_rfl) hδ
  filter_upwards [op, hT, small, hw.large.eventually_ge_atTop (↑(T+1:ℕ)),
    hw.large.eventually_ge_atTop (C * max 1 N₀),
    (tendsto_log_atTop.comp hw.large).eventually_ge_atTop (log C / e)]
    with n hop cov hsmall h1 h2 h3
  obtain ⟨J,sub,hJ,sep⟩ := thin (W n) T (by exact_mod_cast h1)
  set N := ((W n).card:ℝ)
  set K := (J.card:ℝ)
  have hNK : N ≤ C*K := by unfold N C K; exact_mod_cast hJ
  have hKN : K ≤ N := Nat.cast_le.mpr (card_le_card sub)
  have hK : max 1 N₀ ≤ K := le_of_mul_le_mul_left (h2.trans hNK) cp
  obtain ⟨low,high⟩ := levels ep e1 ((le_max_left _ _).trans hK) hKN cp hNK h3
  set q := N^(-(1/4):ℝ)
  have pq : 0 ≤ q := by unfold q N; positivity
  have key := hmax (Fin (R n)) (↥J)
    (fun i => winA f a W s t n (R n) i) (fun i => winB f a W s t n (R n) i) q
    (by rw [Fintype.card_coe]; exact (le_max_right _ _).trans hK)
    (fun i => (hop i (sub i.2)).1) (fun i => (hop i (sub i.2)).2)
    (by rw [Fintype.card_coe]; exact (mul_le_mul_of_nonneg_left high pq).trans hsmall)
    (fun i => by
      have h := cov i (sub i.2) i (sub i.2) (.inl rfl)
      rw [ite_eq_left rfl] at h
      exact h)
    (fun i j ne => by
      have neq : i.val ≠ j.val := fun h => ne (Subtype.ext h)
      have h := cov i (sub i.2) j (sub j.2) (.inr (sep i i.2 j j.2 neq))
      rw [ite_eq_right neq, sub_zero] at h
      exact (abs_le.mp h).2)
  rw [Fintype.card_coe] at key
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_) key) ex
  intro w hw' i
  apply (hw' ⟨i, sub i.2⟩).trans_le
  have h : 1-ε ≤ (1-e)*(1-e) := by
    have hle : e ≤ ε/2 := min_le_left _ _
    nlinarith [sq_nonneg e]
  refine (mul_le_mul_of_nonneg_right h (gLevel_nonneg N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left low (by linarith)

end OracleCount.RegularSecond.AIC.LogScore
