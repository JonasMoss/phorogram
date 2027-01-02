import MenuOrder.Bad

/-! # Points with irregular density, and the noise of long intervals -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {k m L p : ℕ}

theorem lev_nonneg (hD : Dens f f') (n N l : ℕ) : 0 ≤ lev f n N l := by
  have := sub_nonneg.2 (hD.mono (gp_mono N l.le_succ))
  unfold lev nu; positivity

/-- An irregular point has a density of the order of its variation nearby. -/
theorem irr_point (hD : Dens f f') (hk : k ∈ Finset.Ico 1 N) (h : ¬ Steady f n N L k) :
    lev f n N (k-1) + lev f n N k ≤
      12 * (var (lev f n N) (min (k+16^L) N) - var (lev f n N) (k-16^L)) := by
  rw [Finset.mem_Ico] at hk
  have p1 : 1 ≤ 16^L := Nat.one_le_pow _ _ (by norm_num)
  set α := lev f n N with hα
  set a := k-16^L with ha
  set b := min (k+16^L) N with hb
  have ka : a ≤ k-1 := by rw [ha]; exact Nat.sub_le_sub_left p1 k
  have kb : k ≤ b := le_min (Nat.le_add_right _ _) hk.2.le
  have hd {x y : ℕ} (hx : x ∈ Finset.Icc a b) (hy : y ∈ Finset.Icc a b) :
      α x - α y ≤ var α b - var α a := by
    rw [Finset.mem_Icc] at hx hy
    have a1 := var_mono α hx.1
    have a2 := var_mono α hx.2
    have a3 := var_mono α hy.1
    have a4 := var_mono α hy.2
    rcases le_total x y with h | h
    · have := sub_le_var (α := α) h; rw [abs_le] at this; linarith
    · have := sub_le_var (α := α) h; rw [abs_le] at this; linarith
  unfold Steady at h
  push Not at h
  obtain ⟨l, hl, l', hl', h1⟩ := h
  have hq {q : ℕ} (hq : q ∈ Finset.Icc a b) : α q ≤ 6*(var α b - var α a) := by
    have h0 := hd hl hl
    have h2 := hd hq hl
    have h3 := hd hl hl'
    have h4 : 0 ≤ α l := lev_nonneg hD n N l
    rcases h4.eq_or_lt with h5 | h5
    · linarith
    · have := h1 h5
      linarith
  have q1 := hq (q := k-1) (Finset.mem_Icc.2 ⟨ka, by omega⟩)
  have q2 := hq (q := k) (Finset.mem_Icc.2 ⟨by omega, kb⟩)
  linarith

theorem irr_sum (hD : Dens f f') : ∑ k ∈ Finset.Ico 1 N, (if Steady f n N L k then 0 else
    (lev f n N (k-1) + lev f n N k)) ≤ 24*16^L * var (lev f n N) N := by
  set α := lev f n N with hα
  have h1 : ∀ k ∈ Finset.Ico 1 N, (if Steady f n N L k then 0 else (α (k-1) + α k)) ≤
      12 * ∑ q ∈ Finset.range N, if q ∈ Finset.Ico (k-16^L) (k+16^L) then |α (q+1) - α q| else 0 := by
    intro k hk
    have h0 : 0 ≤ ∑ q ∈ Finset.range N,
        if q ∈ Finset.Ico (k-16^L) (k+16^L) then |α (q+1) - α q| else 0 :=
      Finset.sum_nonneg fun q _ => by split_ifs <;> positivity
    split_ifs with h
    · linarith
    · refine (irr_point hD hk h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hk' := Finset.mem_Ico.1 hk
      have hab : k - 16^L ≤ min (k+16^L) N :=
        le_min ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)) ((Nat.sub_le _ _).trans hk'.2.le)
      unfold var
      rw [← Finset.sum_Ico_eq_sub _ hab, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => abs_nonneg _
      rw [Finset.mem_Ico, lt_min_iff] at hq
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨hq.2.2, hq.1, hq.2.1⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ q ∈ Finset.range N, ∑ k ∈ Finset.Ico 1 N,
      (if q ∈ Finset.Ico (k-16^L) (k+16^L) then |α (q+1) - α q| else 0) ≤
        2*16^L * |α (q+1) - α q| := by
    intro q _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h4 : ((Finset.Ico 1 N).filter fun k => q ∈ Finset.Ico (k-16^L) (k+16^L)) ⊆
        Finset.Ico (q+1-16^L) (q+1+16^L) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      generalize 16^L = R at *
      omega
    have h5 := Finset.card_le_card h4
    rw [Nat.card_Ico] at h5
    have h6 : ((Finset.Ico 1 N).filter fun k => q ∈ Finset.Ico (k-16^L) (k+16^L)).card ≤
        2*16^L := by generalize 16^L = R at *; omega
    exact_mod_cast h6
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at h3
  change _ ≤ 2*16^L * var α N at h3
  linarith

/-! ### Long intervals -/

/-- One plus the sum of the sixth powers of the slopes near l. -/
def far (g : ℕ → ℝ) (N l : ℕ) : ℝ := 1 + ∑ u ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc (l-2*u) (l+u),
  if i + u ≤ N then MeshExcess.slope g i (i+u) ^ (2*3) else 0

theorem far_nonneg (g : ℕ → ℝ) (N l : ℕ) : 0 ≤ far g N l := by
  refine add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ => ?_)
  split_ifs
  · exact (even_two_mul 3).pow_nonneg _
  · exact le_rfl

theorem far_dom (g : ℕ → ℝ) (N : ℕ) : Dominates (far g N) g N := by
  intro i j l hij hj h1 h2
  have p6 (x : ℝ) : 0 ≤ x^(2*3) := (even_two_mul 3).pow_nonneg _
  have h3 := Finset.single_le_sum (f := fun u => ∑ i ∈ Finset.Icc (l-2*u) (l+u),
      if i + u ≤ N then MeshExcess.slope g i (i+u) ^ (2*3) else 0)
    (fun u _ => Finset.sum_nonneg fun i _ => by split_ifs; exacts [p6 _, le_rfl])
    (show j-i ∈ Finset.Icc 1 N from Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have h4 := Finset.single_le_sum (f := fun i' =>
      if i' + (j-i) ≤ N then MeshExcess.slope g i' (i'+(j-i)) ^ (2*3) else 0)
    (s := Finset.Icc (l-2*(j-i)) (l+(j-i)))
    (fun i _ => by split_ifs; exacts [p6 _, le_rfl]) (Finset.mem_Icc.2 ⟨show _ ≤ i by omega, h1⟩)
  rw [show i + (j-i) = j by omega, ite_eq_left hj] at h4
  have h5 : MeshExcess.slope g i j ^ 2 ≤ 1 + MeshExcess.slope g i j ^ (2*3) := by
    set y := MeshExcess.slope g i j ^ 2 with hy
    have : MeshExcess.slope g i j ^ (2*3) = y^3 := by rw [hy, pow_mul]
    have hy0 : 0 ≤ y := sq_nonneg _
    rw [this]
    rcases le_total y 1 with h | h
    · have : 0 ≤ y^3 := by positivity
      linarith
    · have := le_self_pow₀ h (show 3 ≠ 0 by norm_num)
      linarith
  unfold far
  linarith

theorem sq_sum_le (N : ℕ) : ∑ u ∈ Finset.Icc 1 N, 1/(u:ℝ)^2 ≤ 2 - 1/(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have h : 1/(((N+1:ℕ):ℝ))^2 ≤ 1/(N:ℝ) - 1/((N+1:ℕ):ℝ) := by
      push_cast
      rw [div_sub_div _ _ hN'.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The mean of `far` is bounded. -/
theorem far_mean (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) (l : ℕ) :
    Integrable (fun X => far (noi f X N) N l) (iidLaw (densLaw f) n) ∧
    ∫ X, far (noi f X N) N l ∂iidLaw (densLaw f) n ≤ 1 + 8*(cmo f' σ 3 * top f') := by
  have hprob := hD.prob
  have hn : 0 < n := pos_of_wid (by omega) hNn
  have hc := cmo_pos f' σ 3
  have ht := top_ge f'
  have one (u i : ℕ) (hu : 1 ≤ u) :
      Integrable (fun X => if i + u ≤ N then MeshExcess.slope (noi f X N) i (i+u) ^ (2*3) else 0)
        (iidLaw (densLaw f) n) ∧
      ∫ X, (if i + u ≤ N then MeshExcess.slope (noi f X N) i (i+u) ^ (2*3) else 0)
        ∂iidLaw (densLaw f) n ≤ cmo f' σ 3 * top f' / (u:ℝ)^3 := by
    have hu' : (0:ℝ) < u := by exact_mod_cast hu
    split_ifs with h
    · have e : ((i+u:ℕ):ℝ) - i = u := by push_cast; ring
      have h1 := noi_pow hD hN hNn (show i < i+u by omega) h (p := 3) (by norm_num)
      have h2 := noi_int hD hn hN (show i ≤ i+u by omega) h (2*3)
      rw [e] at h1
      unfold MeshExcess.slope
      simp only [e, div_pow]
      refine ⟨h2.div_const _, ?_⟩
      rw [integral_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ cmo f' σ 3 * top f' * (u:ℝ)^3 * (u:ℝ)^3 := by gcongr
        _ = _ := by ring
    · refine ⟨integrable_const _, ?_⟩
      rw [integral_zero]; positivity
  have h2 (u : ℕ) (hu : u ∈ Finset.Icc 1 N) := integrable_finsetSum (μ := iidLaw (densLaw f) n)
    (Finset.Icc (l-2*u) (l+u)) fun i _ => (one u i (Finset.mem_Icc.1 hu).1).1
  have h3 := integrable_finsetSum _ h2
  refine ⟨(integrable_const _).add h3, ?_⟩
  unfold far
  rw [integral_add (integrable_const _) h3, integral_finsetSum _ h2]
  have h4 : ∀ u ∈ Finset.Icc 1 N, ∫ X, ∑ i ∈ Finset.Icc (l-2*u) (l+u),
      (if i + u ≤ N then MeshExcess.slope (noi f X N) i (i+u) ^ (2*3) else 0) ∂iidLaw (densLaw f) n ≤
      4*(cmo f' σ 3 * top f') * (1/(u:ℝ)^2) := by
    intro u hu
    have hu1 := (Finset.mem_Icc.1 hu).1
    have hu' : (0:ℝ) < u := by exact_mod_cast hu1
    rw [integral_finsetSum _ fun i _ => (one u i hu1).1]
    refine (Finset.sum_le_sum fun i _ => (one u i hu1).2).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h5 : ((l + u + 1 - (l - 2*u) : ℕ):ℝ) ≤ 4*u := by
      exact_mod_cast (show l + u + 1 - (l - 2*u) ≤ 4*u by omega)
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h6 := Finset.sum_le_sum h4
  rw [← Finset.mul_sum] at h6
  have h7 := mul_le_mul_of_nonneg_left (sq_sum_le N) (show 0 ≤ 4*(cmo f' σ 3 * top f') by positivity)
  have h8 : 0 ≤ 1/(N:ℝ) := by positivity
  have h9 : 0 ≤ 4*(cmo f' σ 3 * top f') * (1/(N:ℝ)) := by positivity
  simp only [integral_const, probReal_univ, one_smul]
  linarith

theorem wvar_mean (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) (α : ℕ → ℝ) :
    Integrable (fun X => wvar α (far (noi f X N) N) N) (iidLaw (densLaw f) n) ∧
    ∫ X, wvar α (far (noi f X N) N) N ∂iidLaw (densLaw f) n ≤
      (1 + 8*(cmo f' σ 3 * top f')) * var α N := by
  have h := fun l (_ : l ∈ Finset.range N) => ((far_mean hD hN hNn l).1.const_mul |α (l+1) - α l|)
  unfold wvar
  refine ⟨integrable_finsetSum _ h, ?_⟩
  rw [integral_finsetSum _ h, var, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (far_mean hD hN hNn l).2 (abs_nonneg _)

end OracleCount.MenuOrder
