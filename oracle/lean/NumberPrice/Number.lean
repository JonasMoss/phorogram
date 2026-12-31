import NumberPrice.Bounds

/-! # The loss and the gap at a number of bins

The least width is of order n^(-1/3) and the number k of bins has k w → z. If p is a price for z, then loss
and gap have limits that are read off at p. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ}

/-- All losses and centred gaps at once, with functions D and S that are read off block curves. -/
theorem values (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ε p₀ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1/2) (hε : 0 < ε) (hp₀ : 0 ≤ p₀) : ∃ (D S : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧
      Touch (sl f c) (ext f) D S p₀ ε ∧ |S 1 - (packedLoss f c - 2)| ≤ ε ∧ |D 1 - packedLoss f c| ≤ ε ∧
      ∀ᶠ n in atTop, ∀ (τ : ℝ) (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d →
        0 ≤ τ → n*w n*τ ≤ κ → ∀ g : Numbers (w n) → ℝ, (∀ k, |g k - k*w n| ≤ ρ) →
        (sampleLaw f n).real {X | ∃ k : Numbers (w n), δ ≤ k*w n ∧ (ε < |n*w n*listLoss f d k X - D (g k)| ∨
          ε < |cgap f d k X - (D (g k) - S (g k))|)} ≤ ε := by
  obtain ⟨B, hB, htop⟩ := dual_top h hc (show 0 < ε/4 by positivity)
  let e := min (ε/8) (1/8)
  have he : 0 < e := by positivity
  have e1 : e ≤ ε/8 := min_le_left _ _
  have e2 : e ≤ 1/8 := min_le_right _ _
  obtain ⟨D, S, κ, ρ, hκ, hρ, hdual, H⟩ := anchor_dual h hne hc (ι := Unit) (w := fun _ => w) (fun _ => hw) hδ
    he (p₀ := max p₀ B) (hp₀.trans (le_max_left _ _))
  have S1 := htop D S _ e (le_max_right _ _) (le_min (by linarith) (by linarith)) (hdual.touch le_rfl le_rfl)
  obtain ⟨r, hr, hr2, T⟩ := top_loss h hne hc hw (show 0 < ε/4 by positivity)
  obtain ⟨κ', hκ', T⟩ := T (1/4) (by norm_num)
  have D1 : |D 1 - packedLoss f c| ≤ e + ε/4 := by
    obtain ⟨n, a1, a2, a3⟩ := ((H ()).and (T.and (width_window hc (show 0 < min (min ρ r) (1/2) by
      positivity) hw))).exists
    obtain ⟨n2, hpos, hle, hone, -⟩ := a3
    obtain ⟨w1, w2⟩ := le_min_iff.mp hle
    obtain ⟨w1, w3⟩ := le_min_iff.mp w1
    generalize w n = w at *
    have hτ : 0 < min κ κ'/(n*w) := by
      have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have eτ : n*w*(min κ κ'/(n*w)) = min κ κ' := by
      have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      field_simp
    choose d hd hd' using fun k : Numbers w => exists_nearBest n hpos k.2.1 k.2.2 hτ
    obtain ⟨b1, -⟩ := a1 _ d ⟨hd, hd'⟩ hτ.le (eτ.le.trans (min_le_left _ _))
      (fun k => if 1 - ρ ≤ k*w then 1 else k*w) fun k => by
        have := k.2.2
        split_ifs with h1
        · rw [abs_le]; constructor <;> linarith
        · rw [sub_self, abs_zero]; exact hρ.le
    have b2 := a2 _ d ⟨hd, hd'⟩ hτ.le (eτ.le.trans (min_le_right _ _))
    obtain ⟨X, hX1, hX2⟩ := exists_good h.h1 b1 b2 (by linarith)
    have hw1 : w ≤ 1 := by linarith
    let k : Numbers w := ⟨⌊1/w⌋₊, Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hpos]; linarith), by
      rw [← le_div_iff₀ hpos]; exact Nat.floor_le (by positivity)⟩
    have hk : 1 - w < k*w := by
      have h1 : 1/w < ((k:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hpos] at h1; linarith
    have c1 : |n*w*listLoss f d k X - D 1| ≤ e := by
      by_contra hlt
      refine hX1 ⟨k, by linarith, ?_⟩
      rw [ite_eq_left (by linarith)]; exact not_le.mp hlt
    have c2 : |n*w*listLoss f d k X - packedLoss f c| ≤ ε/4 := by
      by_contra hlt
      exact hX2 ⟨k, by linarith, not_le.mp hlt⟩
    rw [abs_le] at *
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  refine ⟨D, S, κ, ρ, hκ, hρ, hdual.touch (le_max_left _ _) (show e ≤ ε by linarith),
    S1.trans (by linarith), D1.trans (by linarith), ?_⟩
  filter_upwards [H ()] with n hn τ d hd hτ0 hτ g hg
  obtain ⟨b1, b2⟩ := hn τ d hd hτ0 hτ g hg
  have := sampleLaw_prob h.h1 n
  refine (measureReal_mono (s₂ := _ ∪ _) ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add b1 b2).trans (by linarith)))
  rintro X ⟨k, hk, hX | hX⟩
  · exact .inl ⟨k, hk, by linarith⟩
  · refine .inr ⟨k, hk, ?_⟩
    change e < |cgap f d k X - (D (g k) - (S (g k) - S 1 + D 1 - 2))|
    by_contra hlt
    have c1 := abs_le.mp (not_lt.mp hlt)
    have c2 := abs_le.mp S1
    have c3 := abs_le.mp D1
    refine absurd hX (not_lt.mpr ?_)
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

/-- vD and vS are the limits of loss and score at z: every pair D, S of functions read off block
curves is close to them at z. -/
def Reads (f : ℝ → ℝ) (c z vD vS : ℝ) : Prop := ∀ ε > 0, ∃ η > 0, ∃ p₀ ≥ 0, ∀ (D S : ℝ → ℝ) (e : ℝ),
  e ≤ η → Touch (sl f c) (ext f) D S p₀ e → |S 1 - (packedLoss f c - 2)| ≤ e → |D 1 - packedLoss f c| ≤ e →
    |D z - vD| ≤ ε ∧ |S z - vS| ≤ ε

theorem reads_price (h : FactorFour.Density f) {c z p : ℝ} (hz : |z| ≤ 1)
    (hp : IsPrice (sl f c) (ext f) z p) :
    Reads f c z (lossAt (sl f c) (ext f) p) (curve (sl f c) (ext f) p 0 - p*z) := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  intro ε hε
  obtain ⟨η, hη, H⟩ := dual_value P hp hz hε
  exact ⟨η, hη, |p|, abs_nonneg _, fun D S e he hD _ _ => H D S |p| e le_rfl he hD⟩

theorem reads_top (f : ℝ → ℝ) (c : ℝ) : Reads f c 1 (packedLoss f c) (packedLoss f c - 2) :=
  fun ε hε => ⟨ε, hε, 0, le_rfl, fun _ _ _ he _ h1 h2 => ⟨h2.trans he, h1.trans he⟩⟩

theorem reads_unique (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {z a b a' b' : ℝ} (h1 : Reads f c z a b) (h2 : Reads f c z a' b') : a = a' ∧ b = b' := by
  have key : ∀ ε > 0, |a - a'| ≤ ε ∧ |b - b'| ≤ ε := fun ε hε => by
    obtain ⟨η, hη, p, hp, H⟩ := h1 (ε/2) (half_pos hε)
    obtain ⟨η', hη', p', hp', H'⟩ := h2 (ε/2) (half_pos hε)
    have hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(c*(n:ℝ)^(-(1/3):ℝ))) atTop (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [Real.rpow_neg hn'.le]; field_simp
    obtain ⟨D, S, -, -, -, -, k1, k2, k3, -⟩ := values h hne hc hw (δ := 1/2) (p₀ := max p p') (by norm_num)
      le_rfl (show 0 < min η η' by positivity) (hp.trans (le_max_left _ _))
    obtain ⟨u1, u2⟩ := H D S _ (min_le_left _ _) (k1.mono (le_max_left _ _)) k2 k3
    obtain ⟨v1, v2⟩ := H' D S _ (min_le_right _ _) (k1.mono (le_max_right _ _)) k2 k3
    rw [abs_le] at u1 u2 v1 v2 ⊢
    rw [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [u1.1, u1.2, u2.1, u2.2, v1.1, v1.2, v2.1, v2.2]
  refine ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)),
    sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))⟩
  · simpa using (key ε hε).1
  · simpa using (key ε hε).2

/-- **All prices for z give the same loss.** At z = 1 it is the loss of the equal bins of least width. -/
theorem price_loss_unique (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {z p : ℝ} (hz : |z| ≤ 1) (hp : IsPrice (sl f c) (ext f) z p) :
    (∀ s, IsPrice (sl f c) (ext f) z s → lossAt (sl f c) (ext f) s = lossAt (sl f c) (ext f) p) ∧
      (z = 1 → lossAt (sl f c) (ext f) p = packedLoss f c) := by
  refine ⟨fun s hs => (reads_unique h hne hc (reads_price h hz hs) (reads_price h hz hp)).1, fun e => ?_⟩
  subst e
  exact (reads_unique h hne hc (reads_price h hz hp) (reads_top f c)).1

/-- Means of loss and gap near z. -/
theorem number_limit (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {z vD vS : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) (hv : Reads f c z vD vS) {ε : ℝ} (hε : 0 < ε) : ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧
      ∀ᶠ n in atTop, ∀ (τ : ℝ) (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d →
        0 ≤ τ → n*w n*τ ≤ κ → ∀ k : Numbers (w n), |k*w n - z| ≤ ρ →
        |n*w n*∫ X, listLoss f d k X ∂sampleLaw f n - vD| ≤ ε ∧ |n*w n*meanGap f d k - (vD - vS)| ≤ ε := by
  have hδ : 0 < z/2 := half_pos hz
  obtain ⟨A, a₁, V, hA, -, hV, Hb⟩ := bounds h hne hc hw hδ
  obtain ⟨η, hη, p₀, hp₀, hv⟩ := hv (ε/16) (by positivity)
  let s := ε/(4*V)
  have hs : 0 < s := by positivity
  let M := (2*A)^2/(4*s) + (|vD| + |vD - vS|)
  have hM : 0 < M := by positivity
  let e := min (min η (ε/8)) (ε/(4*M))
  have he : 0 < e := by positivity
  have e1 : e ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ ε/8 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : M*e ≤ ε/4 := by
    calc M*e ≤ M*(ε/(4*M)) := by gcongr; exact min_le_right _ _
      _ = ε/4 := by field_simp
  obtain ⟨D, S, κ, ρ, hκ, hρ, k1, k2, k3, H⟩ := values h hne hc hw hδ (by linarith) he hp₀
  obtain ⟨v1, v2⟩ := hv D S e e1 k1 k2 k3
  refine ⟨min κ 1, min ρ (z/2), by positivity, by positivity, ?_⟩
  filter_upwards [H, Hb, err_small h hc hw hδ (show 0 < ε/4 by positivity), width_window hc one_pos hw]
    with n hn hb herr hwin τ d hd hτ0 hτ k hk
  obtain ⟨n2, hpos, -, hone, -⟩ := hwin
  obtain ⟨E, E1, -, i2, vE, hb⟩ := hb
  obtain ⟨iL, iG, -, hb⟩ := hb τ d hd hτ0 (hτ.trans (min_le_right _ _))
  have hP := hn τ d hd hτ0 (hτ.trans (min_le_left _ _)) (fun l => if |l*w n - z| ≤ ρ then z else l*w n)
    fun l => by
      split_ifs with h1
      · rwa [abs_sub_comm]
      · rw [sub_self, abs_zero]; exact hρ.le
  have := sampleLaw_prob h.h1 n
  have hk2 : z/2 ≤ k*w n := by
    have := (abs_le.mp (hk.trans (min_le_right _ _))).1; linarith
  obtain ⟨j1, j2⟩ := herr k hk2
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  have mL : Measurable (listLoss f d k) := hd.loss_meas hpos h.h1 k
  have mG : Measurable (cgap f d k) := (((mL.sub_const _).sub (hd.score_meas hpos k)).sub
    ((center_meas h.h1).const_mul 2)).const_mul _
  -- the two bad sets
  have small : ∀ (Y : (Fin n → ℝ) → ℝ) (v : ℝ), (∀ X, e < |Y X - v| →
      e < |n*w n*listLoss f d k X - D z| ∨ e < |cgap f d k X - (D z - S z)|) →
      (sampleLaw f n).real {X | e < |Y X - v|} ≤ e := fun Y v hY => by
    refine (measureReal_mono fun X hX => ?_).trans hP
    refine ⟨k, hk2, ?_⟩
    simp only [ite_eq_left (hk.trans (min_le_left _ _))]
    exact hY X hX
  have fin : ∀ v b : ℝ, |v| ≤ |vD| + |vD - vS| → b ≤ 2*A → 0 ≤ b →
      ((b^2/(4*s) + |v|)*e ≤ ε/4) := fun v b hv hb hb0 => by
    refine le_trans ?_ e3
    simp only [M]; gcongr
  have sV : s*V = ε/4 := by simp only [s]; field_simp
  have vv1 := abs_le.mp v1
  have vv2 := abs_le.mp v2
  constructor
  · have main := mean_near (Y := fun X => n*w n*listLoss f d k X) (E := E) (B := fun _ => 0) (A := A) (b := 0)
      (V := V) (v := vD) (ε := ε/4) (s := s) (η := e) (U := {X | e < |n*w n*listLoss f d k X - D z|}) hs
      ((iL k).const_mul _) i2 (integrable_const _) ?_ vE (by simp)
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((mL.const_mul _).sub_const _)))
      (small _ _ fun X hX => .inl hX) (fun X hX => ?_) (by positivity)
    · rw [integral_const_mul] at main
      have := fin vD A (by linarith [abs_nonneg (vD - vS)]) (by linarith) hA.le
      linarith
    · filter_upwards [hb] with X hX
      have x0 : 0 ≤ n*w n*listLoss f d k X := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
      rw [abs_of_nonneg x0]
      simpa using hX.1 k hk2
    · have := abs_le.mp (not_lt.mp (Set.notMem_ofPred_iff.mp hX))
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · obtain ⟨m1, m2⟩ := center_mean h.h1 (n := n) (by omega)
    have iG := iG k
    have eG : ∫ X, cgap f d k X ∂sampleLaw f n = n*w n*meanGap f d k := by
      simp only [cgap]
      rw [integral_const_mul, integral_sub iG (m1.const_mul 2), integral_const_mul, m2]
      simp [meanGap, gapOf]
    have main := mean_near (Y := cgap f d k) (E := E) (B := err f (w n) k) (A := 2*A) (b := ε/4)
      (V := V) (v := vD - vS) (ε := ε/4) (s := s) (η := e) (U := {X | e < |cgap f d k X - (D z - S z)|}) hs
      ((iG.sub (m1.const_mul 2)).const_mul _) i2 j1 ?_ vE j2
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (mG.sub_const _)))
      (small _ _ fun X hX => .inr hX) (fun X hX => ?_) (by positivity)
    · rw [eG] at main
      have := fin (vD - vS) (2*A) (by linarith [abs_nonneg vD]) le_rfl (by positivity)
      linarith
    · filter_upwards [hb] with X hX
      obtain ⟨x1, x2⟩ := hX.2 k k hk2
      have x3 := hX.1 k hk2
      have x4 := mul_pos hA (zero_lt_one.trans_le (E1 X))
      rw [abs_le]; constructor <;> linarith
    · have := abs_le.mp (not_lt.mp (Set.notMem_ofPred_iff.mp hX))
      rw [abs_le]; constructor <;> linarith [this.1, this.2]

end OracleCount.CountCurve
