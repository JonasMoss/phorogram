module
public import HaarRisk.ShiftScore
public import HaarRisk.ShiftCount
public import HaarRisk.Floor
import Mathlib.Tactic

/-! The floor holds for all origins at once, off one event of small probability. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.HaarRisk
open Information GeneralPilot

variable {f : ℝ → ℝ}

/-- The score of the net point s with the price for observations near the edges. -/
private def netStat (f : ℝ → ℝ) (m b s w D C : ℝ) (j d : ℕ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (netTree s w j d).score f m (1/b) b (b^5) X 0 1 / m - C * (∑ i, crosses s (w/2^d) D (X i)) / m^2

private theorem sum_crosses_change {n : ℕ} {X Y : Fin n → ℝ} (s u D : ℝ) (k : Fin n)
    (h : ∀ j, j ≠ k → X j = Y j) :
    |(∑ i, crosses s u D (X i)) - ∑ i, crosses s u D (Y i)| ≤ 1 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [abs_le]
    constructor <;> linarith [crosses_nonneg s u D (X k), crosses_nonneg s u D (Y k),
      crosses_le s u D (X k), crosses_le s u D (Y k)]
  · intro j _ hj
    rw [h j hj, sub_self]

/-- Off an event of probability at most n·exp(-κn^(1/3)), no origin and no choice of
coefficients does better than the floor. -/
public theorem shift_uniform (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧
      iidLaw (densLaw (ext f)) n A ≤ ENNReal.ofReal (n * Real.exp (-κ * widthScale n)) ∧
      ∀ X ∉ A, ∀ (θ : ℝ) (g : ℝ → ℝ), KeepOrDrop θ X g → IntervalIntegrable g volume 0 1 →
        IntervalIntegrable (fun x => (ext f x - g x)^2) volume 0 1 →
        haarK * J f - ε ≤ widthScale n ^ 2 * ∫ x in (0:ℝ)..1, (ext f x - g x)^2 := by
  have := hf.dens.prob
  obtain ⟨b,hb,hfloor⟩ := haar_floor hf (show (0:ℝ) < 1/5 by norm_num) (ε/4) (by positivity)
  obtain ⟨B,hB⟩ := density_bound hf
  have hB0 : 0 ≤ B := (hf.dens.nonneg 0).trans (hB 0)
  have ha : 0 < 1/b := by positivity
  have hM : 0 ≤ b^5 := by positivity
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (4*b*b) (by norm_num : (1:ℝ)<2)
  let C := netPrice (b^5) (1/b) d
  let C2 := netConst B (b^5) (1/b) (2*b) d
  have hC : 0 ≤ C := by unfold C netPrice; positivity
  let c := bandConst (1/5) (1/b) b (b^5) + C
  have hc : 0 < c := by unfold c bandConst; positivity
  refine ⟨2*(ε/4)^2/c^2, by positivity, ?_⟩
  have l1 : ∀ᶠ n : ℕ in atTop, C*(B*(2^d+2))/widthScale n ^ 2 ≤ ε/4 := by
    have := (tendsto_const_nhds (x := C*(B*(2^d+2)))).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp scale_top)
    exact (this.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).mono fun _ h => h.le
  have l2 : ∀ᶠ n : ℕ in atTop, C2/widthScale n ≤ ε/4 := by
    have := (tendsto_const_nhds (x := C2)).div_atTop scale_top
    exact (this.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).mono fun _ h => h.le
  filter_upwards [hfloor, l1, l2, scale_top.eventually (eventually_ge_atTop (4*b)),
    scale_top.eventually (eventually_ge_atTop 1)] with n hfl h1 h2 h4b hm1
  set m := widthScale n
  have hm : 0 < m := by linarith
  have hmn : m^3 = n := scale_cube n
  have hn : (0:ℝ) < n := hmn ▸ pow_pos hm 3
  obtain ⟨j,hj1,hj2⟩ := exists_nat_pow_near (x := m/b) (y := 2)
    (by rw [le_div_iff₀ hb]; linarith) (by norm_num)
  have hj : 2 ≤ j := by
    by_contra! hj
    have h3 : (2:ℝ)^(j+1) ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : 4 ≤ m/b := by rw [le_div_iff₀ hb]; linarith
    norm_num at h3
    linarith
  let w : ℝ := 1/2^j
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1 := by
    unfold w; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hbw : b ≤ m*w := by
    rw [le_div_iff₀ hb] at hj1
    unfold w; rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hwb : m*w ≤ 2*b := by
    rw [div_lt_iff₀ hb, pow_succ] at hj2
    unfold w; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  let D := w/n
  have hD : 0 < D := by positivity
  let σ (k : ℕ) := k*D
  have hσ k (hk : k ∈ Finset.range n) : 0 ≤ σ k ∧ σ k < w := by
    have h : (k:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
    refine ⟨by positivity, ?_⟩
    calc (k:ℝ)*D < n*D := by gcongr
      _ = w := by unfold D; field_simp
  let G (k : ℕ) (X : Fin n → ℝ) := netStat (ext f) m b (σ k) w D C j d X
  have hTv k (hk : k ∈ Finset.range n) : (netTree (σ k) w j d).Valid (1/5) 0 1 :=
    netTree_valid hj rfl (hσ k hk).1 (hσ k hk).2 d
  have hTf k (hk : k ∈ Finset.range n) : (netTree (σ k) w j d).Fine m (1/b) 0 1 := by
    refine netTree_fine hj rfl (hσ k hk).1 (hσ k hk).2 hm ?_
    rw [show (2:ℝ)^d*(1/b) = 2^d/b by ring, le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_right hwb (show 0 ≤ 2*b by positivity)
    linarith
  have hms (k : ℕ) : Measurable fun X : Fin n → ℝ => ∑ i, crosses (σ k) (w/2^d) D (X i) :=
    Finset.measurable_sum _ fun i _ => (crosses_measurable _ _ _).comp (measurable_pi_apply i)
  have hS0 (k : ℕ) (X : Fin n → ℝ) : 0 ≤ ∑ i, crosses (σ k) (w/2^d) D (X i) :=
    Finset.sum_nonneg fun i _ => crosses_nonneg _ _ _ _
  have hS1 (k : ℕ) (X : Fin n → ℝ) : ∑ i, crosses (σ k) (w/2^d) D (X i) ≤ n := by
    refine (Finset.sum_le_sum fun i _ => crosses_le _ _ _ _).trans_eq ?_
    simp
  have hT0 k (hk : k ∈ Finset.range n) (X : Fin n → ℝ) :
      0 ≤ (netTree (σ k) w j d).score (ext f) m (1/b) b (b^5) X 0 1 / m ∧
      (netTree (σ k) w j d).score (ext f) m (1/b) b (b^5) X 0 1 / m ≤
        b^5 * (m*(1-0)/(1/5*(1/b))) / m :=
    ⟨div_nonneg (HaarRisk.score_nonneg hf.dens.cont (hTv k hk) hM) hm.le,
      div_le_div_of_nonneg_right (score_upper (hTv k hk) (by norm_num) hm ha hM) hm.le⟩
  have hGm k (_ : k ∈ Finset.range n) : Measurable (G k) := by
    unfold G netStat
    exact ((score_measurable _ _ _ _ _ _ _ _ _).div_const _).sub
      (((hms k).const_mul C).div_const _)
  have hTm (k : ℕ) := (score_measurable (ext f) m (1/b) b (b^5) n 0 1
    (netTree (σ k) w j d)).div_const m
  have hmean k (hk : k ∈ Finset.range n) :
      haarK * J f - ε/2 ≤ ∫ X, G k X ∂iidLaw (densLaw (ext f)) n := by
    have hN : ((2^j*2^d : ℕ):ℝ)*(w/2^d) = 1 := by unfold w; push_cast; field_simp
    obtain ⟨i1,i2⟩ := crosses_mean (f := ext f) (B := B) (D := D) hB hB0 (N := 2^j*2^d)
      (u := w/2^d) (s := (σ k) - (⌊σ k/(w/2^d)⌋:ℤ)*(w/2^d)) (by positivity) hN
      (by have := Int.floor_le (σ k/(w/2^d)); rw [le_div_iff₀ (by positivity)] at this; linarith)
      (by have := Int.lt_floor_add_one (σ k/(w/2^d))
          rw [div_lt_iff₀ (by positivity)] at this; linarith) hD.le n
    have hcr (x : ℝ) : crosses ((σ k) - (⌊σ k/(w/2^d)⌋:ℤ)*(w/2^d)) (w/2^d) D x =
        crosses (σ k) (w/2^d) D x := by
      have hu : w/2^d ≠ 0 := by positivity
      have e (y : ℝ) : (y - ((σ k) - (⌊σ k/(w/2^d)⌋:ℤ)*(w/2^d)))/(w/2^d) =
          (y-σ k)/(w/2^d) + (⌊σ k/(w/2^d)⌋:ℤ) := by
        field_simp; ring
      unfold crosses
      simp only [e, Int.floor_add_intCast, add_left_inj]
    simp only [hcr] at i1 i2
    have i3 : n*(B*(((2^j*2^d : ℕ):ℝ)+2)*D) ≤ B*(2^d+2) := by
      calc _ = B*((2^j*w)*2^d+2*w) := by unfold D; push_cast; field_simp
        _ ≤ B*(1*2^d+2*1) := by
          gcongr
          unfold w; rw [mul_one_div, div_self (by positivity)]
        _ = _ := by ring
    have hi : Integrable (fun X : Fin n → ℝ =>
        (netTree (σ k) w j d).score (ext f) m (1/b) b (b^5) X 0 1 / m)
        (iidLaw (densLaw (ext f)) n) :=
      Integrable.of_bound (hTm k).aestronglyMeasurable _ (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hT0 k hk X).1]; exact (hT0 k hk X).2)
    unfold G netStat
    rw [integral_sub hi ((i1.const_mul C).div_const _), integral_div (m^2), integral_const_mul]
    have h5 := hfl _ (hTv k hk) (hTf k hk)
    have h6 : C*(∫ X : Fin n → ℝ, ∑ i, crosses (σ k) (w/2^d) D (X i)
        ∂iidLaw (densLaw (ext f)) n)/m^2 ≤ ε/4 := by
      refine le_trans ?_ h1
      gcongr
      refine i2.trans (le_trans (le_of_eq ?_) i3)
      ring
    linarith
  refine ⟨⋃ k ∈ Finset.range n, {X | G k X ≤ haarK * J f - ε/2 - ε/4},
    Finset.measurableSet_biUnion _ fun k hk => measurableSet_le (hGm k hk) measurable_const, ?_, ?_⟩
  · have ht := family_tail (P := densLaw (ext f)) (Finset.range n) hc hm hmn hGm ?_ ?_ hmean
      (show 0 ≤ ε/4 by positivity)
    · rwa [Finset.card_range] at ht
    · intro k hk
      refine ⟨b^5 * (m*(1-0)/(1/5*(1/b))) / m + C*n/m^2, fun X => ?_⟩
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (hT0 k hk X).1]; exact (hT0 k hk X).2
      · rw [abs_of_nonneg (div_nonneg (mul_nonneg hC (hS0 k X)) (by positivity))]
        gcongr
        exact hS1 k X
    · intro k hk i X Y hXY
      have e1 := band_change (f := ext f) (X := X) (Y := Y) (hTv k hk) (by norm_num) hm ha hb hM
        hmn i hXY
      have e2 := sum_crosses_change (σ k) (w/2^d) D i hXY
      have e3 : G k X - G k Y = ((netTree (σ k) w j d).score (ext f) m (1/b) b (b^5) X 0 1 / m -
          (netTree (σ k) w j d).score (ext f) m (1/b) b (b^5) Y 0 1 / m) -
          C/m^2*((∑ i, crosses (σ k) (w/2^d) D (X i)) - ∑ i, crosses (σ k) (w/2^d) D (Y i)) := by
        unfold G netStat; ring
      rw [e3]
      have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ C/m^2)
      rw [← abs_of_nonneg (by positivity : 0 ≤ C/m^2), ← abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ C/m^2)] at e4
      refine (abs_sub _ _).trans ((add_le_add e1 e4).trans_eq ?_)
      unfold c; rw [← hmn]; field_simp
  · intro X hX θ g hKD hg hg2
    let z := ⌊θ/w⌋
    let s' := θ - z*w
    have hs0 : 0 ≤ s' := by
      have := Int.floor_le (θ/w); rw [le_div_iff₀ hw] at this; unfold s' z; linarith
    have hs1 : s' < w := by
      have := Int.lt_floor_add_one (θ/w); rw [div_lt_iff₀ hw] at this; unfold s' z; linarith
    let k := ⌊s'/D⌋₊
    have hk1 : σ k ≤ s' := by
      have := Nat.floor_le (div_nonneg hs0 hD.le); rwa [le_div_iff₀ hD] at this
    have hk2 : s' ≤ σ k + D := by
      have := Nat.lt_floor_add_one (s'/D); rw [div_lt_iff₀ hD] at this; unfold σ k; linarith
    have hk : k ∈ Finset.range n := by
      rw [Finset.mem_range]
      unfold k
      rw [Nat.floor_lt (div_nonneg hs0 hD.le), div_lt_iff₀ hD]
      calc s' < w := hs1
        _ = n*D := by unfold D; field_simp
    have hG : haarK * J f - ε/2 - ε/4 < G k X := by
      by_contra! h
      exact hX (mem_iUnion₂.mpr ⟨k,hk,h⟩)
    have hsc := net_score (X := X) (m := m) (b := b) (c := 2*b) hf.dens.cont hf.dens.nonneg hB hM ha
      hm1 hmn hj (w := w) rfl (by nlinarith) hwb (hσ k hk).1 (hσ k hk).2 (D := D) rfl d
      (θ := θ) (z := z) hk1 hk2 hs1 hKD hg hg2
    change _ ≤ n*(∫ x in (0:ℝ)..1, (ext f x-g x)^2)+C2+C*_/m at hsc
    have h7 := div_le_div_of_nonneg_right hsc hm.le
    have h8 : (n*(∫ x in (0:ℝ)..1, (ext f x-g x)^2)+C2+
        C*(∑ i, crosses (σ k) (w/2^d) D (X i))/m)/m =
        m^2*(∫ x in (0:ℝ)..1, (ext f x-g x)^2)+C2/m+
        C*(∑ i, crosses (σ k) (w/2^d) D (X i))/m^2 := by
      rw [← hmn]; field_simp
    rw [h8] at h7
    unfold G netStat at hG
    linarith

end OracleCount.HaarRisk
