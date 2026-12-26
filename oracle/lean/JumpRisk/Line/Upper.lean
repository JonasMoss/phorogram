module

public import JumpRisk.Line.Tail

/-! # The upper bound on the line and on the half-line

A large window is treated as in [0,1]. Outside the window the blocks have a cost linear in mass and
variation, and little of both is left there. On the half-line the window starts at 0, and there is
only one tail. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open LineRisk SharpRisk

variable {f v : ℝ → ℝ} {M V o W α β t K ε : ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ}

/-- One very wide bin shows that the oracle loss is at most ∫ f². -/
theorem knotLoss_le_sq (h : LineV f M v V) (hS : Ici t ⊆ S) (hX : ∀ i, t ≤ X i) :
    lineKnotLoss f X S ≤ ∫ x, f x ^ 2 := by
  let A := ∑ k, |X k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hb (L : ℝ) (hL : A + |t| < L) : lineKnotLoss f X S ≤ (∫ x, f x ^ 2) + 1/L := by
    have hL0 : 0 < L := (by positivity : 0 ≤ A + |t|).trans_lt hL
    have h0 := neg_abs_le t
    have hfit : LineFit X {(t, t+L)} := by
      refine ⟨fun e he => ?_, fun e he g hg => Or.inl ?_, fun k =>
        ⟨_, Finset.mem_singleton_self _, hX k, ?_⟩⟩
      · rw [Finset.mem_singleton.mp he]; simp only; linarith
      · rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hg]
      · have h1 := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ k)
        change |X k| ≤ A at h1
        change X k < t+L
        linarith [le_abs_self (X k)]
    have hk : KnotsIn S {(t, t+L)} := fun e he => by
      rw [Finset.mem_singleton.mp he]
      exact ⟨hS (mem_Ici.mpr le_rfl), hS (mem_Ici.mpr (by linarith))⟩
    refine (lineKnotLoss_le f hfit hk).trans ?_
    rw [hfit.loss_eq h.int h.sq, Finset.sum_singleton]
    have h1 := sampleMass_nonneg X t (t+L)
    have h2 := sampleMass_le_one X t (t+L)
    have h3 : 0 ≤ ∫ x in Ico t (t+L), f x := integral_nonneg h.nonneg
    unfold binValue
    simp only [add_sub_cancel_left]
    gcongr
    nlinarith [mul_nonneg h1 h3]
  have hlim : Tendsto (fun L : ℝ => (∫ x, f x ^ 2) + 1/L) atTop (𝓝 (∫ x, f x ^ 2)) := by
    have : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using this.const_add (∫ x, f x ^ 2)
  exact ge_of_tendsto hlim ((eventually_gt_atTop _).mono hb)

theorem chain_end (b : ℝ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => b+m*((n:ℝ)^(1/3:ℝ))⁻¹) atTop atTop := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

namespace LineV
variable (h : LineV f M v V)
include h

/-- Little mass and little variation are left far out. -/
theorem small_tails (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    (∀ x y, K ≤ x → x ≤ y → (below f y - below f x) + (1+2*M)*(v y - v x) ≤ ε) ∧
    ∀ x y, x ≤ y → y ≤ -K → (below f y - below f x) + (1+2*M)*(v y - v x) ≤ ε := by
  have hM := h.M_nonneg
  let G (x : ℝ) : ℝ := below f x + (1+2*M)*v x
  have hG : Monotone G := h.below_mono.add (h.mono.const_mul (by positivity))
  have hb (x : ℝ) : |G x| ≤ 1 + (1+2*M)*V := by
    have h1 := h.below_mem x
    have h2 := abs_le.mp (h.bdd x)
    have h3 := mul_le_mul_of_nonneg_left h2.1 (by positivity : 0 ≤ 1+2*M)
    have h4 := mul_le_mul_of_nonneg_left h2.2 (by positivity : 0 ≤ 1+2*M)
    rw [abs_le]
    constructor <;> simp only [G] <;> linarith [h1.1, h1.2]
  have ha : BddAbove (range G) := ⟨_, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hb x)).2⟩
  have hc : BddBelow (range G) := ⟨_, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hb x)).1⟩
  obtain ⟨K, ⟨h1, h2⟩, hK⟩ := ((((tendsto_atTop_ciSup hG ha).eventually_const_lt
    (sub_lt_self _ hε)).and (((tendsto_atBot_ciInf hG hc).comp
      tendsto_neg_atTop_atBot).eventually_lt_const (lt_add_of_pos_right _ hε))).and
        (eventually_gt_atTop 0)).exists
  refine ⟨K, hK, fun x y hx hxy => ?_, fun x y hxy hy => ?_⟩
  · have h3 := hG hx
    have h4 := le_ciSup ha y
    simp only [G] at h1 h3 h4 ⊢
    linarith
  · have h3 := hG hy
    have h4 := ciInf_le hc x
    simp only [G, Function.comp] at h2 h3 h4 ⊢
    linarith

/-- The window and the right tail. The tail may be arbitrarily long. -/
theorem window_right (w : Win f o W α β) (hε : 0 < ε)
    (hK : ∀ x y, K ≤ x → x ≤ y → (below f y - below f x) + (1+2*M)*(v y - v x) ≤ ε)
    (hKβ : K ≤ o+W*(β-1/8)) : ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, (α = 0 → a = o) ∧
      a ≤ o+W*(α+1/8) ∧ a ≤ b ∧ ∀ m : ℕ, Fits (sampleLaw n (tailLaw f)) f a
        (b+m*((n:ℝ)^(1/3:ℝ))⁻¹) ((n:ℝ)^(1/3:ℝ)*(sharpC * (∫ x, rate f x) + 2*ε)) := by
  have hW := w.hW
  obtain ⟨q, hq, hF⟩ := (w.emb_vdens h).mid_upper w.hα w.hαβ w.hβ.le (mul_pos hW hε)
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hq)
  filter_upwards [hF, eventually_gt_atTop 0, hNt.eventually_ge_atTop 8,
    (hNt.atTop_mul_const (sub_pos.mpr w.hαβ)).eventually_ge_atTop 1] with n h1 hn h2 h3
  simp only [Function.comp] at h2 h3
  have hN' : (0:ℝ) < blocks q n := by linarith
  set N := blocks q n
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have hα0 : 0 ≤ α*N := mul_nonneg w.hα hN'.le
  have hβ0 : 0 ≤ β*N := mul_nonneg (w.hα.trans w.hαβ.le) hN'.le
  have hN8 : 1/(N:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) h2
  have a1 : α ≤ (⌈α*N⌉₊:ℝ)/N := (le_div_iff₀ hN').mpr (Nat.le_ceil _)
  have a2 : (⌈α*N⌉₊:ℝ)/N ≤ α+1/8 := by
    have : (⌈α*N⌉₊:ℝ)/N ≤ (α*N+1)/N := by
      gcongr; exact (Nat.ceil_lt_add_one hα0).le
    rw [add_div, mul_div_cancel_right₀ _ hN'.ne'] at this
    linarith
  have b1 : (⌊β*N⌋₊:ℝ)/N ≤ β := (div_le_iff₀ hN').mpr (Nat.floor_le hβ0)
  have b2 : β-1/8 ≤ (⌊β*N⌋₊:ℝ)/N := by
    have : (β*N-1)/N ≤ (⌊β*N⌋₊:ℝ)/N := by
      gcongr; linarith [Nat.lt_floor_add_one (β*N)]
    rw [sub_div, mul_div_cancel_right₀ _ hN'.ne'] at this
    linarith
  have hab : (⌈α*N⌉₊:ℝ)/N ≤ (⌊β*N⌋₊:ℝ)/N := by
    have : ⌈α*N⌉₊ ≤ ⌊β*N⌋₊ := by
      refine Nat.le_floor ?_
      linarith [Nat.ceil_lt_add_one hα0]
    gcongr
  have h4 := (fits_to_line w h a1 b1 h1).mono
      (d := (n:ℝ)^(1/3:ℝ)*(sharpC * (∫ x, rate f x) + ε)) (by
    rw [rate_emb h hW le_rfl w.hαβ.le le_rfl, div_le_iff₀ hW]
    have h5 := interval_le_integral h.rate_int h.rate_nn
      (by gcongr; exact w.hαβ.le : o+W*α ≤ o+W*β)
    have h6 := mul_le_mul_of_nonneg_left h5 sharpC_nonneg
    calc _ = (n:ℝ)^(1/3:ℝ)*(sharpC * (∫ x in o+W*α..o+W*β, rate f x) + ε)*W := by ring
      _ ≤ _ := by gcongr)
  refine ⟨o+W*((⌈α*N⌉₊:ℝ)/N), o+W*((⌊β*N⌋₊:ℝ)/N), fun h0 => ?_, by gcongr, by gcongr,
    fun m => ?_⟩
  · rw [h0]; simp
  · refine (h4.join (h.chain_fits hn _ m) (by gcongr)
      (le_add_of_nonneg_right (by positivity))).mono ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have h7 : K ≤ o+W*((⌊β*N⌋₊:ℝ)/N) := hKβ.trans (by gcongr)
    linarith [hK _ (o+W*((⌊β*N⌋₊:ℝ)/N)+m*((n:ℝ)^(1/3:ℝ))⁻¹) h7
      (le_add_of_nonneg_right (by positivity))]

/-- **The upper bound on the line.** -/
theorem line_upper (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    n * ∫ X, lineKnotLoss f X univ ∂sampleLaw n (tailLaw f) ≤
      (n:ℝ)^(1/3:ℝ)*(sharpC * (∫ x, rate f x) + 3*ε) := by
  obtain ⟨K, hK, h1, h2⟩ := h.small_tails hε
  have w : Win f (-(4*K)) (8*K) (1/8) (7/8) :=
    ⟨by positivity, by norm_num, by norm_num, by norm_num, fun h0 => by norm_num at h0⟩
  filter_upwards [h.window_right w hε h1 (by linarith), eventually_gt_atTop 0] with n h3 hn
  obtain ⟨a, b, -, ha, hab, hF⟩ := h3
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have hr := chain_end b hn
  have hl : Tendsto (fun m : ℕ => a-m*((n:ℝ)^(1/3:ℝ))⁻¹) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp (chain_end (-a) hn)).congr fun m => ?_
    simp only [Function.comp]; ring
  have hm (m : ℕ) : 0 ≤ (m:ℝ)*((n:ℝ)^(1/3:ℝ))⁻¹ := by positivity
  refine oracle_le_of_fits h (fun m => ?_) (fun m => subset_univ _) (fun m => ?_)
    (ae_of_all _ fun X => ?_) (intervalIntegral_tendsto_integral h.sq hl hr)
    (ae_of_all _ fun X => ?_)
  · linarith [hm m]
  · have h4 := h.chain_fits hn (a-m*((n:ℝ)^(1/3:ℝ))⁻¹) m
    rw [sub_add_cancel] at h4
    refine (h4.join (hF m) (by linarith [hm m]) (by linarith [hm m])).mono ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    linarith [h2 (a-m*((n:ℝ)^(1/3:ℝ))⁻¹) a (by linarith [hm m]) (by linarith)]
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [hl.eventually_le_atBot (X i), hr.eventually_gt_atTop (X i)] with m h5 h6
    exact ⟨h5, h6⟩
  · exact knotLoss_le_sq (t := -∑ k, |X k|) h (subset_univ _) fun i => by
      have h1 := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [neg_abs_le (X i)]

/-- **The upper bound on the half-line**, for a density that is zero on the negative side. -/
theorem half_upper (h0 : below f 0 = 0) (hX : ∀ n, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ i, 0 ≤ X i)
    (hf : ∀ x < 0, f x = 0) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    n * ∫ X, lineKnotLoss f X (Ici 0) ∂sampleLaw n (tailLaw f) ≤
      (n:ℝ)^(1/3:ℝ)*(sharpC * (∫ x, rate f x) + 2*ε) := by
  obtain ⟨K, hK, h1, -⟩ := h.small_tails hε
  have w : Win f 0 (2*K) 0 (7/8) :=
    ⟨by positivity, le_rfl, by norm_num, by norm_num, fun _ => by simpa using h0⟩
  filter_upwards [h.window_right w hε h1 (by linarith), eventually_gt_atTop 0] with n h3 hn
  obtain ⟨a, b, ha, -, hab, hF⟩ := h3
  rw [ha rfl] at hab hF
  have hr := chain_end b hn
  have hm (m : ℕ) : 0 ≤ (m:ℝ)*((n:ℝ)^(1/3:ℝ))⁻¹ := by positivity
  have h4 : ∫ x, f x ^ 2 = ∫ x in Ioi 0, f x ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    rcases lt_or_ge 0 x with h5 | h5
    · rw [indicator_of_mem (mem_Ioi.mpr h5)]
    · rw [indicator_of_notMem (notMem_Ioi.mpr h5), hf x (h5.lt_of_ne hx)]; norm_num
  refine oracle_le_of_fits h (t := fun _ => 0) (fun m => ?_) (fun m x hx => hx.1) hF ?_ ?_ ?_
  · linarith [hm m]
  · filter_upwards [hX n] with X hX
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hr.eventually_gt_atTop (X i)] with m h6 using ⟨hX i, h6⟩
  · rw [h4]; exact intervalIntegral_tendsto_integral_Ioi 0 h.sq.integrableOn hr
  · filter_upwards [hX n] with X hX using knotLoss_le_sq h subset_rfl hX

end LineV
end OracleCount.JumpRisk.OnLine
