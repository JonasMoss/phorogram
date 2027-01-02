module

public import MenuSharp.Places
import Mathlib.Tactic

/-! # The loss at a peak for a periodic pattern

`start_loss`: the loss of a long walk from one start is at most the mean of `peakMean` over the coarse
cells of a period, up to small terms. The mean over all starts is in `Reference`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {k P G N : ℕ} {B : ℤ → Prop}

/-- `peakMean` as a real number. -/
def pm (k J K : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) : ℝ := (peakMean k J K T B t).toReal

theorem pm_of (k J K : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) :
    ENNReal.ofReal (pm k J K T B t) = peakMean k J K T B t :=
  ENNReal.ofReal_toReal ((peakMean_le K t).trans_lt ENNReal.ofReal_lt_top).ne

theorem pm_nonneg (k J K : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) : 0 ≤ pm k J K T B t :=
  ENNReal.toReal_nonneg

theorem pm_le {T : ℝ} (hT : 0 ≤ T) (k J K : ℕ) (B : ℤ → Prop) (t : ℤ) : pm k J K T B t ≤ T :=
  ENNReal.toReal_le_of_le_ofReal hT (peakMean_le K t)

theorem Pattern.pm_per (h : Pattern k P G N B) (J K : ℕ) (T : ℝ) (t : ℤ) :
    pm k J K T B (t + (k*P : ℕ)) = pm k J K T B t := by
  unfold pm
  rw [peakMean_shift (B' := B) (t' := t) fun y => ?_]
  rw [add_right_comm]; exact h.per _

/-- The chance that the highest point is near an end. -/
theorem ends_small {n h K : ℕ} (hn : h + K ≤ n) :
    ∑ j ∈ Finset.range (n+1), upR j * upR (n-j) * (if K ≤ j ∧ K ≤ n-j then 0 else 1) ≤
      2*K*upR h := by
  have h1 (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      upR j * upR (n-j) * (if K ≤ j ∧ K ≤ n-j then (0:ℝ) else 1) ≤
        (if j < K then upR h else 0) + (if n-j < K then upR h else 0) := by
    have hj' := Finset.mem_range.1 hj
    have p1 := upR_pos j; have p2 := upR_pos (n-j); have p3 := upR_pos h
    have q1 := upR_le_one j; have q2 := upR_le_one (n-j)
    split_ifs with a b c c b c c
    · omega
    · omega
    · omega
    · simp
    · have : upR (n-j) ≤ upR h := upR_anti (by omega)
      nlinarith
    · have : upR (n-j) ≤ upR h := upR_anti (by omega)
      nlinarith
    · have : upR j ≤ upR h := upR_anti (by omega)
      nlinarith
    · omega
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ j ∈ Finset.range (n+1), (if j < K then upR h else 0) = K*upR h := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Finset.range (n+1)).filter (fun j => j < K) = Finset.range K := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  have h3 := Finset.sum_range_reflect (fun j => if j < K then upR h else 0) (n+1)
  simp only [Nat.add_sub_cancel] at h3
  rw [h3, h2]; linarith

/-- One start, in real numbers. -/
theorem start_loss (hB : Pattern k P G N B) {J K i m z r n h : ℕ} {T C ε : ℝ} (hT : 0 < T)
    (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hC : ∀ (k y x a : ℕ), 0 < k → y ≤ k*G → G+1 ≤ a →
      ∫⁻ f, cmean a (fun p => ENNReal.ofReal (lin k p y - noise k f x)^2) ∂gaussLaw ≤
        ENNReal.ofReal C)
    (hK : J + 1 ≤ K) (H : ∀ a b, K ≤ a → K ≤ b → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
      Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' (J+1) (Φ p)) →
      (∀ q, Upto' (J+1) fun p => Φ p q) → (∀ p q, Φ p q ≤ ENNReal.ofReal T) →
        cmean2 a b Φ ≤ cmean2 K K Φ + 2 * ENNReal.ofReal ε)
    (h1 : plc B i ≤ z) (h2 : z + r = plc B (i+m)) (hr : k*n ≤ r) (hG : 2*(G+1) ≤ n)
    (hn : 2*h ≤ n) (hn' : h + K ≤ n) :
    meanTop n - (√(k:ℝ))⁻¹ * fromAt B i m ≤
      (∑ c ∈ Finset.range P, pm k J K T B ((z:ℤ) + (k*c : ℕ)))/P +
        (2*ε + C/T + (5*T*P + 2*K*T)*upR h) := by
  have hk := hB.k_pos
  have hX : (seg B z r).Nonempty := ⟨r, mem_seg.2 ⟨le_rfl, by
    rw [← Nat.cast_add, h2]; exact hB.mem _⟩⟩
  have h3 := row (hX := hX) hk hT hC hK H hG (z := z)
    (fun x hx hBx => mem_seg.2 ⟨hx.trans hr, hBx⟩) hB.gap
  let F : ℕ → ℝ := fun j => pm k J K T B ((z:ℤ) + (k*j : ℕ))
  have hF0 (j : ℕ) : 0 ≤ F j := pm_nonneg _ _ _ _ _ _
  have hFT (j : ℕ) : F j ≤ T := pm_le hT.le _ _ _ _ _
  have hFp (j : ℕ) : F (j+P) = F j := by
    have := hB.pm_per J K T ((z:ℤ) + (k*j : ℕ))
    refine Eq.trans ?_ this
    simp only [F]; congr 1; push_cast; ring
  -- the right side in real numbers
  have h4 : ∫⁻ f, ENNReal.ofReal (rowLoss k n (seg B z r) hX f) ∂gaussLaw ≤
      ENNReal.ofReal (∑ j ∈ Finset.range (n+1), upR j * upR (n-j) *
        (if K ≤ j ∧ K ≤ n-j then F j + 2*ε else T) + C/T) := by
    refine h3.trans (le_of_eq ?_)
    have e0 (j : ℕ) : 0 ≤ (if K ≤ j ∧ K ≤ n-j then F j + 2*ε else T) := by
      split_ifs
      · have := hF0 j; positivity
      · exact hT.le
    have e1 (j : ℕ) : 0 ≤ upR j * upR (n-j) := (mul_pos (upR_pos _) (upR_pos _)).le
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => mul_nonneg (e1 j) (e0 j)) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (e1 j) (e0 j), ENNReal.ofReal_div_of_pos hT]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (e1 j), ENNReal.ofReal_mul (upR_pos j).le, upR_of, upR_of]
    congr 1
    split_ifs
    · rw [ENNReal.ofReal_add (hF0 j) (by positivity), ENNReal.ofReal_mul (by norm_num)]
      simp only [F, pm_of, ENNReal.ofReal_ofNat]
    · rfl
  -- the left side
  have iR : Integrable (rowLoss k n (seg B z r) hX) gaussLaw := by
    refine Integrable.sub ?_ (best'_int k _ hX)
    have := top_int n
    rw [← gaussLaw_group hk] at this
    exact this.comp_measurable (groupSum_measurable k)
  have h5 : ∫ f, rowLoss k n (seg B z r) hX f ∂gaussLaw =
      meanTop n - ∫ f, best' k (seg B z r) hX f ∂gaussLaw := by
    have h6 : ∫ f, top 0 (groupSum k f) n ∂gaussLaw = meanTop n := by
      have := integral_map (μ := gaussLaw) (groupSum_measurable k).aemeasurable
        (f := fun g => top 0 g n) (top_measurable 0 n).aestronglyMeasurable
      rw [gaussLaw_group hk, top_mean] at this
      exact this.symm
    have i1 : Integrable (fun f => top 0 (groupSum k f) n) gaussLaw := by
      have := top_int n
      rw [← gaussLaw_group hk] at this
      exact this.comp_measurable (groupSum_measurable k)
    rw [← h6, ← integral_sub i1 (best'_int k _ hX)]; rfl
  have h7 : ∫ f, rowLoss k n (seg B z r) hX f ∂gaussLaw ≤
      (∫⁻ f, ENNReal.ofReal (rowLoss k n (seg B z r) hX f) ∂gaussLaw).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part iR]
    exact sub_le_self _ ENNReal.toReal_nonneg
  have h8 := best_from hB h1 h2 hX
  have h9 : ∑ j ∈ Finset.range (n+1), upR j * upR (n-j) *
      (if K ≤ j ∧ K ≤ n-j then F j + 2*ε else T) ≤
        ∑ j ∈ Finset.range (n+1), upR j * upR (n-j) * F j + 2*ε + T*(2*K*upR h) := by
    have a1 := upR_total n
    have a2 := ends_small hn'
    calc _ ≤ ∑ j ∈ Finset.range (n+1), (upR j * upR (n-j) * F j + 2*ε*(upR j * upR (n-j)) +
          T*(upR j * upR (n-j) * (if K ≤ j ∧ K ≤ n-j then 0 else 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have e1 : 0 ≤ upR j * upR (n-j) := (mul_pos (upR_pos _) (upR_pos _)).le
          have e2 := mul_nonneg e1 (hF0 j)
          have e3 := mul_nonneg hε e1
          split_ifs
          · linarith
          · linarith
      _ = _ + 2*ε*(∑ j ∈ Finset.range (n+1), upR j * upR (n-j)) + T*_ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          rw [a1, mul_one]
          gcongr
  have h10 := equi hn hB.P_pos hFp hF0 hFT
  have h11 : (∫⁻ f, ENNReal.ofReal (rowLoss k n (seg B z r) hX f) ∂gaussLaw).toReal ≤
      (∑ c ∈ Finset.range P, F c)/P + 5*T*P*upR h + 2*ε + T*(2*K*upR h) + C/T := by
    have p1 := Finset.sum_nonneg fun c (_ : c ∈ Finset.range P) => hF0 c
    have p2 := (upR_pos h).le
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (h4.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  change _ ≤ (∑ c ∈ Finset.range P, F c)/P + _
  linarith

end OracleCount.MenuSharp
