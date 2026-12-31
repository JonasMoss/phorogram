import ShortBins.Steps
import ShortBins.Mesh
import Mathlib.Tactic

/-! # Partitions that spend some bins on noise

Take a mesh with j cells. After each of the first a interior points put a narrow bin of width w
within distance v, and drop the point. This gives j + a bins. If v is a small part of a cell, the
squared bias hardly grows (`trial`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot

variable {f g : ℝ → ℝ} {w v h : ℝ} {p u : ℕ → ℝ} {j n : ℕ}

theorem exists_avg (hf : Continuous f) {a b : ℝ} (h : a < b) :
    ∃ y ∈ Icc a b, f y = (prim f b - prim f a)/(b-a) := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope (prim f) f h (prim_cont hf).continuousOn
    fun x _ => prim_deriv hf x
  exact ⟨y, Ioo_subset_Icc_self hy, e⟩

/-- The average on one cell is close to f just after it. -/
theorem after_cell (hD : Dens f g) {a b c v : ℝ} (hab : a < b) (hv : 0 ≤ v) (hc : b + v ≤ c) :
    ∫ x in b..b+v, ((prim f b - prim f a)/(b-a) - f x)^2 ≤
      v*((c-a)*∫ x in a..c, g x^2) := by
  obtain ⟨y, hy, e⟩ := exists_avg hD.cont hab
  rw [← e]
  have hf := hD.cont
  have := intervalIntegral.integral_mono_on (μ := volume) (a := b) (b := b+v) (by linarith)
    (Continuous.intervalIntegrable (u := fun x => (f y - f x)^2) (by fun_prop) _ _)
    (intervalIntegrable_const (c := (c-a)*∫ x in a..c, g x^2)) fun x hx =>
      incr_sq hD ⟨hy.1, by linarith [hy.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem three (hf : Continuous f) (c : ℝ) {a s t b : ℝ} (h1 : a ≤ s) (h2 : t ≤ b)
    (hst : s ≤ t) : ∫ x in s..t, (c - f x)^2 ≤ ∫ x in a..b, (c - f x)^2 :=
  intervalIntegral.integral_mono_interval h1 hst h2 (ae_of_all _ fun _ => sq_nonneg _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The bins to the right of p i, from a start point s near p i. -/
theorem tail (hD : Dens f g) (X : Fin n → ℝ) (hw : 0 < w) (hv : 0 ≤ v)
    (hlow : ∀ i < j, v + w ≤ p (i+1) - p i)
    (hhigh : ∀ i < j, p (i+1) - p i ≤ h) (hu : ∀ i, p i ≤ u i ∧ u i + w ≤ p i + v) :
    ∀ (m i a : ℕ) (s : ℝ), i+m+1 = j → a ≤ m → p i ≤ s → s ≤ p i + v →
    ∃ l, Chain w s (p j) l ∧ l.length = m+1+a ∧
      total (bias f) l ≤ ∑ q ∈ Finset.range (m+1), bias f (p (i+q), p (i+q+1)) +
        v*(2*h)*((∫ x in p i..p j, g x^2) + ∫ x in p (i+1)..p j, g x^2) ∧
      ∑ q ∈ Finset.range a, noise f X (u (i+1+q), u (i+1+q)+w) ≤ total (noise f X) l := by
  have hf := hD.cont
  have hint (c a b : ℝ) : IntervalIntegrable (fun x => (c - f x)^2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  intro m
  induction m with
  | zero =>
    intro i a s hj ha h1 h2
    obtain rfl : a = 0 := by omega
    obtain rfl : j = i+1 := by omega
    have h3 := hlow i (by omega)
    have h4 := hhigh i (by omega)
    refine ⟨[(s, p (i+1))], .cons (by linarith) (.nil _), rfl, ?_, ?_⟩
    · have a1 := bias_le hf (show s ≤ p (i+1) by linarith) ((prim f (p (i+1)) - prim f (p i))/(p (i+1)-p i))
      have a2 := a1.trans (three hf _ h1 le_rfl (by linarith))
      rw [← bias_avg] at a2
      have a3 := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := fun x => g x^2)
        (show p i ≤ p (i+1) by linarith) fun _ => sq_nonneg _
      have a4 : 0 ≤ v*(2*h)*((∫ x in p i..p (i+1), g x^2) + ∫ x in p (i+1)..p (i+1), g x^2) := by
        rw [intervalIntegral.integral_same, add_zero]
        have : 0 ≤ h := by linarith
        positivity
      have a5 : bias f (s, p (i+1)) ≤ bias f (p i, p (i+1)) := a2
      simp only [total_cons, total_nil, add_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      linarith
    · have := noise_nonneg (f := f) (X := X) (e := (s, p (i+1))) (by simp only; linarith)
      simpa using this
  | succ m ih =>
    intro i a s hj ha h1 h2
    have h3 := hlow i (by omega)
    have h4 := hhigh i (by omega)
    have h3' := hlow (i+1) (by omega)
    have h4' := hhigh (i+1) (by omega)
    set c := (prim f (p (i+1)) - prim f (p i))/(p (i+1)-p i) with hc
    have b1 := after_cell hD (a := p i) (b := p (i+1)) (c := p (i+1+1)) (v := v) (by linarith) hv
      (by linarith)
    rw [← hc] at b1
    have b2 : (∫ x in p i..p (i+1), (c - f x)^2) + ∫ x in p (i+1)..p (i+1)+v, (c - f x)^2 =
        ∫ x in p i..p (i+1)+v, (c - f x)^2 :=
      intervalIntegral.integral_add_adjacent_intervals (hint _ _ _) (hint _ _ _)
    have b3 : bias f (p i, p (i+1)) = ∫ x in p i..p (i+1), (c - f x)^2 := bias_avg
    have g1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hD.sq (p i) (p (i+1+1)))
      (hD.sq (p (i+1+1)) (p j))
    have g2 : 0 ≤ ∫ x in p i..p (i+1+1), g x^2 :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
    have b4 : v*((p (i+1+1)-p i)*∫ x in p i..p (i+1+1), g x^2) ≤
        v*(2*h)*∫ x in p i..p (i+1+1), g x^2 := by
      rw [mul_assoc]; gcongr; linarith
    -- the squared bias of the first bins
    have key (t : ℝ) (ht : s ≤ t) (ht' : t ≤ p (i+1)+v) : ∫ x in s..t, (c - f x)^2 ≤
        bias f (p i, p (i+1)) + v*(2*h)*((∫ x in p i..p j, g x^2) - ∫ x in p (i+1+1)..p j, g x^2) := by
      have := three hf c h1 ht' ht
      rw [show (∫ x in p i..p j, g x^2) - ∫ x in p (i+1+1)..p j, g x^2 =
        ∫ x in p i..p (i+1+1), g x^2 by linarith]
      linarith
    have hs : ∑ q ∈ Finset.range (m+1+1), bias f (p (i+q), p (i+q+1)) =
        bias f (p i, p (i+1)) + ∑ q ∈ Finset.range (m+1), bias f (p (i+1+q), p (i+1+q+1)) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun q _ => ?_)
      rw [show i+(q+1) = i+1+q by omega]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · obtain ⟨l, c1, c2, c3, -⟩ := ih (i+1) 0 (p (i+1)) (by omega) (by omega) le_rfl (by linarith)
      have k := key (p (i+1)) (by linarith) (by linarith)
      have k1 : bias f (s, p (i+1)) ≤ ∫ x in s..p (i+1), (c - f x)^2 := bias_le hf (by linarith) c
      refine ⟨(s, p (i+1))::l, .cons (by linarith) c1, by simp [c2], ?_, ?_⟩
      · rw [total_cons, hs]; linarith
      · have := noise_nonneg (f := f) (X := X) (e := (s, p (i+1))) (by simp only; linarith)
        have := c1.total_nonneg hw.le fun e he => noise_nonneg (f := f) (X := X) he
        simp only [Finset.range_zero, Finset.sum_empty, total_cons]; positivity
    · obtain ⟨u1, u2⟩ := hu (i+1)
      obtain ⟨l, c1, c2, c3, c4⟩ := ih (i+1) (a-1) (u (i+1)+w) (by omega) (by omega) (by linarith) u2
      have k := key (u (i+1)+w) (by linarith) (by linarith)
      have k0 : (∫ x in s..u (i+1), (c - f x)^2) + ∫ x in u (i+1)..u (i+1)+w, (c - f x)^2 =
        ∫ x in s..u (i+1)+w, (c - f x)^2 :=
        intervalIntegral.integral_add_adjacent_intervals (hint _ _ _) (hint _ _ _)
      have k1 : bias f (s, u (i+1)) ≤ ∫ x in s..u (i+1), (c - f x)^2 := bias_le hf (by linarith) c
      have k2 : bias f (u (i+1), u (i+1)+w) ≤ ∫ x in u (i+1)..u (i+1)+w, (c - f x)^2 :=
        bias_le hf (by linarith) c
      refine ⟨(s, u (i+1))::(u (i+1), u (i+1)+w)::l, .cons (by linarith) (.cons (by linarith) c1),
        by simp only [List.length_cons, c2]; omega, ?_, ?_⟩
      · rw [total_cons, total_cons, hs]; linarith
      · have := noise_nonneg (f := f) (X := X) (e := (s, u (i+1))) (by simp only; linarith)
        rw [show a = a-1+1 by omega, Finset.sum_range_succ', total_cons, total_cons]
        have e : ∑ q ∈ Finset.range (a-1), noise f X (u (i+1+(q+1)), u (i+1+(q+1))+w) =
            ∑ q ∈ Finset.range (a-1), noise f X (u (i+1+1+q), u (i+1+1+q)+w) :=
          Finset.sum_congr rfl fun q _ => by rw [show i+1+(q+1) = i+1+1+q by omega]
        rw [e, add_zero]; linarith

/-- **j + a bins, of which a are narrow bins at chosen places.** -/
theorem trial (hD : Dens f g) (X : Fin n → ℝ) (hw : 0 < w) (hv : 0 ≤ v)
    (hlow : ∀ i < j, v + w ≤ p (i+1) - p i) (hhigh : ∀ i < j, p (i+1) - p i ≤ h)
    (hu : ∀ i, p i ≤ u i ∧ u i + w ≤ p i + v) (h0 : p 0 = 0) (h1 : p j = 1) {a : ℕ} (ha : a < j) :
    ∃ l, Chain w 0 1 l ∧ l.length = j+a ∧
      total (bias f) l ≤ FewKnots.cellBias f p j + 4*v*h*∫ x in (0:ℝ)..1, g x^2 ∧
      ∑ q ∈ Finset.range a, noise f X (u (q+1), u (q+1)+w) ≤ total (noise f X) l := by
  obtain ⟨l, c1, c2, c3, c4⟩ := tail hD X hw hv hlow hhigh hu (j-1) 0 a 0 (by omega) (by omega)
    h0.le (by linarith)
  rw [h1] at c1 c3
  rw [show j-1+1 = j by omega] at c2 c3
  have hmono (i : ℕ) (hi : i ≤ j) : 0 ≤ p i := by
    induction i with
    | zero => exact h0.ge
    | succ i ih => have := ih (by omega); have := hlow i (by omega); linarith
  have h3 : ∫ x in p (0+1)..1, g x^2 ≤ ∫ x in (0:ℝ)..1, g x^2 := by
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hD.sq 0 (p (0+1)))
      (hD.sq (p (0+1)) 1)
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := fun x => g x^2)
      (hmono (0+1) (by omega)) fun _ => sq_nonneg _
    linarith
  have h4 : 0 ≤ h := by have := hlow 0 (by omega); have := hhigh 0 (by omega); linarith
  refine ⟨l, c1, c2, c3.trans ?_, le_of_eq_of_le (Finset.sum_congr rfl fun q _ => ?_) c4⟩
  · rw [h0]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ v*(2*h) by positivity)
    simp only [zero_add] at this ⊢
    unfold FewKnots.cellBias bias
    linarith
  · rw [show 0+1+q = q+1 by omega]

end OracleCount.ShortBins
