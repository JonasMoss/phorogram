import OneFraction.Gain
import OneFraction.Blocks
import NoFloor.Law
import Mathlib.Tactic

/-! # One cut of a sample from a density

On a calm sample the heights of all bins of width at least a log n / n are close to the mean density.
So a cut of a narrow bin gains the squared standardized count, up to a factor near 1 and a bias. -/
open Real MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised Penalised.Extreme.Fast.Bias

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {η a M K l r m ω θ : ℝ} {t : CutTree}

/-- The score of one bin. The score of a histogram is the sum over the bins, times n. -/
def part : Score → {n : ℕ} → (Fin n → ℝ) → ℝ × ℝ → ℝ
  | .squares, _, X, e => (e.2-e.1)*sampleHeight X e.1 e.2^2
  | .likelihood, _, X, e => 2*(sampleMass X e.1 e.2*log (sampleHeight X e.1 e.2))

theorem value_part (s : Score) {B : Bins} (hB : FreePartition B) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    s.value X B = n*∑ e ∈ B, part s X e := by
  cases s with
  | squares => exact value_squares hB X
  | likelihood => rw [value_likelihood hB hn hX, logScore, Finset.mul_sum]; rfl

theorem mass_num (X : Fin n → ℝ) (l r : ℝ) : sampleMass X l r = num X (Ico l r)/n := by
  rw [sampleMass_card]; unfold num OracleCount.inside
  congr

theorem mass_height (X : Fin n → ℝ) (h : l < r) : sampleMass X l r = (r-l)*sampleHeight X l r := by
  unfold sampleHeight; field_simp [(sub_pos.2 h).ne']

theorem mass_split (X : Fin n → ℝ) {c : ℝ} (h1 : l < c) (h2 : c < r) :
    sampleMass X l r = sampleMass X l c + sampleMass X c r := by
  simp only [sampleMass]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge (X i) c with h | h
  · simp [h, h.trans h2, not_le.2 h]
  · simp [not_lt.2 h, h, h1.le.trans h]

/-- The gain of a cut in the notation of `rise`. -/
theorem change_part (s : Score) (X : Fin n → ℝ) (hF : Away F η) (hlr : l < r) :
    change (part s X) l (cut F l r) r = (r-l)*rise s (F l r) (sampleHeight X l (cut F l r))
      (sampleHeight X (cut F l r) r) ∧
    sampleHeight X l r = F l r*sampleHeight X l (cut F l r) + (1-F l r)*sampleHeight X (cut F l r) r := by
  obtain ⟨h1, h2, -⟩ := hF.halves hlr
  have w := sub_pos.2 hlr
  have e1 : cut F l r - l = F l r*(r-l) := by unfold cut; ring
  have e2 : r - cut F l r = (1-F l r)*(r-l) := by unfold cut; ring
  have a := mass_split X h1 h2
  rw [mass_height X hlr, mass_height X h1, mass_height X h2, e1, e2] at a
  have hz : sampleHeight X l r = F l r*sampleHeight X l (cut F l r) + (1-F l r)*sampleHeight X (cut F l r) r := by
    refine mul_left_cancel₀ w.ne' ?_; rw [a]; ring
  refine ⟨?_, hz⟩
  cases s with
  | squares => simp only [change, part, rise, e1, e2]; rw [hz]; ring
  | likelihood =>
    simp only [change, part, rise]
    rw [mass_height X hlr, mass_height X h1, mass_height X h2, e1, e2, ← hz]
    ring

theorem bias_mean (hf : Continuous f) (h : l < r) :
    bias f l r = (∫ x in l..r, f x^2) - (r-l)*avg f (l,r)^2 := by
  have w := (sub_pos.2 h).ne'
  have h1 : IntervalIntegrable f volume l r := hf.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => f x^2) volume l r := (hf.pow 2).intervalIntegrable _ _
  rw [bias, (int_sub_sq h1 h2 _).2, ← prim_sub hf]
  simp only [avg]; field_simp; ring

/-- The bias removed by a cut. -/
theorem change_bias (hf : Continuous f) (hF : Away F η) (hlr : l < r) :
    -change (fun e => bias f e.1 e.2) l (cut F l r) r = (r-l)*(F l r*(1-F l r)*
      (avg f (l,cut F l r) - avg f (cut F l r,r))^2) ∧
    avg f (l,r) = F l r*avg f (l,cut F l r) + (1-F l r)*avg f (cut F l r,r) := by
  obtain ⟨h1, h2, -⟩ := hF.halves hlr
  have w := sub_pos.2 hlr
  have w1 := sub_pos.2 h1
  have w2 := sub_pos.2 h2
  have e1 : cut F l r - l = F l r*(r-l) := by unfold cut; ring
  have e2 : r - cut F l r = (1-F l r)*(r-l) := by unfold cut; ring
  have k (x y : ℝ) (h : x < y) : prim f y - prim f x = (y-x)*avg f (x,y) := by
    simp only [avg]; field_simp [(sub_pos.2 h).ne']
  have hz : avg f (l,r) = F l r*avg f (l,cut F l r) + (1-F l r)*avg f (cut F l r,r) := by
    refine mul_left_cancel₀ w.ne' ?_
    have a := k l r hlr; have b := k _ _ h1; have c := k _ _ h2
    rw [e1] at b; rw [e2] at c
    linarith
  refine ⟨?_, hz⟩
  have i (x y : ℝ) : IntervalIntegrable (fun x => f x^2) volume x y := (hf.pow 2).intervalIntegrable _ _
  have s := intervalIntegral.integral_add_adjacent_intervals (i l (cut F l r)) (i (cut F l r) r)
  simp only [change]
  rw [bias_mean hf hlr, bias_mean hf h1, bias_mean hf h2, e1, e2, ← s, hz]; ring

/-- The conditional chance of the left part, given that an observation falls in the bin. -/
def share (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (l r : ℝ) : ℝ :=
  if 0 ≤ l ∧ l < r ∧ r ≤ 1 then F l r*avg f (l,cut F l r)/avg f (l,r) else 1/2

theorem avg_range (hf : Continuous f) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) : m ≤ avg f (l,r) ∧ avg f (l,r) ≤ M := by
  obtain ⟨x, hx, e⟩ := avg_attained hf (e := (l,r)) ⟨h0, hlr, h1⟩
  have : x ∈ Icc (0:ℝ) 1 := ⟨h0.trans hx.1.le, hx.2.le.trans h1⟩
  rw [← e]; exact ⟨hm x this, hM x this⟩

/-- The share is away from 0 and 1 in a bin where the density is at least m. -/
theorem share_in (hf : Continuous f) (hm0 : 0 < m) (hm : ∀ x ∈ Icc l r, m ≤ f x) (hM : ∀ x ∈ Icc l r, f x ≤ M)
    (hF : Away F η) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) : η*m/M ≤ share f F l r ∧ share f F l r ≤ 1-η*m/M := by
  have η0 := hF.pos
  obtain ⟨k1, k2, -⟩ := hF.halves hlr
  have avg_in (x y : ℝ) (hx : l ≤ x) (h : x < y) (hy : y ≤ r) : m ≤ avg f (x,y) ∧ avg f (x,y) ≤ M := by
    obtain ⟨z, hz, e⟩ := avg_attained hf (e := (x,y)) ⟨h0.trans hx, h, hy.trans h1⟩
    have : z ∈ Icc l r := ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
    rw [← e]; exact ⟨hm z this, hM z this⟩
  have a := avg_in l r le_rfl hlr le_rfl
  have b := avg_in _ _ le_rfl k1 k2.le
  have c := avg_in _ _ k1.le k2 le_rfl
  have e := (change_bias hf hF hlr).2
  have Z0 := hm0.trans_le a.1
  rw [share, ite_eq_left ⟨h0, hlr, h1⟩]
  have side (p U : ℝ) (hp : η ≤ p) (hU : m ≤ U) : η*m/M ≤ p*U/avg f (l,r) :=
    div_le_div₀ (by nlinarith) (mul_le_mul hp hU hm0.le (η0.le.trans hp)) Z0 a.2
  refine ⟨side _ _ (hF.low l r) b.1, ?_⟩
  have d := side _ _ (show η ≤ 1-F l r by linarith [hF.high l r]) c.1
  have : F l r*avg f (l,cut F l r)/avg f (l,r) + (1-F l r)*avg f (cut F l r,r)/avg f (l,r) = 1 := by
    rw [← add_div, ← e, div_self Z0.ne']
  linarith

theorem share_range (hf : Continuous f) (hm0 : 0 < m) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hF : Away F η) (l r : ℝ) :
    η*m/M ≤ share f F l r ∧ share f F l r ≤ 1-η*m/M := by
  by_cases h : 0 ≤ l ∧ l < r ∧ r ≤ 1
  · obtain ⟨h0, hlr, h1⟩ := h
    have I : ∀ x ∈ Icc l r, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨h0.trans hx.1, hx.2.trans h1⟩
    exact share_in hf hm0 (fun x hx => hm x (I x hx)) (fun x hx => hM x (I x hx)) hF h0 hlr h1
  · have hmM : m ≤ M := (hm 0 (by simp)).trans (hM 0 (by simp))
    have M0 := hm0.trans_le hmM
    have η0 := hF.pos
    have η1 : η ≤ 1/2 := by linarith [hF.low 0 0, hF.high 0 0]
    have : η*m/M ≤ 1/2 := by
      rw [div_le_iff₀ M0]; nlinarith
    rw [share, ite_eq_right h]
    constructor <;> linarith

theorem share_mass (hf : Dens f g) (hF : Away F η) (l r : ℝ) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) :
    (densLaw f).real (Ico l (cut F l r)) = share f F l r*(densLaw f).real (Ico l r) ∧
    (densLaw f).real (Ico (cut F l r) r) = (1-share f F l r)*(densLaw f).real (Ico l r) := by
  obtain ⟨k1, k2, -⟩ := hF.halves hlr
  rw [densLaw_Ico hf h0 k1.le (k2.le.trans h1), densLaw_Ico hf (h0.trans k1.le) k2.le h1, densLaw_Ico hf h0 hlr.le h1]
  have k (x y : ℝ) (h : x < y) : prim f y - prim f x = (y-x)*avg f (x,y) := by
    simp only [avg]; field_simp [(sub_pos.2 h).ne']
  have e1 : cut F l r - l = F l r*(r-l) := by unfold cut; ring
  have e2 : r - cut F l r = (1-F l r)*(r-l) := by unfold cut; ring
  have e := (change_bias hf.cont hF hlr).2
  have nn (x y : ℝ) (h0 : 0 ≤ x) (h : x < y) (h1 : y ≤ 1) : 0 ≤ avg f (x,y) := by
    obtain ⟨z, -, e⟩ := avg_attained hf.cont (e := (x,y)) ⟨h0, h, h1⟩
    rw [← e]; exact hf.nonneg z
  rw [k _ _ k1, k _ _ k2, k _ _ hlr, e1, e2, share, ite_eq_left ⟨h0, hlr, h1⟩]
  rcases (nn l r h0 hlr h1).eq_or_lt with Z0 | Z0
  · have a := mul_nonneg (hF.proper.pos l r).le (nn _ _ h0 k1 (k2.le.trans h1))
    have b := mul_nonneg (sub_pos.2 (hF.proper.lt l r)).le (nn _ _ (h0.trans k1.le) k2 h1)
    rw [← Z0] at e ⊢
    have a' : F l r*avg f (l,cut F l r) = 0 := by linarith
    have b' : (1-F l r)*avg f (cut F l r,r) = 0 := by linarith
    constructor
    · linear_combination (r-l)*a'
    · linear_combination (r-l)*b'
  · constructor
    · field_simp
    · field_simp; linear_combination (-1)*e

/-- The bins of a tree on a calm sample. -/
theorem calm_cell (hη : 0 < η) (hcalm : AllowedBins.Calm f a M K X) (hs : 0 < a*log n/n) (ht : t.Balanced η)
    (hw : ∀ e ∈ t.bins 0 1, a*log n/n ≤ e.2-e.1) {x y : ℝ} (he : Cell t 0 1 (x,y)) :
    0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ a*log n/n ≤ y-x ∧ |massErr f X x y| ≤ heightError a M*(y-x) := by
  obtain ⟨s, h1, h2⟩ := cell_prune he
  have hb := h1.balanced ht
  have hp := bins_free hη hb
  have hw' : ∀ e ∈ s.bins 0 1, a*log n/n ≤ e.2-e.1 := fun e he => by
    obtain ⟨g, hg, k1, k2⟩ := h1.covers hη ht zero_lt_one e he
    linarith [hw g hg]
  obtain ⟨R, r1, r2, -⟩ := hcalm (a*log n/n) _ _ hs ⟨hp, hw', le_rfl, hp, fun c hc => ⟨c, hc, ⟨le_rfl, le_rfl⟩, .inl rfl⟩⟩
  obtain ⟨p1, p2, p3⟩ := hp.proper _ h2
  exact ⟨p1, p2, p3, hw' _ h2, (r1 _ h2 _ (right_mem_Icc.2 p2.le)).trans (r2 _ h2).2⟩
end OracleCount.OneFraction
