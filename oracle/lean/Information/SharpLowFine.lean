module

public import Information.SharpLowCost
import Mathlib.Tactic

@[expose] public section

/-! # Exponential moment of a block, explicit cost

`Loc` collects what a block knows about the density and the bias. `block_fine` is the bound with the
window statistic, `block_crude` the one without it. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

variable {μ : Measure ℝ} {n p : ℕ} {B : Bins} {a b f₀ t₀ σ m : ℝ}
  {β : ℝ → ℝ → ℝ}

/-- The block [a,b) has density f₀ up to a factor 1 ± σ, and a bin of scaled length t₀ x has bias
f₀ x³/2 up to σ f₀ x. The sample is large. -/
structure Loc (μ : Measure ℝ) (β : ℝ → ℝ → ℝ) (n : ℕ) (m f₀ t₀ σ a b : ℝ) : Prop where
  n0 : 0 < n
  m0 : 0 < m
  f0 : 0 < f₀
  t0 : 0 < t₀
  s0 : 0 < σ
  s1 : σ ≤ 1/4
  a0 : 0 ≤ a
  ab : a < b
  b1 : b ≤ 1
  flat : Flat μ a b ((1-σ)*f₀) ((1+σ)*f₀)
  bias : ∀ u v, a ≤ u → u < v → v ≤ b →
    f₀*((m*(v-u)/t₀)^3/2 - σ*(m*(v-u)/t₀)) ≤ n*β u v
  big : 10*m ≤ σ*n*f₀*t₀

/-- Scaled length of the common part of e and the block, relative to t₀. -/
def xl (m t₀ a b : ℝ) (e : ℝ × ℝ) : ℝ := m*ov e (a,b)/t₀

theorem Loc.xl_nonneg (h : Loc μ β n m f₀ t₀ σ a b) (e) : 0 ≤ xl m t₀ a b e :=
  div_nonneg (mul_nonneg h.m0.le (ov_nonneg _ _)) h.t0.le

theorem ov_in {e : ℝ × ℝ} (h : a ≤ e.1 ∧ e.2 ≤ b) (hl : e.1 < e.2) : ov e (a,b) = e.2-e.1 := by
  unfold ov
  simp only [min_eq_left h.2, max_eq_left h.1]
  exact max_eq_right (sub_pos.mpr hl).le

theorem Loc.xl_in (_h : Loc μ β n m f₀ t₀ σ a b) {e : ℝ × ℝ} (he : a ≤ e.1 ∧ e.2 ≤ b) (hl : e.1 < e.2) :
    xl m t₀ a b e = m*(e.2-e.1)/t₀ := by rw [xl, ov_in he hl]

theorem Loc.xl_sum (h : Loc μ β n m f₀ t₀ σ a b) (hb : PartitionOn (fun _ => True) B) :
    ∑ e ∈ B, xl m t₀ a b e = m*(b-a)/t₀ := by
  unfold xl
  rw [← Finset.sum_div, ← Finset.mul_sum, ov_sum_eq hb h.a0 h.ab.le h.b1]

theorem Loc.dn_bd (h : Loc μ β n m f₀ t₀ σ a b) {e : ℝ × ℝ} (he : a ≤ e.1 ∧ e.2 ≤ b)
    (hl : e.1 < e.2) : (1-σ)*f₀ ≤ dn μ e ∧ dn μ e ≤ (1+σ)*f₀ := by
  have hh := sub_pos.mpr hl
  obtain ⟨h1,h2⟩ := h.flat.bd e.1 e.2 he.1 hl.le he.2
  exact ⟨(le_div_iff₀ hh).mpr h1, (div_le_iff₀ hh).mpr h2⟩

theorem Loc.big' (h : Loc μ β n m f₀ t₀ σ a b) : 40*m ≤ n*f₀*t₀ := by
  have h1 := h.big
  have h2 : σ*(n*f₀*t₀) ≤ 1/4*(n*f₀*t₀) := by
    have := h.f0; have := h.t0; have := h.s1
    gcongr
  linarith

/-- A bin of relative length at least 1/5 is regular. -/
theorem Loc.reg [IsProbabilityMeasure μ] (h : Loc μ β n m f₀ t₀ σ a b) {F : ℝ} (hF : (1+σ)*f₀ ≤ F) {e : ℝ × ℝ}
    (he : a ≤ e.1 ∧ e.2 ≤ b) (hl : e.1 < e.2) (hx : 1/5 ≤ m*(e.2-e.1)/t₀) : Reg μ n F e := by
  refine ⟨hl, ?_, (h.dn_bd he hl).2.trans hF⟩
  have hn : (0:ℝ) < n := by exact_mod_cast h.n0
  have hh := sub_pos.mpr hl
  have h1 := (h.flat.bd e.1 e.2 he.1 hl.le he.2).1
  rw [le_div_iff₀ h.t0] at hx
  have h2 := h.big'
  have h3 := h.m0
  have h4 := h.f0
  have h5 := h.s1
  have h6 : n*(3/4*f₀*(e.2-e.1)) ≤ n*μ.real (Ico e.1 e.2) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) hn.le
    gcongr; linarith
  refine le_trans ?_ h6
  have h7 : 1/5*t₀*(n*f₀) ≤ m*(e.2-e.1)*(n*f₀) := by gcongr
  have h8 : m*8 ≤ m*((e.2-e.1)*(n*f₀)) := by nlinarith
  have := le_of_mul_le_mul_left h8 h3
  nlinarith

/-- A shorter bin costs at least 8/5 f₀ x in noise. -/
theorem Loc.short (h : Loc μ β n m f₀ t₀ σ a b) {e : ℝ × ℝ} (he : a ≤ e.1 ∧ e.2 ≤ b)
    (hl : e.1 < e.2) (hx : m*(e.2-e.1)/t₀ ≤ 1/5) {c : ℝ} (hc : c ≤ 8/5) (hc0 : 0 ≤ c) :
    m*(e.2-e.1)/t₀*c*f₀ ≤ dn μ e/2 ∧ m*(e.2-e.1)/t₀*c*f₀ ≤ n*(e.2-e.1)*dn μ e^2 := by
  have hh := sub_pos.mpr hl
  have hn : (0:ℝ) < n := by exact_mod_cast h.n0
  have h1 := (h.dn_bd he hl).1
  have h3 := h.m0
  have h4 := h.f0
  have h5 := h.s1
  have h6 := h.t0
  have h7 : 3/4*f₀ ≤ dn μ e := le_trans (by gcongr; linarith) h1
  constructor
  · have : m*(e.2-e.1)/t₀*c*f₀ ≤ 1/5*(8/5)*f₀ := by gcongr
    linarith
  · have h8 : m/t₀*c*f₀ ≤ n*(3/4*f₀)^2 := by
      have := h.big'
      calc m/t₀*c*f₀ ≤ m/t₀*(8/5)*f₀ := by gcongr
        _ = 8/5*f₀*m/t₀ := by ring
        _ ≤ _ := by rw [div_le_iff₀ h6]; nlinarith
    calc _ = (m/t₀*c*f₀)*(e.2-e.1) := by ring
      _ ≤ (n*(3/4*f₀)^2)*(e.2-e.1) := by gcongr
      _ ≤ (n*dn μ e^2)*(e.2-e.1) := by gcongr
      _ = _ := by ring

/-- Value of the bias of one common part. -/
def pb (β : ℝ → ℝ → ℝ) (n : ℕ) (a b : ℝ) (e : ℝ × ℝ) : ℝ :=
  if max e.1 a < min e.2 b then n*β (max e.1 a) (min e.2 b) else 0

theorem Loc.pb_ge (h : Loc μ β n m f₀ t₀ σ a b) {e : ℝ × ℝ} (he : 0 < ov e (a,b)) :
    f₀*(xl m t₀ a b e^3/2 - σ*xl m t₀ a b e) ≤ pb β n a b e := by
  have h1 : max e.1 a < min e.2 b := by
    by_contra! hh
    have : ov e (a,b) = 0 := max_eq_left (sub_nonpos.mpr hh)
    linarith
  have h2 : ov e (a,b) = min e.2 b - max e.1 a := max_eq_right (sub_pos.mpr h1).le
  rw [pb, ite_eq_left h1, xl, h2]
  exact h.bias _ _ (le_max_right _ _) h1 (min_le_right _ _)

theorem pb_zero {e : ℝ × ℝ} (he : ov e (a,b) = 0) : pb β n a b e = 0 := by
  have h1 : ¬ max e.1 a < min e.2 b := by
    intro hh
    have : ov e (a,b) = min e.2 b - max e.1 a := max_eq_right (sub_pos.mpr hh).le
    linarith [sub_pos.mpr hh]
  rw [pb, ite_eq_right h1]

def crs (a b : ℝ) (e : ℝ × ℝ) : ℝ :=
  (if e.1 < a ∧ a < e.2 then 1 else 0) + if e.1 < b ∧ b < e.2 then 1 else 0

theorem crs_nonneg (e : ℝ × ℝ) : 0 ≤ crs a b e := by unfold crs; split_ifs <;> norm_num

theorem crs_sum (hb : PartitionOn (fun _ => True) B) : ∑ e ∈ B, crs a b e ≤ 2 := by
  unfold crs
  rw [Finset.sum_add_distrib]; linarith [cross_one hb a, cross_one hb b]

theorem crs_ge {e : ℝ × ℝ} (he : 0 < ov e (a,b)) (hn : ¬(a ≤ e.1 ∧ e.2 ≤ b)) : 1 ≤ crs a b e := by
  have h1 : max e.1 a < min e.2 b := by
    by_contra! hh
    have : ov e (a,b) = 0 := max_eq_left (sub_nonpos.mpr hh)
    linarith
  obtain ⟨h2,h3⟩ := max_lt_iff.mp h1
  obtain ⟨h4,h5⟩ := lt_min_iff.mp h2
  obtain ⟨h6,h7⟩ := lt_min_iff.mp h3
  unfold crs
  by_cases h : a ≤ e.1
  · have : b < e.2 := by by_contra! hh; exact hn ⟨h,hh⟩
    rw [ite_eq_left (show e.1 < b ∧ b < e.2 from ⟨h5,this⟩)]; split_ifs <;> norm_num
  · rw [ite_eq_left (show e.1 < a ∧ a < e.2 from ⟨not_le.mp h,h6⟩)]; split_ifs <;> norm_num

def shB (m t₀ a b : ℝ) (B : Bins) : Bins := (ins B a b).filter fun e => m*(e.2-e.1)/t₀ < 1/5
def gdB (m t₀ a b : ℝ) (B : Bins) : Bins := (ins B a b).filter fun e => ¬ m*(e.2-e.1)/t₀ < 1/5

theorem qn_split (m t₀ : ℝ) (w : Batch) : qn μ n (ins B a b) w =
    qn μ n (shB m t₀ a b B) w + qn μ n (gdB m t₀ a b B) w :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem mem_sh {e : ℝ × ℝ} : e ∈ shB m t₀ a b B ↔ e ∈ B ∧ (a ≤ e.1 ∧ e.2 ≤ b) ∧ m*(e.2-e.1)/t₀ < 1/5 := by
  simp only [shB, ins, Finset.mem_filter, and_assoc]
theorem mem_gd {e : ℝ × ℝ} : e ∈ gdB m t₀ a b B ↔ e ∈ B ∧ (a ≤ e.1 ∧ e.2 ≤ b) ∧ 1/5 ≤ m*(e.2-e.1)/t₀ := by
  simp only [gdB, ins, Finset.mem_filter, and_assoc, not_lt]

theorem sum_sh (φ : ℝ × ℝ → ℝ) : ∑ e ∈ shB m t₀ a b B, φ e =
    ∑ e ∈ B, if e ∈ shB m t₀ a b B then φ e else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext e
  simp only [Finset.mem_filter]; exact ⟨fun h => ⟨(mem_sh.mp h).1,h⟩, fun h => h.2⟩
theorem sum_gd (φ : ℝ × ℝ → ℝ) : ∑ e ∈ gdB m t₀ a b B, φ e =
    ∑ e ∈ B, if e ∈ gdB m t₀ a b B then φ e else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext e
  simp only [Finset.mem_filter]; exact ⟨fun h => ⟨(mem_gd.mp h).1,h⟩, fun h => h.2⟩

/-- Adding up the costs of all bins that meet the block. -/
theorem Loc.sum_cost (h : Loc μ β n m f₀ t₀ σ a b) (hb : PartitionOn (fun _ => True) B)
    {c z : ℝ} (hz : 0 ≤ z) {G : ℝ × ℝ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hc : ∀ x : ℝ, 0 ≤ x → x*c - 2 ≤ x^3/2 - σ*x) {c₁ : ℝ} (hc₁ : c + σ ≤ c₁)
    (hG : ∀ e ∈ B, a ≤ e.1 ∧ e.2 ≤ b → 1/5 ≤ m*(e.2-e.1)/t₀ →
      f₀*(m*(e.2-e.1)/t₀*c - z*(ov e (a,a+4*w) + ov e (b-4*w,b))) ≤
        G e + f₀*((m*(e.2-e.1)/t₀)^3/2 - σ*(m*(e.2-e.1)/t₀))) :
    f₀*(m*(b-a)/t₀*c - 4 - 8*z*w) ≤ ∑ e ∈ shB m t₀ a b B, m*(e.2-e.1)/t₀*c₁*f₀ +
      ∑ e ∈ gdB m t₀ a b B, G e + bias1 β n B a b := by
  have hf := h.f0
  have one : ∀ e ∈ B, f₀*(xl m t₀ a b e*c - 2*crs a b e - z*(ov e (a,a+4*w) + ov e (b-4*w,b))) ≤
      (if e ∈ shB m t₀ a b B then m*(e.2-e.1)/t₀*c₁*f₀ else 0) +
      (if e ∈ gdB m t₀ a b B then G e else 0) + pb β n a b e := by
    intro e he
    have hl := (hb.proper e he).2.1
    have hcr := crs_nonneg (a := a) (b := b) e
    have ho : 0 ≤ z*(ov e (a,a+4*w) + ov e (b-4*w,b)) :=
      mul_nonneg hz (add_nonneg (ov_nonneg _ _) (ov_nonneg _ _))
    by_cases hin : a ≤ e.1 ∧ e.2 ≤ b
    · have hx := h.xl_in hin hl
      have hx0 := h.xl_nonneg e
      have hp := h.pb_ge (e := e) (by rw [ov_in hin hl]; exact sub_pos.mpr hl)
      rw [hx] at hp hx0 ⊢
      by_cases hs : m*(e.2-e.1)/t₀ < 1/5
      · rw [ite_eq_left (mem_sh.mpr ⟨he,hin,hs⟩), ite_eq_right (fun hh => not_le.mpr hs (mem_gd.mp hh).2.2)]
        set x := m*(e.2-e.1)/t₀
        have h3 : 0 ≤ x^3 := by positivity
        have h4 : x*c - 2*crs a b e - z*(ov e (a,a+4*w) + ov e (b-4*w,b)) ≤ x*c₁ + (x^3/2 - σ*x) := by
          nlinarith [mul_le_mul_of_nonneg_left hc₁ hx0]
        have := mul_le_mul_of_nonneg_left h4 hf.le
        linarith
      · rw [ite_eq_right (fun hh => hs (mem_sh.mp hh).2.2), ite_eq_left (mem_gd.mpr ⟨he,hin,not_lt.mp hs⟩)]
        have := hG e he hin (not_lt.mp hs)
        have h5 : 0 ≤ f₀*crs a b e := by positivity
        linarith
    · rw [ite_eq_right (fun hh => hin (mem_sh.mp hh).2.1), ite_eq_right (fun hh => hin (mem_gd.mp hh).2.1)]
      rcases (ov_nonneg e (a,b)).eq_or_lt with h0 | h0
      · rw [pb_zero h0.symm, xl, ← h0]
        have : 0 ≤ f₀*(2*crs a b e + z*(ov e (a,a+4*w) + ov e (b-4*w,b))) := by positivity
        simp only [mul_zero, zero_div, zero_mul]
        linarith
      · have hp := h.pb_ge h0
        have h6 := crs_ge h0 hin
        have h7 := hc _ (h.xl_nonneg e)
        have := mul_le_mul_of_nonneg_left (show xl m t₀ a b e*c - 2*crs a b e -
          z*(ov e (a,a+4*w) + ov e (b-4*w,b)) ≤
          xl m t₀ a b e^3/2 - σ*xl m t₀ a b e by linarith) hf.le
        linarith
  have key := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum_sh, ← sum_gd] at key
  refine le_trans ?_ key
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    h.xl_sum hb, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 := crs_sum (a := a) (b := b) hb
  have h2 := ov_sum_le hb (g := (a,a+4*w)) (by simp [hw])
  have h3 := ov_sum_le hb (g := (b-4*w,b)) (by simp [hw])
  simp only at h2 h3
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hz
  refine mul_le_mul_of_nonneg_left ?_ hf.le
  linarith

theorem Loc.gd_card (h : Loc μ β n m f₀ t₀ σ a b) (hb : PartitionOn (fun _ => True) B) :
    ((gdB m t₀ a b B).card:ℝ) ≤ 5*(m*(b-a)/t₀) := by
  have h1 : ((gdB m t₀ a b B).card:ℝ)*(1/5) ≤ ∑ e ∈ gdB m t₀ a b B, xl m t₀ a b e := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun e he => ?_
    obtain ⟨h1,h2,h3⟩ := mem_gd.mp he
    rwa [h.xl_in h2 (hb.proper e h1).2.1]
  have h2 : ∑ e ∈ gdB m t₀ a b B, xl m t₀ a b e ≤ ∑ e ∈ B, xl m t₀ a b e :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (mem_gd.mp he).1) fun e _ _ => h.xl_nonneg e
  rw [h.xl_sum hb] at h2
  linarith

theorem part_dsj (hb : PartitionOn (fun _ => True) B) {S : Bins} (hS : S ⊆ B) :
    ∀ e ∈ S, ∀ g ∈ S, e ≠ g → Dsj e g := fun _ he _ hg hne => hb.disjoint (hS he) (hS hg) hne

theorem sh_sub : shB m t₀ a b B ⊆ B := fun _ he => (mem_sh.mp he).1
theorem gd_sub : gdB m t₀ a b B ⊆ B := fun _ he => (mem_gd.mp he).1

end OracleCount.Information
