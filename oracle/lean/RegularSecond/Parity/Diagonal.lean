module
public import RegularSecond.Parity.Cloud
public import RegularSecond.Parity.Scales
public import RegularSecond.LineSpline.Exist

/-! # Heavy tails can separate the two parities by more than the gap scale

On the same subsequence, the diagonal alone exhibits this effect for
every count in a fixed relative window, without an exceptional set. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

/-- The mean diagonal correction before multiplication by two. -/
def term (U : Set ℝ) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (n m : ℕ) : ℝ :=
  (∫ x, f x * dq (cut U k) (1/m) x x) / n

theorem large_diagonal : ∃ f v : ℝ → ℝ,
    (∀ Ω ∈ lineDomains, LineH1 Ω f v ∧ HalfSmooth Ω v) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/2 → LogMoment f θ) ∧
    ¬LogMoment f (1/2) ∧ ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ c > (0:ℝ), ∀ Ω ∈ lineDomains, ∀ U, Pair Ω U →
    ∀ᶠ i in atTop, (∃ k, SplineKernel Ω (gap4 1 (u i)) k) ∧
      ∀ k, SplineKernel Ω (gap4 1 (u i)) k →
      ∀ e o : ℕ, near v (u i) e → near v (u i) o → Even e → Odd o →
        c * log (log (u i)) * LineGap.gapScale v (u i) ≤
          term U f k (u i) e - term U f k (u i) o := by
  obtain ⟨f,v,H,ht,hno,u,hu,⟨l,hl⟩,h⟩ := cloud_sharp
  have hΩ₀ : (univ : Set ℝ) ∈ lineDomains := by simp [lineDomains]
  have hp := factor_pos hΩ₀ (H _ hΩ₀).1
  refine ⟨f,v,H,ht,hno,u,hu,1/(10*factor v),by positivity,fun Ω hΩ U P => ?_⟩
  have hf := (H Ω hΩ).1
  filter_upwards [h,hu.tendsto_atTop.eventually (scales hΩ hf),
    hu.tendsto_atTop.eventually_ge_atTop 4096] with i h₁ ⟨hw,hw',hd,hm⟩ hn
  obtain ⟨g,b,r,he,hg,hb,hr,hbp,hbm,hsupp,hrm,hgs⟩ := h₁
  obtain ⟨hK,hδ⟩ := knots hn (hl i)
  have hg1 := past_mass hf hw' he hg hb hr hbp hbm hrm
  refine ⟨exists_kernel P hd,fun k hk e o h₁ h₂ h₃ h₄ => ?_⟩
  have aux (m : ℕ) (h : near v (u i) m) := by
    obtain ⟨hm0,hx,hs,hy⟩ := hm m h
    have hq : 1/(m:ℝ) ≤ (u i:ℝ)^(-(1/4):ℝ) := by
      rw [gap4,one_mul] at hs hd
      linarith
    exact stage P hk hK hδ hm0 rfl hs hy hw he hg hb hr hbp hbm
      (fun x ha => by obtain ⟨j,hj,h⟩ := hsupp x ha; exact ⟨j,hj,h.trans hx⟩)
      hrm (hgs _ (by positivity) hq) hg1
  exact compare hΩ hf (by omega) hw hd h₁ h₂ ((aux e h₁).1 h₃) ((aux o h₂).2 h₄)

end OracleCount.RegularSecond.Parity
