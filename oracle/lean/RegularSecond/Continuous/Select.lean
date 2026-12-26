module
public import RegularSecond.Continuous.Oracle
public import RegularSecond.Continuous.DriftSharp
public import RegularSecond.Continuous.Score
public import RegularSecond.Continuous.Exception
public import RegularSecond.Aggregate.PhaseDiag

/-! # Uniform comparison of the spline criteria with continuous hindsight -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline

variable {Ω U : Set ℝ} {B : Set (ℝ × ℝ)} {f f' v : ℝ → ℝ} {θ η c C : ℝ}
    {k : ℕ → ℝ → ℝ → ℝ}

/-- Either a grid is too expensive by both criteria, or the score tracks
loss coarsely and, below the exceptional loss threshold, finely. -/
def tracks (b γ t L S : ℝ) : Prop :=
  (b ≤ L ∧ b ≤ S) ∨ (|S-L| ≤ 1/200*γ ∧ (b-96/100*γ ≤ L ∨ |S-L| ≤ t))

private theorem compare {A : Set (ℝ × ℝ)} {L S : ℝ × ℝ → ℝ} {b γ t q z : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/200*γ) (hq : q ≤ b - 99/100*γ)
    (hh : ∃ H ∈ A, L H ≤ q+t) (hu : ∀ H ∈ A, tracks b γ t (L H) (S H - z))
    {G} (hg : G ∈ A) (hmin : ∀ H ∈ A, S G ≤ S H) : L G ≤ q + 4*t := by
  obtain ⟨H,hH,hl⟩ := hh
  have h1 : |S H - z - L H| ≤ t := by
    rcases hu H hH with ⟨h,_⟩ | ⟨_,h|h⟩
    · linarith
    · linarith
    · exact h
  have h2 := (abs_le.mp h1).2
  have h3 := hmin H hH
  rcases hu G hg with ⟨_,h⟩ | ⟨h,h'|h'⟩
  · linarith
  · linarith [(abs_le.mp h).1]
  · linarith [(abs_le.mp h').1]

private theorem aligned_of_fits (P : Pair Ω U) {h a : ℝ} (hh : Fits Ω h a) : Aligned U a := by
  rcases hh.2 with rfl | ha
  · right; rcases P with h | h
    · exact h.2
    · have hneg : (-1:ℝ) ∈ Ici 0 := h.1 ▸ (mem_univ (-1:ℝ))
      norm_num at hneg
  · exact Or.inl ha

private theorem spread_two (D : LineSpline.Dens U f v C) {h a : ℝ}
    (hh : 0 < h) (ha : Aligned U a) : Shift.spread a f h ≤ 2 := by
  rcases ha with rfl | rfl
  · exact LineSpline.spread_le D hh
  · exact Shift.spread_le a D hh

theorem tracking (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    (hB : Mesh.continuousFamily Ω B) (hc : 0 < c)
    (K : ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n)) (hη : 0 < η) :
    Likely f fun n X => ∀ rule, ∃ z : ℝ, ∀ G ∈ mesh B n,
      tracks (3/2*(lineCount f' n/n)) (lineScale f f' n) (η * target θ n)
        (loss f G.1 G.2 X) (score rule (k n) G X - z) := by
  classical
  obtain ⟨U,P⟩ := exists_pair hΩ
  obtain ⟨v,C,D,hv⟩ := exists_dens P hf hs
  have he := P.ae_eq (f := f) fun x hx => (hf.outside x hx).1
  obtain ⟨h₁,h₂⟩ := weaker hΩ hf hθ hm
  obtain ⟨W,_,hw⟩ := hf.risk_half hΩ hs
  obtain ⟨A,_,ha⟩ := mesh_loss hΩ hf hB
  obtain ⟨ρ,hρ,hfar⟩ := far_likely hΩ hf hB
  have hx := exceptional_loss hΩ hf hs h₁ hB D hv hc
  have hr := representation hB P D he hc K
  refine (hr.and (hfar.and ((avoid ha).and (avoid hx)))).mono ?_
  filter_upwards [hw,localize D hc W A hρ,exc_sharp D hc (moment_congr he.symm h₂) hη,
    scales hΩ hf θ hη] with n hw hloc hsharp ⟨_,ht,_⟩ X ⟨hr,hfar,ha,hx⟩ rule
  obtain ⟨g,d,r,z,he',hd,hr⟩ := hr rule
  refine ⟨z,fun G hG => ?_⟩
  have hGB := sub B n hG
  have hfit := fits_of_mem hB.mem hGB
  have hal := aligned_of_fits P hfit
  obtain ⟨hb,hscr⟩ := hr G hG
  have hl := hloc he' hd hfit.1 hG.2 hal (r G.1 G.2) (risk f n G.1 G.2) (loss f G.1 G.2 X)
    (hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (spread_two D hfit.1 hal)
      (by have := hfit.1; positivity))))
  have hq := hsharp he' hd hfit.1 hG.2 hal
  simp only [LineSpline.count_congr hv,LineSpline.scale_congr he hv,
    show (3/4+1/20:ℝ) = 4/5 by norm_num, mul_div_assoc W, mul_div_assoc (3/2+ρ),
    mul_div_assoc (3/2:ℝ)] at hl hq
  have hl' := hl (fun h => ⟨by linarith only [(abs_le.mp (hw _ _ hfit h)).1],
    le_of_not_gt fun hlt => ha ⟨G,hG,h,hlt⟩⟩) (hfar G hGB)
  rw [hscr,add_sub_cancel_right]
  rcases lt_or_ge (lineCount f' n ^ (4/5:ℝ)) |1/G.1 - lineCount f' n| with h|h
  · exact Or.inl (hl'.1 h)
  right
  rw [add_sub_cancel_left]
  refine ⟨hl'.2 h,?_⟩
  rcases lt_or_ge (thr C c * (n:ℝ)^(-(1/6+1/100):ℝ))
      |wave v (gap4 c n) (1/G.1) (G.2/G.1)| with hw'|hw'
  · exact Or.inl (le_of_not_gt fun hlt => hx ⟨G,hG,h,hw',hlt⟩)
  · right
    refine (hq h hw' _ hb).trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    simpa only [target,ite_true] using ht

/-- All minimizers of either observable score compete with the unrestricted
loss infimum, simultaneously on the same sample. -/
theorem mesh_regret (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    (hB : Mesh.continuousFamily Ω B) (hc : 0 < c)
    (K : ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n)) (hη : 0 < η) :
    Likely f fun n X => ∀ rule, ∀ G ∈ mesh B n,
      (∀ H ∈ mesh B n, score rule (k n) G X ≤ score rule (k n) H X) →
      loss f G.1 G.2 X ≤ bestLoss B f X + η * target θ n := by
  have h : 0 < η/4 := by positivity
  refine ((mesh_comparator hΩ hf hs hθ hm hB h).and
    (tracking hΩ hf hs hθ hm hB hc K h)).mono ?_
  filter_upwards [scales hΩ hf θ h] with n ⟨ht,_,ht'⟩ X ⟨⟨hb,hh⟩,hu⟩ rule G hg hmin
  obtain ⟨z,hz⟩ := hu rule
  have h1 := compare (S := fun H => score rule (k n) H X)
    (L := fun H => loss f H.1 H.2 X) (mul_pos h ht) ht' hb hh hz hg hmin
  rwa [show 4 * (η/4 * target θ n) = η * target θ n by ring] at h1

end OracleCount.RegularSecond.Continuous
