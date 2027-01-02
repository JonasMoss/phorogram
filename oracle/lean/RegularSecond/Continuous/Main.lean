module
public import RegularSecond.Continuous.Select
public import RegularSecond.Continuous.Share

/-! # Continuous hindsight for the two empirical spline rules

Theorem 4 of regular-exact-line.md at log-moment orders 3/4 and 2.
All probabilities use outer measure. The quantifiers include any
tie-breaking on the mesh and any near-minimizer of continuous loss. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline

variable {Ω : Set ℝ} {B : Set (ℝ × ℝ)} {f f' : ℝ → ℝ} {η ε c : ℝ}
    {k : ℕ → ℝ → ℝ → ℝ} {G H : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ}

def Wins (B : Set (ℝ × ℝ)) (rule : Rule) (k : ℝ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ)
    (G : ℝ × ℝ) : Prop :=
  G ∈ mesh B n ∧ ∀ H ∈ mesh B n, score rule k G X ≤ score rule k H X

open Classical in
/-- Only the mesh and the observed scores are used. -/
def pick (B : Set (ℝ × ℝ)) (rule : Rule) (k : ℝ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ × ℝ :=
  if h : ∃ G, Wins B rule k X G then h.choose else (1,0)

/-- Ties and the choice between the scores may both depend on the data. -/
def Selects (B : Set (ℝ × ℝ)) (k : ℕ → ℝ → ℝ → ℝ)
    (G : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ X, ∃ rule, Wins B rule (k n) X (G n X)

theorem pick_spec (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hB : Mesh.continuousFamily Ω B) :
    ∀ᶠ n : ℕ in atTop, ∀ rule k (X : Fin n → ℝ), Wins B rule k X (pick B rule k X) := by
  classical
  obtain ⟨κ,_,hs⟩ := snap hΩ hf hB
  filter_upwards [hs,mesh_list hB,eventually_gt_atTop 0] with n hs ⟨S,hS,_⟩ hn rule k X
  have hm := hf.count_pos hΩ hn
  have hg : (1/lineCount f' n,0) ∈ B := by
    rcases hB with ⟨rfl,_⟩ | rfl
    · exact show 0 < 1/lineCount f' n by positivity
    · exact ⟨by change 0 < 1/lineCount f' n; positivity,rfl⟩
  obtain ⟨_,H,hH,_⟩ := hs _ hg (by simp) (by simp; positivity)
  have he (G) : G ∈ S ↔ G ∈ mesh B n := Set.ext_iff.mp hS G
  obtain ⟨J,hJ,hmin⟩ := Finset.exists_min_image S (fun G => score rule k G X)
    ⟨H,(he H).mpr hH⟩
  have hw : ∃ G, Wins B rule k X G := ⟨J,(he J).mp hJ,fun L hl => hmin L ((he L).mpr hl)⟩
  rw [pick,dite_eq_left hw]
  exact hw.choose_spec

theorem exists_selector (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hB : Mesh.continuousFamily Ω B)
    (hc : 0 < c) :
    ∃ k : ℕ → ℝ → ℝ → ℝ, (∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n)) ∧
      ∀ rule, Selects B k (fun n X => pick B rule (k n) X) := by
  obtain ⟨U,P⟩ := exists_pair hΩ
  have h (n : ℕ) : ∃ k, 0 < n → SplineKernel Ω (gap4 c n) k := by
    by_cases hn : 0 < n
    · obtain ⟨k,hk⟩ := exists_kernel P (show 0 < gap4 c n by unfold gap4; positivity)
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose k hk using h
  refine ⟨k,hk,fun rule => ?_⟩
  filter_upwards [pick_spec hΩ hf hB] with n hp X
  exact ⟨rule,hp rule (k n) X⟩

/-- A 3/4-log moment gives oₚ(sₙ) regret against the full family. -/
theorem noise_regret (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hm : LogMoment f (3/4)) (hB : Mesh.continuousFamily Ω B) (hc : 0 < c)
    (K : ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n))
    (hg : Selects B k G) (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n {X | bestLoss B f X + η * (√(lineCount f' n)/n) <
      loss f (G n X).1 (G n X).2 X}) atTop (𝓝 0) := by
  obtain ⟨a,ha,he⟩ := target_gap hΩ hf
  have hr := mesh_regret hΩ hf hs (.inl rfl) hm hB hc K (div_pos hη ha)
  suffices Likely f fun n X => loss f (G n X).1 (G n X).2 X ≤
      bestLoss B f X + η * (√(lineCount f' n)/n) by
    simpa only [Likely,not_le] using this
  refine hr.mono ?_
  filter_upwards [he,hg] with n ⟨_,he⟩ hg X h
  obtain ⟨rule,h₁,h₂⟩ := hg X
  simpa only [he,← mul_assoc,div_mul_cancel₀ _ ha.ne'] using h rule _ h₁ h₂

/-- A second log moment gives oₚ(sₙ/√log n) regret. -/
theorem gap_regret (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hm : LogMoment f 2) (hB : Mesh.continuousFamily Ω B) (hc : 0 < c)
    (K : ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n))
    (hg : Selects B k G) : SmallRegret B f f' G := by
  obtain ⟨a,ha,he⟩ := target_gap hΩ hf
  refine ⟨?_,fun η hη => ?_⟩
  · filter_upwards [hg] with n hg X
    obtain ⟨_,h,_⟩ := hg X
    exact sub B n h
  have hr := mesh_regret hΩ hf hs (.inr rfl) hm hB hc K (div_pos hη ha)
  suffices Likely f fun n X => loss f (G n X).1 (G n X).2 X ≤
      bestLoss B f X + η * LineGap.gapScale f' n by
    simpa only [Likely,not_le] using this
  refine hr.mono ?_
  filter_upwards [he,hg] with n ⟨he,_⟩ hg X h
  obtain ⟨rule,h₁,h₂⟩ := hg X
  simpa only [he,← mul_assoc,div_mul_cancel₀ _ ha.ne'] using h rule _ h₁ h₂

/-- Agreement with arbitrary continuous hindsight up to a vanishing
fraction of observations, allowing a common relabeling of the bins. -/
theorem agreement (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hm : LogMoment f 2) (hB : Mesh.continuousFamily Ω B) (hc : 0 < c)
    (K : ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n))
    (hg : Selects B k G) (hh : SmallRegret B f f' H) (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ε ≤ gridDist (G n X) (H n X) ∨
      ε ≤ share (G n X) (H n X) X}) atTop (𝓝 0) :=
  share_of_regret hΩ hf hB.mem (gap_regret hΩ hf hs hm hB hc K hg) hh hε

end OracleCount.RegularSecond.Continuous
