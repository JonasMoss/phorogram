import Greedy.Gap
import Greedy.WindowSite
import Greedy.Sufficiency
import Greedy.Odds

/-!
# Starts including the single interval

The global gap estimate follows from the one-root tree. All the
stochastic estimates required here concern deterministic windows.
-/

open Filter MeasureTheory GreedyLimits GreedyGeometry GreedyCoverage
  GreedyDisplacement GreedyRounding GreedyRisk
open scoped Topology
noncomputable section
namespace GreedySufficiency

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {js : ℕ → List ℕ} {F : ∀ n, Forest (Ω n)}
    {result : ∀ n, Ω n → ℝ} {bench : ∀ n, ℕ → Ω n → ℝ}

/-- A stronger window bound also controls the tails of unusually wide
gaps. B may be zero when fitting the known target. -/
structure TreeWindows (μ : ∀ n, Measure (Ω n)) (js : ℕ → List ℕ)
    (F : ∀ n, Forest (Ω n)) : Prop where
  grows : ∀ᶠ n in atTop, Grows n (js n) (F n)
  windows : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ n in atTop,
    WindowMoments (μ n) (F n).rule (F n).bad 8 C 512 ∧
    (μ n).real (F n).bad ≤ B/(scale n)^8

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem TreeWindows.regular (h : TreeWindows μ js F) : Regular μ js F := by
  obtain ⟨C,B,hc,_,hw⟩ := h.windows
  refine ⟨h.grows,?_,8,C,by decide,hc,hw.mono fun _ t => t.1⟩
  have ht : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n => B/(scale n)^8) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp ht).const_div_atTop _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => measureReal_nonneg) (hw.mono fun _ t => t.2)

/-- One realization of the auxiliary comparison. The net contains
the support endpoints. Its images preserve the values there. -/
structure WindowGrid {S : Type} [MeasurableSpace S] (law : Measure S)
    (n k : ℕ) (p : Params) (f : Forest S) (a : S → ℕ → Site) (right : S → Site)
    (N : S → Net p) (K W : ℝ) (r b : S → ℝ) : Prop where
  cover : ∀ x, ∀ t ∈ f.pool x, ∃ s ∈ (N x).points, |s-t| ≤ p.r
  position : ∀ x, ∀ i < cells n k, (a x i).x = (i:ℝ)*scale n/cells n k
  left : ∀ x, 0 ∈ (N x).points
  fixed : ∀ x, (right x).e = 0 ∧ (right x).err = 0
  windows : ∀ i < cells n k, SiteWindows law p (fun x => a x i) K W
  nearest : ∀ x, ∀ i < cells n k, Nearest p (N x) (a x i)
  paths : ∀ᵐ x ∂law, Paths n p (N x) (sites n k a right x) (r x) (b x)

def WindowGrids (μ : ∀ n, Measure (Ω n)) (F : ∀ n, Forest (Ω n))
    (result : ∀ n, Ω n → ℝ) (bench : ∀ n, ℕ → Ω n → ℝ) : Prop :=
  ∀ k : ℕ, ∃ c Δ K : ℝ, 0 ≤ c ∧ 0 < Δ ∧ 0 ≤ K ∧
    ∀ p : Params, p.c = c → p.Δ = Δ → p.r < 1 →
    ∃ (W : ℝ) (a : ∀ n, Ω n → ℕ → Site) (right : ∀ n, Ω n → Site) (N : ∀ n, Ω n → Net p),
      0 ≤ W ∧ ∀ᶠ n in atTop,
        WindowGrid (μ n) n k p (F n) (a n) (right n) (N n) K W (result n) (bench n (cells n k))

theorem WindowGrids.grids (hg : WindowGrids μ F result bench)
    (h1 : ∀ᶠ n in atTop, 1 ∈ js n) (ht : TreeWindows μ js F) :
    Grids μ F result bench := by
  obtain ⟨C,B,hc,hb,hw⟩ := ht.windows
  intro k
  obtain ⟨c,Δ,K,hc',hΔ,hK,h⟩ := hg k
  refine ⟨c,Δ,K,hc',hΔ,hK,?_⟩
  intro p hpc hpd hpr
  obtain ⟨W,a,right,N,hW,hdata⟩ := h p hpc hpd hpr
  have hd := gapBound_nonneg hc hb
  refine ⟨windowCap p (gapBound C B) W,a,right,N,windowCap_nonneg p hd hW,?_⟩
  filter_upwards [eventually_gt_atTop 0,h1,ht.grows,hw,hdata] with n hn hone hgr hm hu
  refine ⟨hu.cover,hu.position,hu.fixed,?_,hu.nearest,hu.paths⟩
  have ha := of_net (N n) hu.cover
    (fun x i hi => ⟨hu.position x i hi,hu.nearest x i hi⟩)
  intro i hi
  refine (hu.windows i hi).moments hd hW (gap_tail hn hone hc hb hm.1 hm.2 hgr ha hpr hi ?_)
  intro ω
  have he := (hu.nearest ω i hi).2.2.1 0 (hu.left ω)
  have ht' := scale_pos hn
  rw [hu.position ω i hi,zero_sub,abs_neg,abs_of_nonneg (by positivity)] at he
  refine he.trans ((div_le_iff₀ (by exact_mod_cast cells_pos hn k : (0:ℝ) < cells n k)).mpr ?_)
  rw [mul_comm (scale n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) ht'.le

end GreedySufficiency
