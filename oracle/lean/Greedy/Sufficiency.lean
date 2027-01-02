import Greedy.Coverage
import Greedy.Paths
import Greedy.Risk
import Greedy.SiteMoments

/-!
# A conditional sufficiency theorem for many greedy starts

Fix the forest before choosing any auxiliary comparison grid or net.
The population comparator and the result are measured in n^(2/3)
loss units. The net is solely a device in the proof.
-/

open Filter MeasureTheory GreedyLimits GreedyGeometry GreedyCoverage
  GreedyRounding GreedyRisk
open scoped Topology
noncomputable section
namespace GreedySufficiency

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {js : ℕ → List ℕ} {F : ∀ n, Forest (Ω n)}
    {result : ∀ n, Ω n → ℝ} {bench : ∀ n, ℕ → Ω n → ℝ}

def sites (n k : ℕ) {S : Type} (a : S → ℕ → Site) (right : S → Site) (x : S) :=
  (List.range (cells n k)).map (a x) ++ [right x]

/-- The input for one comparison grid at a fixed radius.
Neither coverage nor a comparison of the two optimal risks is assumed. -/
structure GridData {S : Type} [MeasurableSpace S] (law : Measure S)
    (n k : ℕ) (p : Params) (f : Forest S) (a : S → ℕ → Site) (right : S → Site)
    (N : S → Net p) (K M : ℝ) (r b : S → ℝ) : Prop where
  cover : ∀ x, ∀ t ∈ f.pool x, ∃ s ∈ (N x).points, |s-t| ≤ p.r
  position : ∀ x, ∀ i < cells n k, (a x i).x = (i:ℝ)*scale n/cells n k
  fixed : ∀ x, (right x).e = 0 ∧ (right x).err = 0
  moment : ∀ i < cells n k, SiteMoments law p (fun x => a x i) K M
  nearest : ∀ x, ∀ i < cells n k, Nearest p (N x) (a x i)
  paths : ∀ᵐ x ∂law, Paths n p (N x) (sites n k a right x) (r x) (b x)

/-- The grid spacing and the coefficient in the near-site bound must
work for all rounding parameters at a given grid density k. -/
def Grids (μ : ∀ n, Measure (Ω n)) (F : ∀ n, Forest (Ω n))
    (result : ∀ n, Ω n → ℝ) (bench : ∀ n, ℕ → Ω n → ℝ) : Prop :=
  ∀ k : ℕ, ∃ c Δ K : ℝ, 0 ≤ c ∧ 0 < Δ ∧ 0 ≤ K ∧
    ∀ p : Params, p.c = c → p.Δ = Δ → p.r < 1 →
    ∃ (M : ℝ) (a : ∀ n, Ω n → ℕ → Site) (right : ∀ n, Ω n → Site) (N : ∀ n, Ω n → Net p),
      0 ≤ M ∧ ∀ᶠ n in atTop,
        GridData (μ n) n k p (F n) (a n) (right n) (N n) K M (result n) (bench n (cells n k))

theorem count_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (cells n k : ℝ) + 1 ≤ ((k:ℝ)+3) * scale n := by
  have h1 : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  linarith only [h1,(div_le_iff₀ (scale_pos hn)).mp (density_bound hn k)]

theorem conditions (hs : Small js) (hd : Diverse js)
    (hr : Regular μ js F) (hg : Grids μ F result bench) :
    SiteConditions μ result bench := by
  intro k
  obtain ⟨c,Δ,K,hc,hΔ,hK,h⟩ := hg k
  refine ⟨c,Δ,((k:ℝ)+3)*K,hc,hΔ,?_⟩
  intro p hpc hpd hpr
  obtain ⟨M,a,right,N,hM,hdata⟩ := h p hpc hpd hpr
  refine ⟨((k:ℝ)+3)*M,fun n => sites n k (a n) (right n),?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0,hdata] with n hn hu
    refine ⟨moments_of_sites hn p (a n) (right n) (count_bound hn k) hu.moment
      (SiteMoments.fixed p (right n) hK hM (fun x => (hu.fixed x).1)
        (fun x => (hu.fixed x).2)), hu.paths.mono fun _ hh => hh.majorizes.le hn⟩
  · refine coverage hs hd hr k p a right ?_
      (hdata.mono fun _ hu x => (hu.fixed x).1)
      (hdata.mono fun _ hu i hi => (hu.moment i hi).farMeas)
    filter_upwards [hdata] with n hu
    apply of_net (N n) hu.cover
    intro x i hi
    exact ⟨hu.position x i hi,hu.nearest x i hi⟩

/-- Conditional sufficiency including convergence of the excess.
The free and fine grid limits are separate inputs, allowing other
laws and costs for which those limits are known. -/
theorem sufficient {oracle : ℕ → ℝ} {C : ℝ}
    (hs : Small js) (hd : Diverse js) (hr : Regular μ js F) (hg : Grids μ F result bench)
    (hi : ∀ᶠ n in atTop, Integrable (result n) (μ n))
    (hb : ∀ᶠ n in atTop, ∀ G : ℕ, 0 < G → Integrable (bench n G) (μ n) ∧
      0 ≤ ∫ x, bench n G x ∂μ n)
    (hfree : Tendsto oracle atTop (𝓝 C))
    (hfine : ∀ G : ℕ → ℕ, Tendsto (fun n => (G n : ℝ) / scale n) atTop atTop →
      Tendsto (fun n => ∫ x, bench n (G n) x ∂μ n) atTop (𝓝 C))
    (hlower : ∀ᶠ n in atTop, oracle n ≤ ∫ x, result n x ∂μ n) :
    Tendsto (fun n => ∫ x, result n x ∂μ n) atTop (𝓝 C) ∧
    Tendsto (fun n => (∫ x, result n x ∂μ n) - oracle n) atTop (𝓝 0) :=
  sharp hfree hfine hlower (comparison hi hb (conditions hs hd hr hg))

end GreedySufficiency
