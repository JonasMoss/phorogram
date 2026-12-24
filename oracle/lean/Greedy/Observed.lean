import Greedy.SampleLaw
import Greedy.ObservedSite

/-!
# A formulation with sample counts in place of moment hypotheses

The small window about a site has fixed width proportional to r.
The constant for large windows may depend on the rounding parameters.
-/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot GreedyLimits GreedyCoverage
  GreedyRounding GreedyRisk GreedySufficiency
open scoped Topology
noncomputable section
namespace GreedyEmpirical

abbrev Sample (n : ℕ) := Fin n → ℝ
abbrev Loss := ∀ n : ℕ, Sample n → ℝ
abbrev Trees := ∀ n : ℕ, Forest (Sample n)

structure ObservedGrid (g : ℝ → ℝ)
    (n k : ℕ) (p : Params) (f : Forest (Sample n)) (a : Sample n → ℕ → Site) (right : Sample n → Site)
    (N : Sample n → Net p) (A D : ℝ) (r b : Sample n → ℝ) : Prop where
  cover : ∀ x, ∀ t ∈ f.pool x, ∃ s ∈ (N x).points, |s-t| ≤ p.r
  position : ∀ x, ∀ i < cells n k, (a x i).x = (i:ℝ)*scale n/cells n k
  left : ∀ x, 0 ∈ (N x).points
  fixed : ∀ x, (right x).e = 0 ∧ (right x).err = 0
  localize : ∀ i < cells n k, ObservedSite g p (fun x => a x i) A D
  nearest : ∀ x, ∀ i < cells n k, Nearest p (N x) (a x i)
  paths : ∀ᵐ x ∂sampleLaw g n, Paths n p (N x) (sites n k a right x) (r x) (b x)

def Observed (f : ℝ → ℝ) (F : Trees)
    (result : Loss) (bench : ∀ n, ℕ → Sample n → ℝ) : Prop :=
  ∀ k : ℕ, ∃ c Δ A : ℝ, 0 ≤ c ∧ 0 < Δ ∧
    ∀ p : Params, p.c = c → p.Δ = Δ → p.r < 1 →
    ∃ (D : ℝ) (a : ∀ n, Sample n → ℕ → Site) (right : ∀ n, Sample n → Site) (N : ∀ n, Sample n → Net p),
      ∀ᶠ n in atTop,
        ObservedGrid f n k p (F n) (a n) (right n) (N n) A D (result n) (bench n (cells n k))

theorem Observed.windows {f : ℝ → ℝ} {F : Trees} {result : Loss}
    {bench : ∀ n, ℕ → Sample n → ℝ} (h : Observed f F result bench) (hf : H1Density f) :
    WindowGrids (sampleLaw f) F result bench := by
  intro k
  obtain ⟨c,Δ,A,hc,hΔ,hgrid⟩ := h k
  obtain ⟨M,hM,hm⟩ := fixed_windows hf A
  refine ⟨c,Δ,1+M,hc,hΔ,by positivity,?_⟩
  intro p hpc hpd hpr
  obtain ⟨D,a,right,N,hdata⟩ := hgrid p hpc hpd hpr
  obtain ⟨W,hW,hw⟩ := fixed_windows hf D
  refine ⟨1+W,a,right,N,by positivity,?_⟩
  have ht : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  filter_upwards [eventually_ge_atTop 2,ht'.eventually_ge_atTop (1/p.r),hdata] with n hn hr hu
  refine ⟨hu.cover,hu.position,hu.left,hu.fixed,?_,hu.nearest,hu.paths⟩
  intro i hi
  exact (hu.localize i hi).windows hf hn ((div_le_iff₀ p.hr).mp hr) hm hw

end GreedyEmpirical
