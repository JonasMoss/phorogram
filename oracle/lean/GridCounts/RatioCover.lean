module
public import GridCounts.ReflectedPilot
public import GridCounts.LLNCover
import Mathlib.Tactic

/-! # A common cover for the reflected pilot and oracle

For oracle/notes/ratio-one-general.md §§3 and 5, Corollary 3 and the proofs
of Theorems 1 and 2. Choose the slope cutoff before the tiling constants, then
take a large radius R and boundary strip of width 1/R. The rounded windows
keep the original lattice endpoints and satisfy the spacing of Step 4.
-/

open Real Set MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope Asymptotics

/-- The comparison holds simultaneously for all minimizers. Its exceptional
probability is at most η and its expected absolute error at most εη J.
The same windows can be used for the centered Gaussian count comparison. -/
def HasRatioCover (f : ℝ → ℝ) (n G : ℕ) (b δ ζ R ε η : ℝ) : Prop :=
  ∃ k m p,
    ∃ v : GuardedCover n k m p (cubeTime n) G 0 δ ζ R f,
    ∃ w : Fin k → CountWindow (cubeTime n) (G/cubeTime n) (R+1),
      v.PilotComparison (kernelPilot b) η
        ((ε*η)*(cubeTime n*(G/cubeTime n)^((1:ℝ)/5))) ∧
      (∀ i, (w i).l = (v.W i).L ∧ (w i).r = (v.W i).U) ∧
      (Fintype.card (Fin k) : ℝ) ≤ cubeTime n ∧
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) ∧
      (∀ i, (w i).x ∈ Icc ζ (1-ζ)) ∧
      (∀ i, ζ ≤ (w i).l ∧ (w i).r ≤ 1-ζ) ∧
      (∀ i, δ/2 ≤ |deriv f (w i).x|) ∧
      (∀ i, (w i).l ∈ latticeSites 0 (1/(G:ℝ)))

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
  {G : ℕ → ℕ} {b : ℕ → ℝ} {ε η : ℝ}

/-- The radius may also meet any condition that holds eventually for
each fixed positive slope cutoff. -/
theorem ratio_cover_when {P : ℝ → ℝ → Prop}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hg : SampleRegime cubeTime (fun n => G n))
    (hsmall : (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop)
    (hε : 0 < ε) (hη : 0 < η)
    (hP : ∀ δ > (0:ℝ), ∀ᶠ R in atTop, P δ R) :
    ∃ δ > (0:ℝ), ∃ ζ > (0:ℝ), ∃ R > (0:ℝ), P δ R ∧
      ∀ᶠ n in atTop, HasRatioCover f n (G n) (b n) δ ζ R ε η := by
  obtain ⟨F,_,h⟩ := reflected_pilot_windows hf hp hg hsmall hb hnb
  have hcut : 0 < ε*η/3 := by positivity
  have ht : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hflat := ((ht.const_div_atTop 1).rpow_const_nhds_zero
    (by norm_num : (0:ℝ) < 8/15)).const_mul F
  rw [mul_zero] at hflat
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (1:ℝ)).and (hflat.eventually_le_const hcut)).exists
  have hδ : 0 < 1/r := one_div_pos.mpr (one_pos.trans_le hr)
  obtain ⟨N,K,_,_,hv⟩ := h hδ ((div_le_one (one_pos.trans_le hr)).mpr hr)
  obtain ⟨R,hPR,hR,hK⟩ := ((hP _ hδ).and ((eventually_ge_atTop (1:ℝ)).and
    ((ht.const_div_atTop K).eventually_le_const hcut))).exists
  have hR' := one_pos.trans_le hR
  have hz : 0 < 1/R := one_div_pos.mpr hR'
  have hbound : K/R + K*(1/R) + F*(1/r)^((8:ℝ)/15) ≤ ε*η := by
    rw [← mul_div_assoc,mul_one]
    linarith only [hr',hK]
  refine ⟨1/r,hδ,1/R,hz,R,hR',hPR,?_⟩
  filter_upwards [hv hz hR' hη,hg.root,hg.fine.eventually_ge_atTop 1] with n hn hT hΛ
  obtain ⟨d,hd,hd',k,m,p,v,htile,hpilot⟩ := hn
  obtain ⟨w,hw,hstrip,hx,hslope,hsep⟩ := htile.count_windows hT hΛ hd'
  have hwidth : 1 ≤ 2*R := by linarith only [hR]
  have hcard := window_card hT hR' v.ordered
    (fun i => (v.W i).lower.trans (v.W i).left)
    (fun i => (v.W i).right.trans (v.W i).upper) (fun i => (v.W i).width)
  refine ⟨k,m,p,v,w,?_,fun i => ⟨(hw i).1,(hw i).2.1⟩,
    hcard.trans (div_le_self hT.le hwidth),?_,hx,hstrip,hslope,?_⟩
  · obtain ⟨bad,hm,hprob,err,hi,he,hfit⟩ := hpilot
    exact ⟨bad,hm,hprob,err,hi,he.trans (mul_le_mul_of_nonneg_right hbound
      (by positivity)),hfit⟩
  · exact fun i j hij => (div_le_div_of_nonneg_right hwidth hT.le).trans
      (hd.trans (hsep i j hij))
  intro i
  rw [(hw i).1]
  exact (v.W i).start

theorem ratio_cover
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hg : SampleRegime cubeTime (fun n => G n))
    (hsmall : (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/Real.log (n:ℝ)) atTop atTop)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∃ ζ > (0:ℝ), ∃ R > (0:ℝ),
      ∀ᶠ n in atTop, HasRatioCover f n (G n) (b n) δ ζ R ε η := by
  obtain ⟨δ,hδ,ζ,hζ,R,hR,_,h⟩ := ratio_cover_when (P := fun _ _ => True)
    hf hp hg hsmall hb hnb hε hη (fun _ _ => .of_forall fun _ => trivial)
  exact ⟨δ,hδ,ζ,hζ,R,hR,h⟩

end OracleCount.GridCone
