module
public import GridCounts.ConeSample
public import Count.UniformTime

/-! A concrete density for the cone bound in ratio-one-general, §3.
On a window of a regular grid the cell masses for 1/2+x are uniformly
comparable to 1/G. All size assumptions are on the grid and sample alone. -/
open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem linear_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    linearLaw.real (Ioc a b) ∈ Icc ((b-a)/2) (3*(b-a)/2) := by
  have hm := strictMonoOn_cdf.mono (Icc_subset_Icc ha hb)
  have he := hm.monotoneOn (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
    (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hab
  rw [measureReal_def, linearLaw, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb),
    lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Ioc
      (fun x _ => (hasDerivAt_cdf x).hasDerivWithinAt) (hm.monotoneOn.mono Ioc_subset_Icc_self),
    ContinuousOn.image_Ioc_of_strictMonoOn hab continuous_cdf.continuousOn hm,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr he)]
  unfold cdf
  constructor <;> nlinarith

def sites (o G j : ℕ) : ℝ := (o + (j:ℝ))/G

theorem linear_cone :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n G o N M : ℕ} {A : ℝ}, 0 < G → G ≤ n →
      o+N ≤ G → 3*N ≤ G → 0 < M → 128*M ≤ N → 0 ≤ A →
      (iidLaw linearLaw n).real (draw n ⁻¹'
        badTip (empirical linearLaw n (sites o G) √((G:ℝ)/n)) N M A) ≤
        D * (A*√M+√((G:ℝ)/n)) := by
  obtain ⟨D,hD,h⟩ := empirical_fixed_cone linearLaw 2 (by norm_num)
  refine ⟨D,hD,?_⟩
  intro n G o N M A hG hGn ho hsize hM hN hA
  have hn : 0 < n := by omega
  have hG' : (0:ℝ) < G := by positivity
  have hg : Monotone (sites o G) := by
    intro a b hab
    unfold sites
    gcongr
  have mass (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
      linearLaw.real (Ioc (sites o G a) (sites o G b)) ∈
        Icc ((((b-a:ℕ):ℝ)/G)/2) (3*(((b-a:ℕ):ℝ)/G)/2) := by
    have hl : 0 ≤ sites o G a := by unfold sites; positivity
    have hr : sites o G b ≤ 1 := by
      unfold sites
      rw [div_le_iff₀ hG', one_mul]
      exact_mod_cast (show o+b ≤ G by omega)
    have he : sites o G b - sites o G a = ((b-a:ℕ):ℝ)/G := by
      unfold sites; rw [Nat.cast_sub hab, ← sub_div]; ring
    rw [← he]
    exact linear_interval hl (hg hab) hr
  refine h hn hg ?_ (by positivity) ?_ ?_ hM hN hA
  · refine (mass 0 N (by omega) le_rfl).2.trans ?_
    rw [Nat.sub_zero]
    have he : (3:ℝ)*N ≤ G := by exact_mod_cast hsize
    field_simp
    linarith
  · exact Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by exact_mod_cast hGn) (by positivity))
  · intro a b hab hb
    obtain ⟨hl,hr⟩ := mass a b hab.le hb
    rw [sq_sqrt (by positivity), show ∀ x : ℝ, (n:ℝ) * x * (G / (n:ℝ)) = x * G by
      intro x; field_simp]
    constructor
    · rw [div_right_comm] at hl
      exact (div_le_iff₀ hG').mp hl
    · rw [← mul_div_assoc, div_right_comm] at hr
      exact ((le_div_iff₀ hG').mp hr).trans (by linarith [Nat.cast_nonneg (α := ℝ) (b-a)])

end OracleCount.GridCone
