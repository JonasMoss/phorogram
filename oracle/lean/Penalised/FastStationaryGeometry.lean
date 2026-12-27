module
public import Penalised.FastShapeSeparation
public import Penalised.FastMarkedBias
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! A fixed fraction of a polynomial bin detects its oscillation. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryGeometry
open Real Set MeasureTheory Filter Topology Polynomial ShapeSeparation
open scoped Classical

local notation "I" => Icc (0:ℝ) 1

theorem modulus (m : ℕ) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2), ∀ Q : ℝ[X], Q.natDegree ≤ m →
      ∀ x ∈ I, ∀ y ∈ I, |x-y| ≤ δ →
      ∀ M > (0:ℝ), (∀ z ∈ I, |Q.eval z| ≤ M) →
        |Q.eval x - Q.eval y| ≤ M/2 := by
  let F := (toContinuousMapOnAlgHom (R := ℝ) I).toLinearMap.comp (degreeLT ℝ (m+1)).subtype
  let V := LinearMap.range F
  let : FiniteDimensional ℝ (degreeLT ℝ (m+1)) :=
    (degreeLTEquiv ℝ (m+1)).symm.finiteDimensional
  let : FiniteDimensional ℝ V := F.finiteDimensional_range
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let A := Metric.closedBall (0:V) 1
  have hc : IsCompact (A ×ˢ (univ : Set I)) :=
    (isCompact_closedBall (0:V) 1).prod isCompact_univ
  have hv : Continuous (fun z : V × I => (z.1 : C(I,ℝ)) z.2) :=
    (continuous_subtypeVal.comp continuous_fst).eval continuous_snd
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hv.continuousOn) (1/2) (by norm_num)
  refine ⟨min (r/2) (1/2),⟨by positivity,min_le_right ..⟩,?_⟩
  intro Q hQ x hx y hy hxy M hM h
  have hmem : Q ∈ degreeLT ℝ (m+1) := mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hQ))
  let f : V := ⟨F ⟨Q,hmem⟩,LinearMap.mem_range_self F _⟩
  let g := M⁻¹ • f
  have hg : g ∈ A := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ((g : C(I,ℝ)).norm_le zero_le_one).mpr
    intro z
    rw [Real.norm_eq_abs]
    change |M⁻¹ * Q.eval (z:ℝ)| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hM),inv_mul_le_iff₀ hM,mul_one]
    exact h z z.property
  have hh := hu (g,⟨x,hx⟩) ⟨hg,mem_univ _⟩ (g,⟨y,hy⟩) ⟨hg,mem_univ _⟩ (by
    simp only [Prod.dist_eq,dist_self,Subtype.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨hr,lt_of_le_of_lt (hxy.trans (min_le_left ..)) (by linarith)⟩)
  change dist (M⁻¹ * Q.eval x) (M⁻¹ * Q.eval y) < 1/2 at hh
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hM),
    inv_mul_lt_iff₀ hM] at hh
  linarith



theorem plateau (P : ℝ[X]) :
    ∃ δ > (0:ℝ), ∀ a b : ℝ, a < b →
    ∃ p q M : ℝ, a ≤ p ∧ q ≤ b ∧ δ*(b-a) ≤ q-p ∧ 0 ≤ M ∧
      (∀ x ∈ Icc a b, |P.eval x| ≤ M) ∧
      (∃ z ∈ Icc a b, M = |P.eval z|) ∧
      ∀ x ∈ Icc p q, M/2 ≤ |P.eval x| := by
  obtain ⟨δ,⟨hd,hd'⟩,hm⟩ := modulus P.natDegree
  refine ⟨δ,hd,?_⟩
  intro a b hab
  let w := b-a
  have hw : 0 < w := sub_pos.mpr hab
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    P.continuous.abs.continuousOn
  let M := |P.eval z|
  let Q := P.comp (C a + C w * X)
  have hQ : Q.natDegree ≤ P.natDegree := by
    have hx : (C a + C w * X).natDegree ≤ 1 :=
      (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left P.natDegree hx)
  have eq (x : ℝ) : Q.eval x = P.eval (a+w*x) := by simp [Q]
  have eq' (x : ℝ) : Q.eval ((x-a)/w) = P.eval x := by
    rw [eq,mul_div_cancel₀ _ hw.ne',add_sub_cancel]
  have sub (x : ℝ) (hx : x ∈ Icc a b) : (x-a)/w ∈ I := by
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
      (div_le_one hw).mpr (by unfold w;linarith [hx.2])⟩
  have hbound (x : ℝ) (hx : x ∈ I) : |Q.eval x| ≤ M := by
    rw [eq]
    apply hmax
    have hx' := mul_le_of_le_one_right hw.le hx.2
    exact ⟨le_add_of_nonneg_right (mul_nonneg hw.le hx.1),by unfold w at hx';linarith⟩
  let p := max a (z-δ*w)
  let q := min b (z+δ*w)
  refine ⟨p,q,M,le_max_left ..,min_le_left ..,?_,abs_nonneg _,fun x hx => hmax hx,
    ⟨z,hz,rfl⟩,?_⟩
  · have hdw := mul_le_mul_of_nonneg_right hd' hw.le
    rw [le_sub_iff_add_le]
    unfold q p w
    unfold w at hdw
    rw [add_max]
    exact max_le (le_min (by linarith) (by linarith [hz.1]))
      (le_min (by linarith [hz.2]) (by linarith [mul_pos hd (sub_pos.mpr hab)]))
  intro x hx
  rcases (abs_nonneg (P.eval z)).eq_or_lt with hzero|hpos
  · unfold M;rw [← hzero,zero_div];exact abs_nonneg _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx.1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hx.2
  have hnear : |(z-a)/w-(x-a)/w| ≤ δ := by
    rw [← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw,abs_le]
    constructor <;> linarith
  have hh := hm Q hQ _ (sub z hz) _ (sub x ⟨h₁,h₃⟩) hnear M hpos hbound
  rw [eq',eq'] at hh
  unfold M at *
  linarith only [hh,abs_sub_abs_le_abs_sub (P.eval z) (P.eval x)]



/-- The slope on an inner interval controls oscillation on the whole bin.
The parameter s may vanish when the polynomial is constant. -/
def Detect (f : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ e, Bias.Inside e → ∃ p q s : ℝ, e.1 ≤ p ∧ q ≤ e.2 ∧
    e.2-e.1 ≤ D*(q-p) ∧ s ∈ Icc (0:ℝ) 1 ∧ Steep f p q s ∧
    ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, |f x-f y| ≤ D*s*|x-y|

variable {f : ℝ → ℝ} {P : ℝ[X]}

theorem lip (h : ∀ x ∈ I, f x = P.eval x) {a b M : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hm : ∀ x ∈ Icc a b, |P.derivative.eval x| ≤ M) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ M*|x-y| := by
  have aux (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hle : y ≤ x) :
      |f x-f y| ≤ M*|x-y| := by
    rcases hle.eq_or_lt with rfl|hlt
    · simp
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hlt P.continuous.continuousOn
      (fun z _ => P.hasDerivAt z)
    have hu := hm z (Icc_subset_Icc hy.1 hx.2 (Ioo_subset_Icc_self hz))
    rw [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hlt).ne')] at hu
    rwa [h x (Icc_subset_Icc ha hb hx),h y (Icc_subset_Icc ha hb hy)]
  intro x hx y hy
  rcases le_total y x with hyx|hxy
  · exact aux x y hx hy hyx
  rw [abs_sub_comm,abs_sub_comm x]
  exact aux y x hy hx hxy

theorem polynomial (h : ∀ x ∈ I, f x = P.eval x) :
    ∃ D > (0:ℝ), MarkedBias.Lip f D ∧ Detect f D := by
  obtain ⟨δ,hδ,hu⟩ := plateau P.derivative
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    P.derivative.continuous.abs.continuousOn
  let D := max δ⁻¹ (2+|P.derivative.eval z|)
  have hD : 2+|P.derivative.eval z| ≤ D := le_max_right ..
  have hd : 2 ≤ D := (le_add_of_nonneg_right (abs_nonneg _)).trans hD
  have hd' : 0 < D := by linarith
  have hbound (x) (hx : x ∈ I) : |P.derivative.eval x| ≤ D :=
    (show |P.derivative.eval x| ≤ |P.derivative.eval z| from hmax hx).trans
      (by linarith only [hD])
  refine ⟨D,hd',lip h le_rfl le_rfl hbound,?_⟩
  intro e he
  obtain ⟨p,q,M,hp,hq,hw,hm,hb,⟨t,ht,heq⟩,hs⟩ := hu e.1 e.2 he.2.1
  have hm' := hbound t (Icc_subset_Icc he.1 he.2.2 ht)
  have hw' := mul_pos hδ (sub_pos.mpr he.2.1)
  refine ⟨p,q,M/D,hp,hq,?_,⟨div_nonneg hm hd'.le,(div_le_one hd').mpr (heq.trans_le hm')⟩,?_,?_⟩
  · have hl : δ⁻¹ ≤ D := le_max_left ..
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (hw'.le.trans hw))
    rwa [← div_eq_inv_mul,le_div_iff₀ hδ,mul_comm]
  · intro x hx
    have ht : x ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_lt (he.1.trans hp) hx.1,lt_of_lt_of_le hx.2 (hq.trans he.2.2)⟩
    refine ⟨P.derivative.eval x,(P.hasDerivAt x).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact h y (Ioo_subset_Icc_self hy)
    have ht' := (div_le_div_of_nonneg_left hm (by norm_num : (0:ℝ)<2) hd).trans
      (hs _ (Ioo_subset_Icc_self hx))
    simpa only [sq_abs] using pow_le_pow_left₀ (div_nonneg hm hd'.le) ht' 2
  rw [mul_div_cancel₀ _ hd'.ne']
  exact lip h he.1 he.2.2 hb

end OracleCount.Penalised.Extreme.Fast.StationaryGeometry
