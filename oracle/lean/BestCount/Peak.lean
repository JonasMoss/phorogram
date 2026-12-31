module
public import DropCuts.Site
import Mathlib.Tactic

/-! The largest noise over the bins of one cell, with a sharp exponential moment. The tail comes from the
exact limit for the scan. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts
open Penalised.Extreme.Fast.WienerClock (look law avg)
open Penalised.Extreme.Fast.ScanCompact (signed signed_meas positive_scan)

variable {W V : Path} {γ : ℝ}

theorem signed_upper : ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
    wiener.real (signed 1 2 u) ≤ C*((1+u)^3*Real.exp (-(u^2/2))) := by
  have h := positive_scan (M := 2) (by norm_num)
  have h1 := h.eventually_lt_const (show (2^2*(1-1/2)/4 : ℝ) < 1 by norm_num)
  obtain ⟨w0,h2⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and h1)
  refine ⟨max 1 (Real.exp (w0^2/2)),by positivity,fun w hw => ?_⟩
  have hpos : 0 ≤ (1+w)^3*Real.exp (-(w^2/2)) := by positivity
  rcases le_total w0 w with hw0|hw0
  · obtain ⟨h3,h4⟩ := h2 w hw0
    have hp : 0 < (√(2*Real.pi))⁻¹*Real.exp (-(w^2/2))*w^3 := by positivity
    have e : Penalised.Extreme.Fast.ScanCompact.scale w = (√(2*Real.pi))⁻¹*Real.exp (-(w^2/2))*w^3 := by
      have : w ≠ 0 := by positivity
      simp only [Penalised.Extreme.Fast.ScanCompact.scale,Penalised.Extreme.Fast.ScanCover.prefactor]
      rw [show -(w^2)/2 = -(w^2/2) by ring]
      field_simp
    rw [e,div_lt_one hp] at h4
    have h5 : (√(2*Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
    calc wiener.real (signed 1 2 w) ≤ (√(2*Real.pi))⁻¹*Real.exp (-(w^2/2))*w^3 := h4.le
      _ ≤ 1*Real.exp (-(w^2/2))*(1+w)^3 := by gcongr; linarith
      _ = 1*((1+w)^3*Real.exp (-(w^2/2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · refine measureReal_le_one.trans ?_
    calc (1:ℝ) = Real.exp (w0^2/2)*(1^3*Real.exp (-(w0^2/2))) := by rw [one_pow,one_mul,← Real.exp_add]; simp
      _ ≤ Real.exp (w0^2/2)*((1+w)^3*Real.exp (-(w^2/2))) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos

abbrev Box := Icc (0:ℝ) 1 × Icc (1:ℝ) 2

instance : Nonempty Box := ⟨⟨⟨0,by simp⟩,⟨1,by simp⟩⟩⟩

/-- The largest (ΔV)²/δ over starts in [0,1] and lengths δ in [1,2]. -/
def peak (V : Path) : ℝ := ⨆ z : Box, (V (z.1+z.2)-V z.1)^2/z.2

theorem box_cont (V : Path) : Continuous fun z : Box => (V (z.1+z.2)-V z.1)^2/(z.2:ℝ) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
  have := z.2.2.1; positivity

theorem box_bdd (V : Path) : BddAbove (range fun z : Box => (V (z.1+z.2)-V z.1)^2/(z.2:ℝ)) :=
  (isCompact_range (box_cont V)).bddAbove

theorem le_peak (V : Path) {s δ : ℝ} (h1 : s ∈ Icc (0:ℝ) 1) (h2 : δ ∈ Icc (1:ℝ) 2) : (V (s+δ)-V s)^2/δ ≤ peak V :=
  le_ciSup (box_bdd V) (⟨⟨s,h1⟩,⟨δ,h2⟩⟩ : Box)

theorem peak_nonneg (V : Path) : 0 ≤ peak V :=
  le_trans (by positivity) (le_peak V (s := 0) (δ := 1) (by simp) (by simp))

theorem peak_measurable : Measurable peak := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_ciSup (fun V => box_bdd V) fun z => Continuous.lowerSemicontinuous ?_
  fun_prop

theorem peak_tail : ∃ C > 0, ∀ u : ℝ, 0 ≤ u → wiener.real {V | u < peak V} ≤ C*((1+√u)^3*Real.exp (-(u/2))) := by
  obtain ⟨C,hC,h⟩ := signed_upper
  refine ⟨2*C,by positivity,fun u hu => ?_⟩
  have hs : {V | u < peak V} ⊆ signed 1 2 √u ∪ signed (-1) 2 √u := by
    intro V hV
    obtain ⟨⟨⟨s,h1⟩,⟨δ,h2⟩⟩,h3⟩ := exists_lt_of_lt_ciSup (show u < ⨆ z : Box, (V (z.1+z.2)-V z.1)^2/z.2 from hV)
    simp only at h3
    have hδ : 0 < δ := by linarith [h2.1]
    rw [lt_div_iff₀ hδ] at h3
    have h4 : √u*√δ < |V (s+δ)-V s| := by
      rw [← Real.sqrt_mul hu,← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by positivity) h3
    rcases lt_abs.mp h4 with h5|h5
    · exact .inl ⟨s,δ,h1.1,by linarith [h1.2],h2.1,h2.2,by linarith⟩
    · exact .inr ⟨s,δ,h1.1,by linarith [h1.2],h2.1,h2.2,by linarith⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  rw [signed_sigma (.inr rfl)]
  have := h √u (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hu] at this
  linarith

/-- The exponential moment of every order below 1/2 is finite. -/
theorem peak_exp (h0 : 0 < γ) (h1 : γ < 1) : Integrable (fun V => Real.exp (γ*peak V/2)) wiener := by
  obtain ⟨C,hC,ht⟩ := peak_tail
  have hm : Measurable fun V => Real.exp (γ*peak V/2) :=
    Real.measurable_exp.comp ((peak_measurable.const_mul γ).div_const 2)
  let a (n : ℕ) : ℝ := Real.exp (γ*(n+1)/2)
  let E (n : ℕ) : Set Path := {V | (n:ℝ) < peak V}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const peak_measurable
  have pt (V : Path) : ENNReal.ofReal (Real.exp (γ*peak V/2)) ≤
      1+∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (a n)) V := by
    rcases (peak_nonneg V).eq_or_lt with h|h
    · rw [← h]; simp
    · set n := ⌈peak V⌉₊-1
      have hc : 0 < ⌈peak V⌉₊ := Nat.ceil_pos.mpr h
      have hn : ((n:ℕ):ℝ)+1 = ⌈peak V⌉₊ := by exact_mod_cast (show n+1 = ⌈peak V⌉₊ by omega)
      have h2 : peak V ≤ n+1 := by rw [hn]; exact Nat.le_ceil _
      have h3 : V ∈ E n := by
        have := Nat.ceil_lt_add_one h.le
        change (n:ℝ) < peak V; linarith
      calc ENNReal.ofReal (Real.exp (γ*peak V/2)) ≤ (E n).indicator (fun _ => ENNReal.ofReal (a n)) V := by
            rw [indicator_of_mem h3]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
        _ ≤ ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (a n)) V := le_tsum (fun n : ℕ => (E n).indicator (fun _ => ENNReal.ofReal (a n)) V) n
        _ ≤ _ := le_add_self
  set r := Real.exp (-((1-γ)/2))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let b (n : ℕ) : ℝ := Real.exp (γ/2)*C*8*(((n:ℝ)+1)^3*r^n)
  have hb : Summable b := by
    have s (i : ℕ) := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) i (r := r)
      (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hr)
    refine Summable.mul_left _ ((((s 3).add ((s 2).mul_left 3)).add ((s 1).mul_left 3)).add (s 0) |>.congr fun k => ?_)
    ring
  have hab (n : ℕ) : a n*wiener.real (E n) ≤ b n := by
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    have hs : √(n:ℝ) ≤ n+1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    calc a n*wiener.real (E n) ≤ a n*(C*((1+√(n:ℝ))^3*Real.exp (-(n/2)))) := by gcongr; exact ht n hn
      _ ≤ a n*(C*((2*((n:ℝ)+1))^3*Real.exp (-(n/2)))) := by gcongr; linarith
      _ = C*8*((n:ℝ)+1)^3*(a n*Real.exp (-(n/2))) := by ring
      _ = C*8*((n:ℝ)+1)^3*(Real.exp (γ/2)*r^n) := by
          simp only [a,r]; rw [← Real.exp_add,← Real.exp_natCast_mul,← Real.exp_add]; congr 2; ring
      _ = b n := by simp only [b]; ring
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun V => (Real.exp_pos _).le)]
  refine lt_of_le_of_lt (lintegral_mono pt) ?_
  rw [lintegral_add_left measurable_const,lintegral_tsum fun n => (measurable_const.indicator (hE n)).aemeasurable]
  simp only [lintegral_indicator_const (hE _),lintegral_const,measure_univ,mul_one]
  refine ENNReal.add_lt_top.mpr ⟨by simp,lt_of_le_of_lt (tsum_le_tsum fun n => ?_) hb.tsum_ofReal_lt_top⟩
  rw [← ofReal_measureReal,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (hab n)

end OracleCount.BestCount
