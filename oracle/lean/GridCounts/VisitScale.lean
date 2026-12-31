module
public import Count.Dyadic
public import GridCounts.ConeSampleNatural
import Mathlib.Tactic

/-! # Dyadic scales for physical windows and cells

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Round the
maximum window mass up and the minimum cell mass down. Both scales
are chosen before the fit. The final dyadic cells have expected
count at least one, uniformly down to the first level of the run test.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Filter OracleCount.Dyadic

theorem visit_scales {n : ℕ} {T m M R w : ℝ}
    (ht : 0 < T) (hm : 0 < m) (hmM : m ≤ M) (hR : 1 ≤ R)
    (hbig : M*R/T ≤ 1/2) (hw : 0 < w) (hwR : w ≤ R) (hc : 2 ≤ (n:ℝ)*(m*w/T)) :
    ∃ d J : ℕ, 1 ≤ d ∧ M*R/T ≤ width d ∧ width (d+J) ≤ m*w/T ∧
      1 ≤ (n:ℝ)*width (d+J) ∧ (2:ℝ)^J ≤ 4*M*R/(m*w) := by
  have hM := hm.trans_le hmM
  have hr := zero_lt_one.trans_le hR
  have hle : m*w/T ≤ M*R/T := by gcongr
  have near (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1/2) :
      ∃ d, width (d+1) < x ∧ x ≤ width d :=
    exists_nat_pow_near_of_lt_one hx (hx'.trans (by norm_num))
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨d,hd,hroot⟩ := near _ (by positivity) hbig
  obtain ⟨e,he,hcell⟩ := near _ (by positivity) (hle.trans hbig)
  have hd1 : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega] at hd
    exact hd.not_ge (by simpa [width] using hbig)
  have hde : d < e+1 := lt_of_not_ge fun h =>
    (he.trans_le (hle.trans hroot)).not_ge (width_anti.antitone h)
  let J := e+1-d
  have hJ : d+J = e+1 := Nat.add_sub_of_le hde.le
  have hsmall : m*w/T ≤ 2*width (d+J) := by rw [hJ,← width_succ]; exact hcell
  refine ⟨d,J,hd1,hroot,hJ.symm ▸ he.le,?_,?_⟩
  · linarith [hc.trans (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n))]
  · have heq : (2:ℝ)^J*width (d+J) = width d := by
      have hp := width_mul J
      push_cast at hp
      rw [Nat.add_comm,width,pow_add,← mul_assoc]
      exact (congrArg (fun z => z * width d) hp).trans (one_mul _)
    apply (le_div_iff₀ (by positivity : 0 < m*w)).mpr
    rw [← div_le_div_iff_of_pos_right ht]
    calc
      _ = (2:ℝ)^J*(m*w/T) := by ring
      _ ≤ (2:ℝ)^J*(2*width (d+J)) := by gcongr
      _ = 2*width d := by rw [mul_left_comm,heq]
      _ ≤ 4*(M*R/T) := by rw [width_succ d]; linarith only [hd]
      _ = 4*M*R/T := by ring

/-- The grid growth hypotheses of Lemma 1 already imply both size
conditions needed for visit_scales. -/
theorem SampleRegime.visit_thresholds {T G : ℕ → ℝ} {m c : ℝ}
    (h : SampleRegime T G) (hm : 0 < m) (hc : 0 < c) (M R : ℝ) :
    ∀ᶠ n in atTop, M*R/T n ≤ 1/2 ∧
      ∀ {w : ℝ}, c*(G n/T n)^(-(2:ℝ)/5) ≤ w → 2 ≤ (n:ℝ)*(m*w/T n) := by
  filter_upwards [h.root,h.size,h.cube,h.fine.eventually_ge_atTop 1,
    h.many.eventually_ge_atTop (2/(m*c)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((2*M*R)^3)]
    with n ht hg hn hL hmany hn'
  constructor
  · have hlarge : 2*M*R ≤ T n :=
      le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht.le (hn'.trans hn.ge)
    exact (div_le_iff₀ ht).mpr (by linarith)
  · intro w hw
    have hp : (G n/T n)^(-1:ℝ) ≤ (G n/T n)^(-(2:ℝ)/5) :=
      rpow_le_rpow_of_exponent_le hL (by norm_num)
    rw [rpow_neg_one,inv_div] at hp
    calc
      2 ≤ (n:ℝ)/G n*(m*c) := (div_le_iff₀ (by positivity : 0 < m*c)).mp hmany
      _ = (n:ℝ)*(m*(c*(T n/G n))/T n) := by field_simp
      _ ≤ _ := by
        have hle := (mul_le_mul_of_nonneg_left hp hc.le).trans hw
        gcongr

end OracleCount.GridCone
