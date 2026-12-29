module
public import GridCounts.JumpWindow
public import GridCounts.JumpNear
import Mathlib.Tactic

/-! # A zero-price formulation of (J)

For oracle/notes/ratio-one-general.md §1. A large count difference
between two signed-price optima gives two near minimizers at price
zero, except on a uniformly small tail event. In the other direction
two such near minimizers force a gap between the signed-price counts.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


def NearNoJump : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ u : ℝ in 𝓝[>] 0,
    lineLaw.real (nearGap ⌈R/u⌉₊ u (δ*R*u) (ε*R*(1/u)^((1:ℝ)/5))) ≤ ε

theorem linePrice_window {u : ℝ} (hu : 0 < u) (h R t : ℝ) :
    linePrice u h * (t*R*(1/u)^((1:ℝ)/5)) = (h*t)*R*u := by
  have hs : (u^3)^((2:ℝ)/5) * (1/u)^((1:ℝ)/5) = u := by
    rw [← rpow_natCast_mul hu.le,one_div,inv_rpow hu.le,← rpow_neg hu.le,← rpow_add hu]
    norm_num
  unfold linePrice
  calc
    _ = (h*t)*R*((u^3)^((2:ℝ)/5) * (1/u)^((1:ℝ)/5)) := by ring
    _ = _ := by rw [hs]

theorem WindowNoJump.near (hw : WindowNoJump) : NearNoJump := by
  intro ε hε
  filter_upwards [hw (ε/2) (half_pos hε),eventually_ge_atTop (1:ℝ)] with R hw hR
  obtain ⟨h,hp,hh⟩ := (hw.and self_mem_nhdsWithin).exists
  change 0 < h at hh
  filter_upwards [Ioo_mem_nhdsGT (show 0 < h*ε/4 by positivity)] with δ hδ
  filter_upwards [hp,Ioo_mem_nhdsGT one_pos] with u hp hu
  obtain ⟨hk,_⟩ := jump_window_length hR hu.1 hu.2.le
  refine (measureReal_mono ?_).trans (hp.trans (half_le_self hε.le))
  intro p hmem
  have hgap := lineBinsGap_of_nearGap hk hu.1 hh hmem
  rw [linePrice_window hu.1] at hgap
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ linePrice u h from
    mul_nonneg hh.le (rpow_nonneg (pow_nonneg hu.1.le _) _))
  rw [linePrice_window hu.1]
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδ.2.le (zero_le_one.trans hR)) hu.1.le
  linarith only [hgap,hb]

/-- Tightness of the scaled count difference uniformly over signed
prices of absolute value at most one and natural lengths at least one. -/
theorem lineBinsGap_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ R : ℝ, 1 ≤ R →
      lineLaw.real {p | K*R*(1/u)^((1:ℝ)/5) < lineBinsGap ⌈R/u⌉₊ u h p} ≤ ε := by
  obtain ⟨C,hC,hc⟩ := lineBinsGap_control
  let K := (1+C)/ε
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hc,Ioo_mem_nhdsGT one_pos] with u hc hu h hh hh' R hR
  obtain ⟨hk,_,hku⟩ := jump_window_length hR hu.1 hu.2.le
  have hm := hc h ((abs_of_pos hh).le.trans hh') R hR _ hk hku 1 one_pos measureReal_le_one
  have hR' := zero_lt_one.trans_le hR
  have he : K * R = ε * (K * R / ε) := by field_simp
  rw [he]
  refine lineBinsGap_markov hk hu.1 hh (by positivity) hε (hm.trans_eq ?_)
  rw [← he,sqrt_one]
  unfold K
  field_simp

/-- One positive tolerance for each of arbitrarily large lengths is
enough. The tolerance may depend on both ε and R. -/
theorem noJump_of_near (hn : ∀ ε : ℝ, 0 < ε → ∃ᶠ R : ℝ in atTop, ∃ δ > (0:ℝ),
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      lineLaw.real (nearGap ⌈R/u⌉₊ u (δ*R*u) (ε*R*(1/u)^((1:ℝ)/5))) ≤ ε) : NoJump := by
  apply noJump_of_window
  intro ε hε
  obtain ⟨K,hK,ht⟩ := lineBinsGap_tail (half_pos hε)
  refine ((hn (ε/2) (half_pos hε)).and_eventually (eventually_ge_atTop (1:ℝ))).mono ?_
  rintro R ⟨⟨δ,hδ,hp⟩,hR⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hδ hK))] with h hh
  filter_upwards [hp,ht,Ioo_mem_nhdsGT one_pos] with u hp ht hu
  obtain ⟨hk,_⟩ := jump_window_length hR hu.1 hu.2.le
  obtain ⟨hh',hhK⟩ := lt_min_iff.mp hh.2
  have htail := ht h hh.1 hh'.le R hR
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hp htail).trans_eq (add_halves ε)))
  intro p hgap
  rcases le_or_gt (lineBinsGap ⌈R/u⌉₊ u h p) (K*R*(1/u)^((1:ℝ)/5)) with hlow|hhigh
  · left
    refine nearGap_of_lineBinsGap hk hu.1 hh.1 (lt_of_le_of_lt ?_ hgap) ?_
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (half_le_self hε.le) (zero_le_one.trans hR))
        (rpow_nonneg (one_div_nonneg.mpr hu.1.le) _)
    have hprice : 0 ≤ linePrice u h :=
      mul_nonneg hh.1.le (rpow_nonneg (pow_nonneg hu.1.le _) _)
    refine (mul_le_mul_of_nonneg_left hlow hprice).trans ?_
    rw [linePrice_window hu.1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hK).mp hhK).le (zero_le_one.trans hR)) hu.1.le
  exact Or.inr hhigh

theorem NearNoJump.window (hn : NearNoJump) : WindowNoJump := by
  apply NoJump.window
  apply noJump_of_near
  intro ε hε
  refine ((hn ε hε).mono ?_).frequently
  intro R hR
  obtain ⟨δ,hp,hδ⟩ := (hR.and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ,hp⟩

theorem noJump_iff_near : NoJump ↔ NearNoJump :=
  noJump_iff_window.trans ⟨WindowNoJump.near,NearNoJump.window⟩

end OracleCount.GridCone
