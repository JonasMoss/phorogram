module
public import Penalised.FastSubMean
public import Penalised.FastOptimum
import Mathlib.Tactic

/-! Deterministic long-bin base for the subcritical short-bin competitor. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {γ M q : ℝ} {w b : ℕ → ℝ}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w


theorem Margin.small (hb : Margin w b) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, A*err n ≤ c*b n := by
  filter_upwards [hb.pos,hb.dominates.bound (show 0 < c/(|A|+1) by positivity)] with n hn he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n),abs_of_pos hn,
    div_mul_eq_mul_div] at he
  have hh := (le_div_iff₀ (by positivity : 0 < |A|+1)).mp he
  linarith only [hh,mul_le_mul_of_nonneg_right (le_abs_self A) (draft_nn w n),draft_nn w n]

theorem Margin.small_gap (hb : Margin w b) (hw : Dense w) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, A/Λ n ≤ c*b n := by
  filter_upwards [hb.pos,((Bias.little hw A).trans hb.dominates).bound hc] with n hn he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hn] at he
  exact (le_abs_self _).trans he

theorem Model.moving_base (h : Model f g γ M) (hw : Dense w) (hb : Margin w b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∃ P, Valid (splitAt (scale n) (Λ n)) P ∧ (P.card:ℝ)/scale n ≤ C ∧
        sizeTerm γ f (scale n) P ≤ C ∧
        Bias.scaledBias f γ (scale n) P + (2*(1-b n)-1)*tally γ f (scale n) P ≤
          3*target M/2-2*b n*target M+2*err n := by
  have hm := h.positive
  have hv := h.v_pos
  have ht : (0:ℝ) < 1 := one_pos
  obtain ⟨u,B,P,k,hP⟩ := h.layout
  let c := target M / M
  have hc : 0 < c := div_pos (Price.root_pos (by positivity) ht) hm
  obtain ⟨η,hη,hu⟩ := Bias.matching hw h.regular h.power h.V_nn hP hc le_rfl h.mass hm.le
  refine ⟨max ((1+c*M)/h.v) (3+c*M+M/(12*c^2)),by positivity,?_⟩
  filter_upwards [hu,hη.bound one_pos,hb.pos,
    hw.draft_zero.eventually (ge_mem_nhds one_pos),
    hb.zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n hu he hw' hr hr' hl hd
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n)] at he
  obtain ⟨D,hD,hs,h1,h2⟩ := hu c ⟨le_rfl,le_rfl⟩
  have htally : tally γ f (scale n) D = Bias.priceCount f γ (Λ n) (scale n) D := by
    rw [tally_eq f γ (Λ n),shortCount,hs]
    simp [total]
  have hle := (le_abs_self _).trans he
  have hQ := (abs_le.mp (h1.trans hle)).2
  rw [← htally] at hQ
  have hB := (abs_le.mp (h2.trans hle)).2
  refine ⟨D,⟨hD.1,?_⟩,le_max_of_le_left ?_,le_max_of_le_right ?_,?_⟩
  · intro e he
    by_contra! hh
    have : e ∈ shorts D (splitAt (scale n) (Λ n)) := Finset.mem_filter.mpr ⟨he,hh.le⟩
    simp [hs] at this
  · have hd' := (measures h.dens.cont hv h.weights hd hD.1 (fun _ : Fin n => 0) hl).2.1
    exact (le_div_iff₀ hv).mpr (hd'.trans (by linarith only [hQ,hr]))
  · unfold sizeTerm
    linarith only [hQ,hB,hr]
  have hopt : M/(12*c^2)+c*M = 3*target M/2 := by
    have ha : 0 < M^3/12 := by positivity
    have he := Price.root_cube ha ht
    have hr := Price.root_pos ha ht
    unfold c target
    field_simp at he ⊢
    linarith only [he]
  have hcM : c*M = target M := div_mul_cancel₀ _ hm.ne'
  rw [hcM] at hopt hQ
  have hp : 0 < 2*(1-b n)-1 := by linarith
  linarith only [hopt,hB,mul_le_mul_of_nonneg_left hQ hp.le,mul_nonneg hw'.le (draft_nn w n)]

variable {B C L d m V J c : ℝ}

private theorem moving_shift (hB : 0 ≤ B) (hC : 0 < C) (hm : 0 ≤ m)
    (hd : 0 < d) (hL : 1 ≤ L) (hc : m/d ≤ C) :
    d^2*(m*(1/(d*L^7)*(B*(L/d+1/(d*L^7))^2))) ≤ 4*C*B/L := by
  have hl := zero_lt_one.trans_le hL
  have h1 : 1/(d*L^7) ≤ L/d := by
    rw [div_le_div_iff₀ (by positivity) hd]
    rw [one_mul]
    exact le_trans (le_mul_of_one_le_right hd.le (one_le_pow₀ hL))
      (le_mul_of_one_le_left (by positivity) hL)
  have h2 : L/d+1/(d*L^7) ≤ 2*L/d := by rw [mul_div_assoc]; linarith
  calc
    _ ≤ d^2*(m*(1/(d*L^7)*(B*(2*L/d)^2))) := by gcongr
    _ = 4*(m/d)*B/L^5 := by field_simp; ring
    _ ≤ 4*C*B/L := by
      have h5 : L ≤ L^5 := le_self_pow₀ hL (by decide)
      gcongr

theorem Margin.moving_errors (hb : Margin w b) (hw : Dense w) (hB : 0 ≤ B) (hC : 0 < C)
    (hV : 0 ≤ V) (hJ : 0 ≤ J) (hc : 0 < c) :
    ∀ᶠ n in atTop, 0 < scale n ∧ 1 ≤ Λ n ∧ 4*J/scale n ≤ c*b n ∧
      ∀ m : ℝ, 0 ≤ m → m/scale n ≤ C →
      (scale n)^2*(m*(window w n*(B*(Λ n/scale n+window w n)^2))) ≤ c*b n ∧
      (1+1/(Λ n/scale n)+c*b n*m)/scale n*V ≤ c*b n+c*b n*C*V := by
  filter_upwards [hw.gap_top.eventually (eventually_ge_atTop 1),hw.count_large,hb.pos,
    hb.small_gap hw (4*J) hc,hb.small_gap hw (4*C*B) hc,hb.small_gap hw (2*V) hc]
      with n hl hs hn hj ht hv
  have hp := zero_lt_one.trans_le hl
  have hd := hp.trans_le hs
  refine ⟨hd,hl,le_trans (div_le_div_of_nonneg_left (by positivity) hp hs) hj,
    fun m hm hm' => ⟨(moving_shift hB hC hm hd hl hm').trans ht,?_⟩⟩
  have hv' : (1/scale n+1/Λ n)*V ≤ c*b n := by
    have hh := div_le_div_of_nonneg_left zero_le_one hp hs
    rw [mul_div_right_comm] at hv
    exact le_trans (mul_le_mul_of_nonneg_right (by simp only [div_eq_mul_inv] at hh ⊢; linarith : 1/scale n+1/Λ n ≤ 2/Λ n) hV) hv
  calc
    _ = (1/scale n+1/Λ n)*V + c*b n*(m/scale n)*V := by field_simp
    _ ≤ _ := add_le_add hv' (by gcongr)

/-- Arbitrarily close comparison partitions, with uniformly bounded bias and count.
The partition may depend on the data and the requested precision. -/
def MovingMatch (f : ℝ → ℝ) (γ : ℝ) (w b : ℕ → ℝ) (M : ℝ)
    (l : Filter (Σ n : ℕ, Fin n → ℝ)) :=
  ∃ W : ℝ, 0 < W ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l,
    ∃ P, Valid (w z.1) P ∧ sizeTerm γ f (countScale (Fast.gap w) z.1) P ≤ W ∧
      proxy γ (1-b z.1) f z.2 (countScale (Fast.gap w) z.1) (Fast.gap w z.1) P ≤ 3*target M/2-2*b z.1*target M+ε*b z.1

end OracleCount.Penalised.Extreme.Fast
