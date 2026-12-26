module
public import Penalised.FastInsert
public import Penalised.FastWindow
public import Penalised.FastSubcritical
import Mathlib.Tactic

/-! Place high-scoring bins at all but a negligible fraction of eligible knots. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {γ M B C L d m V J e δ : ℝ} {w : ℕ → ℝ}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

private theorem shift_cost (hB : 0 ≤ B) (hC : 0 < C) (hm : 0 ≤ m)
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

theorem Dense.placement_errors (hw : Dense w) (hB : 0 ≤ B) (hC : 0 < C)
    (hV : 0 ≤ V) (he : 0 < e) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 < scale n ∧ 1 ≤ Λ n ∧ 4*J/scale n ≤ e ∧
      ∀ m : ℝ, 0 ≤ m → m/scale n ≤ C →
      (scale n)^2*(m*(window w n*(B*(Λ n/scale n+window w n)^2))) ≤ e ∧
      (1+1/(Λ n/scale n)+δ*m)/scale n*V ≤ e+δ*C*V := by
  have hd := hw.scales.count_top
  have hl := hw.gap_top
  have hh := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hd
  have hh' := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl
  have ht := (hh.add hh').mul_const V
  rw [zero_add,zero_mul] at ht
  filter_upwards [hd.eventually (eventually_gt_atTop 0),hl.eventually (eventually_ge_atTop 1),
    ((tendsto_const_nhds (x := 4*J)).div_atTop hd).eventually (gt_mem_nhds he),
    ((tendsto_const_nhds (x := 4*C*B)).div_atTop hl).eventually (gt_mem_nhds he),
    ht.eventually (gt_mem_nhds he)] with n hd' hl' hj hb hv
  refine ⟨hd',hl',hj.le,fun m hm hc => ⟨(shift_cost hB hC hm hd' hl' hc).trans hb.le,?_⟩⟩
  have hpos := zero_lt_one.trans_le hl'
  calc
    _ = (1/scale n+1/Λ n)*V + δ*(m/scale n)*V := by field_simp
    _ ≤ _ := add_le_add hv.le (by gcongr)

theorem Model.hits (h : Model f g γ M) (hw : Dense w) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    {K : ℕ → Finset ℝ} (hk : ∀ᶠ n in atTop, ∀ t ∈ K n, 0 ≤ t ∧ t + window w n ≤ 1) :
    letI := h.dens.prob
    ∀ᶠ z in probFilter μ, Hits (densLaw f) (K z.1) (w z.1) (window w z.1)
      ((1-6*δ)*Λ z.1) δ z.2 := by
  have := h.dens.prob
  have ht := ((missRate_zero hd).comp hw.gap_top).div_const δ
  rw [zero_div] at ht
  change Tendsto (fun n => (μ n).real {X | ¬ Hits (densLaw f) (K n) (w n) (window w n)
    ((1-6*δ)*Λ n) δ X}) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hk,hw.many_hits h.dens h.means h.a_pos h.A_pos hd hd' hd] with n hK hn
  exact hn _ hK

end OracleCount.Penalised.Extreme.Fast
