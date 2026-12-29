module
public import GridCounts.StableMicro
public import GridCounts.StableFarCriterion
public import GridCounts.JumpMono
import Mathlib.Tactic

/-! # No count jump at prices of order little-o of the inverse count scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A near-optimal window with excess g/t⁶ permits h proportional to
1/t, with a coefficient depending on the tolerance. Apply the
block law and the witness lemma on one fixed natural length range.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem price_micro_scale {θ : ℝ} (hθ : 0 < θ) :
    θ^((1:ℝ)/15)*(1/θ^((1:ℝ)/3))^((1:ℝ)/5) = 1 := by
  rw [one_div (θ^((1:ℝ)/3)),inv_rpow (by positivity),← rpow_mul hθ.le,show (1:ℝ)/3*(1/5) = 1/15 by norm_num,
    mul_inv_cancel₀ (by positivity)]

theorem jump_micro {v : ℝ} (hv : 0 < v) :
    ∃ c > (0:ℝ), ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (0:ℝ) (c*θ^((1:ℝ)/15)),
      θ^(-(4:ℝ)/15)*(latticePsi θ (-h) - latticePsi θ h) ∈ Icc 0 v := by
  let ε := v/2
  have hε : 0 < ε := half_pos hv
  obtain ⟨B,hB,hb⟩ := latticePsi_bounded
  obtain ⟨m,hlln,hm⟩ := ((jump_lln_gap (half_pos hε)).and (eventually_gt_atTop 0)).exists
  let R := (m:ℝ)*(2*m)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  have hpR : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨g,hg,hmicro⟩ := stable_micro hR hε (show (0:ℝ) < 1/2 by norm_num)
  let c := g/((B+ε)*R)
  have hc : 0 < c := by unfold c; positivity
  have hr : Tendsto (fun θ : ℝ => θ^((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  have hlim : Tendsto (fun θ : ℝ => c*θ^((1:ℝ)/15)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero
        (by norm_num : 0 < (1:ℝ)/15)).const_mul c
  refine ⟨c,hc,?_⟩
  filter_upwards [hr.eventually hmicro,hr.eventually hlln,hr.eventually (Ioo_mem_nhdsGT one_pos),
    hb,latticePsi_regular,hlim.eventually (ge_mem_nhds one_pos),self_mem_nhdsWithin]
    with θ hmicro hlln hu hb hreg hsmall hθ h hh
  change 0 < θ at hθ
  let u := θ^((1:ℝ)/3)
  let t := (1/u)^((1:ℝ)/5)
  have hu' : 0 < u := hu.1
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu' (show t = _ from rfl)).1
  have hh₀ := hh.1
  have hh₁ : h ≤ 1 := hh.2.trans hsmall
  have habs : |h| ≤ 1 := (abs_of_nonneg hh₀).le.trans hh₁
  have ha := hreg.1 (show -h ∈ Icc (-1) 1 by constructor <;> linarith)
    (show h ∈ Icc (-1) 1 by constructor <;> linarith) (neg_le_self hh₀)
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ha),?_⟩
  rcases hh₀.eq_or_lt with rfl|hhp
  · simpa using hv.le
  obtain ⟨k,hk,hl,hmL,hL⟩ := stable_block_window hm hu.1 hu.2.le
  let L := ((m*k:ℕ):ℝ)*u
  have hLp : 0 < L := (Nat.cast_pos.mpr hm).trans_le hmL
  let μ := θ^(-(4:ℝ)/15)*(latticePsi θ (-h) - latticePsi θ h)
  have hμ : μ ≤ B := by
    unfold μ
    rw [mul_sub]
    exact (sub_le_self _ (mul_nonneg (rpow_pos_of_pos hθ _).le
      (show 0 ≤ latticePsi θ h from measureReal_nonneg))).trans (hb (-h) (by rwa [abs_neg]))
  let δ := g/(L*t)
  have hp : h*(μ+ε) ≤ δ := by
    have hht : h*t ≤ c := (mul_le_mul_of_nonneg_right hh.2 ht.le).trans_eq (by
      rw [mul_assoc,show θ^((1:ℝ)/15)*t = 1 from price_micro_scale hθ,mul_one])
    refine (mul_le_mul_of_nonneg_left (add_le_add_left hμ ε) hhp.le).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < L*t)).mpr
    calc
      _ = h*t*((B+ε)*L) := by ring
      _ ≤ c*((B+ε)*R) := by gcongr
      _ = g := div_mul_cancel₀ _ (by positivity)
  have hs := hmicro _ (Nat.mul_pos hm hk) (hm'.trans hmL) hL
  have hcost : δ*L*u = g/t^6 := by
    unfold δ
    rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
    field_simp
  have he := hlln h habs k hl
  dsimp only at he
  rw [show (θ^((1:ℝ)/3))^3 = θ by rw [← rpow_mul_natCast hθ.le]; norm_num] at he
  refine (jump_witness (q:=1/2) hu' (Nat.mul_pos hm hk) hhp hε hp ?_ ?_).trans_eq
    (by unfold ε; ring)
  · rw [hcost,show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact hs
  · exact he.trans_eq (by unfold u; ring)

theorem jump_micro_limit {ι : Type*} {l : Filter ι} {θ h : ι → ℝ}
    (ht : Tendsto θ l (𝓝[>] 0)) (hh : ∀ᶠ i in l, 0 ≤ h i)
    (hr : Tendsto (fun i => h i / (θ i)^((1:ℝ)/15)) l (𝓝 0)) :
    Tendsto (fun i => (θ i)^(-(4:ℝ)/15)*(latticePsi (θ i) (-h i) - latticePsi (θ i) (h i)))
      l (𝓝 0) := by
  have h {v : ℝ} (hv : 0 < v) : ∀ᶠ i in l,
      (θ i)^(-(4:ℝ)/15)*(latticePsi (θ i) (-h i) - latticePsi (θ i) (h i)) ∈ Icc 0 v := by
    obtain ⟨c,hc,hm⟩ := jump_micro hv
    filter_upwards [ht.eventually hm,hh,ht.eventually self_mem_nhdsWithin,
      hr.eventually (ge_mem_nhds hc)] with i hm hi ht hr
    change 0 < θ i at ht
    exact hm _ ⟨hi,(div_le_iff₀ (by positivity)).mp hr⟩
  exact tendsto_order.mpr ⟨fun _ ha => (h one_pos).mono fun _ hi => ha.trans_le hi.1,
    fun _ hb => (h (half_pos hb)).mono fun _ hi => hi.2.trans_lt (half_lt_self hb)⟩

end OracleCount.GridCone
