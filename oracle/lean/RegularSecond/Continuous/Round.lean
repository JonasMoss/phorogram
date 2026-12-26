module

public import RegularSecond.Continuous.Bias
public import RegularSecond.Continuous.Near
public import RegularSecond.Continuous.Far
public import RegularSecond.Continuous.ListFar
public import RegularSecond.Select.Likely

/-! # The fine mesh loses little against the continuum

Section 6.2 of `regular-exact-line.md`. The far contributions on the
two grids need opposite one-sided bounds. Only the second grid is
restricted to the finite search. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineFormula

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {B : Set (ℝ × ℝ)} {θ : ℝ} {n : ℕ}

private theorem small7 {η : ℝ} (hη : 0 < η) (θ : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(7/8):ℝ) ≤
      η * ((n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1)) := by
  filter_upwards [eventually_ge_atTop 1,eventually_log_ge 1,
    eventually_log_le 1 (by norm_num : (0:ℝ) < 1/24) hη] with n hn hl ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [rpow_one] at ht
  have hr : Far.factor θ (log n) ≤ log n := by
    unfold Far.factor
    split
    · exact sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    · exact hl
  change (n:ℝ)^(-(7/8):ℝ) ≤ η * ((n:ℝ)^(-(5/6):ℝ) / Far.factor θ (log n))
  rw [← mul_div_assoc,le_div_iff₀ (Far.factor_pos θ hl)]
  calc _ ≤ (n:ℝ)^(-(7/8):ℝ) * (η*(n:ℝ)^(1/24:ℝ)) :=
        mul_le_mul_of_nonneg_left (hr.trans ht) (by positivity)
    _ = _ := by rw [mul_left_comm,← rpow_add hn']; norm_num

private theorem variance_move (hn : 0 < n) {G H : ℝ × ℝ} (ha : adjacent n G H) :
    1/(n*H.1) - 1/(n*G.1) ≤ (n:ℝ)^(-(7/8):ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  calc _ = (1/H.1 - 1/G.1)/n := by ring
    _ ≤ (1/(n:ℝ)^2)/n := div_le_div_of_nonneg_right (by linarith [abs_le.mp ha.1]) hn0.le
    _ = (n:ℝ)^(-(3:ℝ)) := by rw [rpow_neg hn0.le,rpow_ofNat]; field_simp
    _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- Lift any vanishing outer-measure bound to a likely complement. -/
private theorem high_prob {E : ∀ n : ℕ, Set (Fin n → ℝ)}
    (he : Tendsto (fun n => sampleLaw f n (E n)) atTop (𝓝 0)) :
    Likely f fun n X => X ∉ E n := by
  simpa [Likely] using he

theorem mesh_far_probability (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    (hB : Mesh.continuousFamily Ω B) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      sampleLaw f n {X | ∃ G ∈ mesh B n, κ/(n:ℝ)^(1/3:ℝ) ≤ G.1 ∧ G.1 ≤ 1 ∧
        1/(n*G.1) - noise f G.1 G.2 X <
          (∑ i ∈ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊, ∫ x in piece i, dens f G.1 G.2 X x) -
          η * ((n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1))})
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(-(1:ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop one_pos).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [mesh_list hB,list_far hΩ hf hθ hm hκ hη
    (by norm_num : (0:ℝ) ≤ 6) one_pos] with n ⟨T,hT,hc⟩ hn
  rw [← hT]
  refine hn T ?_
  rw [rpow_ofNat]
  exact_mod_cast hc

/-- Uniform loss comparison with the fine mesh, section 6.2. -/
theorem round_close (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hs : HalfSmooth Ω v)
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    (hB : Mesh.continuousFamily Ω B) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    Likely f fun n X => ∀ G ∈ B, ∀ H ∈ mesh B n, adjacent n G H →
      G.2/G.1 ∈ Ico (0:ℝ) 1 →
      κ / (n:ℝ)^(1/3:ℝ) ≤ G.1 → G.1 ≤ 1/κ / (n:ℝ)^(1/3:ℝ) →
      κ / (n:ℝ)^(1/3:ℝ) ≤ H.1 → H.1 ≤ 1/κ / (n:ℝ)^(1/3:ℝ) →
      loss f H.1 H.2 X ≤ loss f G.1 G.2 X +
        η * ((n:ℝ)^(-(5/6):ℝ)/(if θ = 2 then √(log n) else 1)) := by
  have ht : 0 < η/5 := by positivity
  have h1 := high_prob (near_probability hΩ hf hB hκ)
  have h2 := high_prob (far_probability hΩ hf hθ hm hκ ht)
  have h3 := high_prob (mesh_far_probability hΩ hf hθ hm hB hκ ht)
  refine ((h1.and h2).and h3).mono ?_
  filter_upwards [bias_round hΩ hf hs hθ hm hκ ht,small7 ht θ,eventually_ge_atTop 1,
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop (1/κ)]
    with n hb hn hn' hu X ⟨⟨hnear,hfar⟩,hmesh⟩ G hG H hH ha hphase hgl hgu hhl hhu
  have hgf := fits_of_mem hB.mem hG
  have hhf := fits_of_mem hB.mem (sub B n hH)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hph : H.2/H.1 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨j,k,_,hk,_,hk'⟩ := hH.1.2
    rw [hk']
    exact ⟨by positivity,(div_le_one (by positivity)).mpr hk.le⟩
  have hu' : 1/κ / (n:ℝ)^(1/3:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hu
  have hcentral := le_of_not_gt (fun h => hnear ⟨G,H,hH,ha,hgl,hgu,h⟩)
  have hleft := le_of_not_gt (fun h => hfar ⟨G.1,G.2,hgl,hgu.trans hu',h⟩)
  have hright := le_of_not_gt (fun h => hmesh ⟨H,hH,hhl,hhu.trans hu',h⟩)
  have hdet := (abs_le.mp (hb G H hgf hhf ⟨hphase.1,hphase.2.le⟩ hph
    ⟨hgl,hgu⟩ ⟨hhl,hhu⟩ ha)).1
  rw [loss_eq hhf.1 hf.sq,loss_eq hgf.1 hf.sq]
  linarith only [(abs_le.mp hcentral).2,hleft,hright,hdet,variance_move hn' ha,hn]

end OracleCount.RegularSecond.Continuous
