module
public import SecondSample.Second
public import DropCuts.Charge
import Mathlib.Tactic

/-! The first sample: at most places every cell of width 1/(2M) holds a cut of every fit, and long runs of
other places are rare. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.SecondSample
open Penalised.Local hiding piece
open BestWidth DropCuts BestCount
open Penalised.Extreme.Fast.WienerClock (look law)
open Penalised.Extreme.Fast.ScanCompact (signed signed_meas)

variable {W : Path} {σ w d D u p L β θ : ℝ} {l : List Bin} {n N M H i : ℕ}

theorem jump_miss (hd : 0 < d) (hu : 0 ≤ u) (hσ : σ = 1 ∨ σ = -1) (hn : N*(8*d) ≤ D) :
    wiener.real {W | ¬Jump σ w d D u W} ≤ Real.exp (-(N*wiener.real (signed 1 2 w))) := by
  have hm : MeasurableSet {V : Path | ¬Jump σ w d D 0 V} := (jump_open σ w d D 0).measurableSet.compl
  have sub : {W | ¬Jump σ w d D u W} ⊆ look u 1 ⁻¹' {V : Path | ¬Jump σ w d D 0 V} := by
    intro W hW hJ
    apply hW
    obtain ⟨s,t,h1,h2,h3,h4,h5⟩ := hJ
    refine ⟨u+s,u+t,by linarith,by linarith,by linarith,by linarith,?_⟩
    have e (x : ℝ) (hx : 0 ≤ x) : look u 1 W x = W (u+x)-W u := by simp [look,max_eq_left hx]
    rw [e s (by linarith),e t (by linarith)] at h5
    rw [show u+t-(u+s) = t-s by ring]
    linarith
  refine (measureReal_mono sub).trans ?_
  rw [(law hu one_pos).measureReal_preimage hm.nullMeasurableSet]
  exact no_jump hd hσ hn

/-- Every cell of [0,1] has a large increment of each sign. -/
def Rough (w d : ℝ) (M : ℕ) : Set Path :=
  {V | ∀ k < 2*M, Jump 1 w d (1/(2*M)) (k*(1/(2*M))) V ∧ Jump (-1) w d (1/(2*M)) (k*(1/(2*M))) V}

theorem rough_measurable (w d : ℝ) (M : ℕ) : MeasurableSet (Rough w d M) := by
  have : Rough w d M = ⋂ k : ℕ, ⋂ _ : k < 2*M,
      {V | Jump 1 w d (1/(2*M)) (k*(1/(2*M))) V} ∩ {V | Jump (-1) w d (1/(2*M)) (k*(1/(2*M))) V} := by
    ext V; simp [Rough]
  rw [this]
  exact .iInter fun k => .iInter fun _ => (jump_open ..).measurableSet.inter (jump_open ..).measurableSet

theorem cell_end {k : ℕ} (hk : k < 2*M) : (k:ℝ)*(1/(2*M))+1/(2*M) ≤ 1 := by
  have hM : (0:ℝ) < 2*M := by have : 0 < 2*M := by omega
                              exact_mod_cast this
  have : (k:ℝ)+1 ≤ 2*M := by exact_mod_cast hk
  rw [← add_one_mul,mul_one_div,div_le_one hM]; exact this

theorem piece_jump (hH : 1 ≤ H) (hd : 0 < d) {k : ℕ} (hk : k < 2*M) :
    Jump σ w d (1/(2*M)) (k*(1/(2*M))) (piece H i W) ↔ Jump σ w d (1/(2*M)) (i*H+k*(1/(2*M))) W := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hk1 := cell_end hk
  have hk0 : (0:ℝ) ≤ k*(1/(2*M)) := by positivity
  constructor
  · rintro ⟨s,t,h1,h2,h3,h4,h5⟩
    refine ⟨i*H+s,i*H+t,by linarith,by linarith,by linarith,by linarith,?_⟩
    rw [piece_eq W i (by linarith) (by linarith),piece_eq W i (by linarith) (by linarith)] at h5
    rw [show i*H+t-(i*H+s) = t-s by ring]
    linarith
  · rintro ⟨s,t,h1,h2,h3,h4,h5⟩
    refine ⟨s-i*H,t-i*H,by linarith,by linarith,by linarith,by linarith,?_⟩
    rw [piece_eq W i (by linarith) (by linarith),piece_eq W i (by linarith) (by linarith)]
    rw [show t-i*H-(s-i*H) = t-s by ring,add_sub_cancel,add_sub_cancel]
    linarith

theorem rough_miss (hM : 0 < M) (hH : 1 ≤ H) (hd : 0 < d) (hn : N*(8*d) ≤ 1/(2*M)) (i : ℕ) :
    wiener.real (piece H i ⁻¹' (Rough w d M)ᶜ) ≤ 4*M*Real.exp (-(N*wiener.real (signed 1 2 w))) := by
  set x := Real.exp (-(N*wiener.real (signed 1 2 w)))
  have sub : piece H i ⁻¹' (Rough w d M)ᶜ ⊆ ⋃ k ∈ Finset.range (2*M),
      ({W | ¬Jump 1 w d (1/(2*M)) (i*H+k*(1/(2*M))) W} ∪ {W | ¬Jump (-1) w d (1/(2*M)) (i*H+k*(1/(2*M))) W}) := by
    intro W hW
    simp only [Rough,mem_preimage,mem_compl_iff,mem_ofPred_eq,not_forall] at hW
    obtain ⟨k,hk,h⟩ := hW
    simp only [mem_iUnion]
    refine ⟨k,Finset.mem_range.mpr hk,?_⟩
    rw [piece_jump hH hd hk,piece_jump hH hd hk,not_and_or] at h
    exact h
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have each (k : ℕ) (_ : k ∈ Finset.range (2*M)) :
      wiener.real ({W | ¬Jump 1 w d (1/(2*M)) (i*H+k*(1/(2*M))) W} ∪ {W | ¬Jump (-1) w d (1/(2*M)) (i*H+k*(1/(2*M))) W}) ≤ 2*x := by
    have g0 : (0:ℝ) ≤ i*H+k*(1/(2*M)) := by positivity
    have g1 := jump_miss (w := w) hd g0 (.inl rfl) hn
    have g2 := jump_miss (w := w) hd g0 (.inr rfl) hn
    refine (measureReal_union_le _ _).trans ?_
    linarith
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

/-- At a rough place every fit has a cut in every cell. -/
theorem rough_dense (hf : IsFit d p L W l) (hM : 0 < M) (hH : 1 ≤ H) (hd : 0 < d) (hp : 0 ≤ p) (hL : i*H+1 ≤ L)
    (hw : √(2*p)+√(2*d)*(1/(2*M)) ≤ w) (hR : piece H i W ∈ Rough w d M) : Dense (ends l) H M i := by
  intro k hk
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hk1 := cell_end hk
  obtain ⟨h1,h2⟩ := hR k hk
  rw [piece_jump hH hd hk] at h1 h2
  obtain ⟨x,hx,g1,g2⟩ := hf.cut_in hd hp (by positivity) (by positivity) (by linarith) hw h1 h2
  exact ⟨x,hx,g1,by linarith⟩

theorem cubes : ∃ C > 0, ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k:ℝ)+2)^3*(1/2)^(k+1) ≤ C := by
  obtain ⟨C,hC,h⟩ := sum_cubes
  refine ⟨C,hC,fun n => (Finset.sum_le_sum fun k _ => ?_).trans (h n)⟩
  have : (1/2:ℝ)^(k+1) ≤ (1/2)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  gcongr; norm_num

/-- The mean of the charges is close to that of equal bins of width h+1. -/
theorem charge_mean : ∃ C > 0, ∀ (A : Set Path) (H : ℕ) (β : ℝ), MeasurableSet A → 1 ≤ H → β ≤ 1/2 →
    (∀ i, wiener.real (piece H i ⁻¹' Aᶜ) ≤ β) → ∀ n j,
      Integrable (fun W => charge (fun i => piece H i W ∈ A) H n j-(H+1)^3/12) wiener ∧
      (∀ W, 0 ≤ charge (fun i => piece H i W ∈ A) H n j-(H+1)^3/12) ∧
      ∫ W, (charge (fun i => piece H i W ∈ A) H n j-(H+1)^3/12) ∂wiener ≤ β*C*((H+1)^3/12) := by
  classical
  obtain ⟨C,hC,hs⟩ := cubes
  refine ⟨2*C,by positivity,fun A H β hA hH hβ hb n j => ?_⟩
  have hβ0 : 0 ≤ β := measureReal_nonneg.trans (hb 0)
  let B (k : ℕ) : Set Path := {W | ∀ a, 1 ≤ a → a ≤ k → piece H (j+a) W ∈ Aᶜ}
  have hB (k : ℕ) : MeasurableSet (B k) := by
    have : B k = ⋂ a : ℕ, ⋂ _ : 1 ≤ a, ⋂ _ : a ≤ k, piece H (j+a) ⁻¹' Aᶜ := by ext W; simp [B]
    rw [this]
    exact .iInter fun a => .iInter fun _ => .iInter fun _ => piece_measurable _ _ hA.compl
  have e (W : Path) : charge (fun i => piece H i W ∈ A) H n j-(H+1)^3/12 =
      ∑ k ∈ Finset.range n, (B (k+1)).indicator (fun _ => ((((k+1:ℕ):ℝ)+1)*H+1)^3/12) W := by
    unfold charge
    rw [Finset.sum_range_succ']
    have z : off (¬∀ a, 1 ≤ a → a ≤ 0 → ¬piece H (j+a) W ∈ A) = 1 := off_false (not_not.mpr fun a h1 h2 => by omega)
    rw [z]
    simp only [Nat.cast_zero,zero_add,one_mul,add_sub_cancel_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : ∀ a, 1 ≤ a → a ≤ k+1 → ¬piece H (j+a) W ∈ A
    · rw [indicator_of_mem (show W ∈ B (k+1) from h),off_false (not_not.mpr h),one_mul]
    · rw [indicator_of_notMem (show W ∉ B (k+1) from h),off_true h,zero_mul]
  have pr (k : ℕ) : wiener.real (B k) ≤ β^k := by
    let t := (Finset.Icc 1 k).image fun a => j+a
    have ht : t.card = k := by
      rw [Finset.card_image_of_injective _ fun a b h => by simpa using h]; simp
    refine le_trans (measureReal_mono (s₂ := {W | ∀ i ∈ t, piece H i W ∈ Aᶜ}) fun W hW i hi => ?_)
      ((all_pieces (by positivity) hA.compl hb t).trans_eq (by rw [ht]))
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_Icc] at ha
    exact hW a ha.1 ha.2
  simp only [e]
  refine ⟨integrable_finsetSum _ fun k _ => (integrable_const _).indicator (hB _),fun W =>
    Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => by positivity) W,?_⟩
  rw [integral_finsetSum _ fun k _ => (integrable_const _).indicator (hB _)]
  have term (k : ℕ) : ∫ W, (B (k+1)).indicator (fun _ => ((((k+1:ℕ):ℝ)+1)*H+1)^3/12) W ∂wiener ≤
      2*β*((H+1)^3/12)*(((k:ℝ)+2)^3*(1/2)^(k+1)) := by
    rw [integral_indicator_const _ (hB _),smul_eq_mul]
    have a1 : (((k+1:ℕ):ℝ)+1)*H+1 ≤ (k+2)*(H+1) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have a2 : β^(k+1) ≤ 2*β*(1/2)^(k+1) := by
      calc β^(k+1) = β*β^k := by ring
        _ ≤ β*(1/2)^k := by gcongr
        _ = _ := by ring
    calc _ ≤ (2*β*(1/2)^(k+1))*(((k+2)*(H+1))^3/12) := by gcongr; exact (pr (k+1)).trans a2
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k _ => term k).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ 2*β*((H+1)^3/12)*C := by gcongr; exact hs n
    _ = _ := by ring

/-- **The first sample.** With large probability most places are rough, and the runs of others cost little. -/
theorem first_event : ∃ C > 0, ∀ (A : Set Path) (H : ℕ) (β θ : ℝ), MeasurableSet A → 1 ≤ H → β ≤ 1/2 → 0 < θ →
    (∀ i, wiener.real (piece H i ⁻¹' Aᶜ) ≤ β) → ∀ n : ℕ,
      wiener.real {W | ¬(∑ j ∈ Finset.range n, off (piece H (j+1) W ∈ A) < θ*(n+1) ∧
        ∑ j ∈ Finset.range (n+1), charge (fun i => piece H i W ∈ A) H n j < (1+θ)*((n+1)*((H+1)^3/12)))} ≤ C*β/θ := by
  classical
  obtain ⟨C,hC,hc⟩ := charge_mean
  refine ⟨C+1,by positivity,fun A H β θ hA hH hβ hθ hb n => ?_⟩
  have hβ0 : 0 ≤ β := measureReal_nonneg.trans (hb 0)
  have hn : (0:ℝ) < n+1 := by positivity
  have hK : (0:ℝ) < (H+1)^3/12 := by positivity
  have o (i : ℕ) : (fun W => off (piece H i W ∈ A)) = (piece H i ⁻¹' Aᶜ).indicator 1 := by
    ext W; unfold off
    by_cases h : piece H i W ∈ A <;> simp [h]
  have hm (i : ℕ) : MeasurableSet (piece (H:ℝ) i ⁻¹' Aᶜ) := piece_measurable _ _ hA.compl
  have oi (i : ℕ) : Integrable (fun W => off (piece H i W ∈ A)) wiener := by
    rw [o]; exact (integrable_const (1:ℝ)).indicator (hm i)
  have oe (i : ℕ) : ∫ W, off (piece H i W ∈ A) ∂wiener ≤ β := by
    rw [o,integral_indicator_one (hm i)]; exact hb i
  have m1 := mul_meas_ge_le_integral_of_nonneg (μ := wiener) (ae_of_all _ fun W =>
    Finset.sum_nonneg fun j _ => (off_bounds (piece H (j+1) W ∈ A)).1)
    (integrable_finsetSum (Finset.range n) fun j _ => oi (j+1)) (θ*(n+1))
  rw [integral_finsetSum _ fun j _ => oi (j+1)] at m1
  have m1' := m1.trans (Finset.sum_le_sum fun j _ => oe (j+1))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at m1'
  have m2 := mul_meas_ge_le_integral_of_nonneg (μ := wiener) (ae_of_all _ fun W =>
    Finset.sum_nonneg fun j _ => (hc A H β hA hH hβ hb n j).2.1 W)
    (integrable_finsetSum (Finset.range (n+1)) fun j _ => (hc A H β hA hH hβ hb n j).1) (θ*((n+1)*((H+1)^3/12)))
  rw [integral_finsetSum _ fun j _ => (hc A H β hA hH hβ hb n j).1] at m2
  have m2' := m2.trans (Finset.sum_le_sum fun j _ => (hc A H β hA hH hβ hb n j).2.2)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at m2'
  set E1 : Set Path := {W | θ*(n+1) ≤ ∑ j ∈ Finset.range n, off (piece H (j+1) W ∈ A)}
  set E2 : Set Path := {W | θ*((n+1)*((H+1)^3/12)) ≤
    ∑ j ∈ Finset.range (n+1), (charge (fun i => piece H i W ∈ A) H n j-(H+1)^3/12)}
  have h1 : wiener.real E1 ≤ β/θ := by
    rw [le_div_iff₀ hθ]
    refine le_of_mul_le_mul_left ?_ hn
    calc _ = θ*(n+1)*wiener.real E1 := by ring
      _ ≤ n*β := m1'
      _ ≤ _ := by gcongr; linarith
  have h2 : wiener.real E2 ≤ C*β/θ := by
    rw [le_div_iff₀ hθ]
    refine le_of_mul_le_mul_left ?_ (mul_pos hn hK)
    calc _ = θ*((n+1)*((H+1)^3/12))*wiener.real E2 := by ring
      _ ≤ _ := m2'
      _ = _ := by push_cast; ring
  refine (measureReal_mono (s₂ := E1 ∪ E2) fun W hW => ?_).trans ((measureReal_union_le _ _).trans ?_)
  · by_contra hc'
    simp only [mem_union,not_or] at hc'
    refine hW ⟨lt_of_not_ge hc'.1,?_⟩
    have g : ∑ j ∈ Finset.range (n+1), (charge (fun i => piece H i W ∈ A) H n j-(H+1)^3/12) <
      θ*((n+1)*((H+1)^3/12)) := lt_of_not_ge hc'.2
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at g
    push_cast at g; linarith
  · calc _ ≤ β/θ+C*β/θ := add_le_add h1 h2
      _ = _ := by ring
end OracleCount.SecondSample
