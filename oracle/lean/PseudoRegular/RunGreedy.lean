module

public import PseudoRegular.RunPool
public import PseudoRegular.Decompose
import Mathlib.Tactic

/-! Greedy grouping between knots with exact accounting for the regular tail. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk GeneralPilot

variable {B : Bins} {s t d r : ℝ} {m n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ}

theorem short_loss (hf : Dens f g) (hn : 0 < n) (hx : ∀ i, 0 ≤ X i) (hb : FreePartition B)
    (hs : SharpRisk.IsKnot B s) (ht : SharpRisk.IsKnot B t) (hst : s ≤ t) :
    binLossOf f X s t ≤ sqErr f X B s t + (t-s)^2 * en g s t := by
  rcases hst.eq_or_lt with rfl | h
  · simp [binLossOf,sqErr]
  have hl := (hs.mem hb).1
  have hr := (ht.mem hb).2
  have h1 := split_square hf.cont h (p := s) (q := s) (c := 0) le_rfl le_rfl h.le
    (hist_int X hb hl h.le hr) (hist_sq_int X hb hl h.le hr) (by simp)
  rw [knot_integral hf hn hx hb h.le hs ht,bias_self,add_zero] at h1
  rw [binLossOf_bias hf.cont X h,add_comm]
  exact add_le_add h1 (bias_le_energy hf h.le)

theorem chainLoss_sqErr (hf : Continuous f) (X : Fin n → ℝ) (hb : FreePartition B)
    (hst : s < t) (hm : 0 < m) (hc : ∀ i < m, tile s (rateWidth (s,t) m) i ∈ B) :
    chainLoss f X (fun i => s+i*rateWidth (s,t) m) m = sqErr f X B s t := by
  let z := fun i : ℕ => s+i*rateWidth (s,t) m
  have hz : z 0 = s := by simp [z]
  have hz' : z m = t := by
    simp [z,rateWidth,mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)]
  have hl : 0 ≤ s := by
    simpa [tile] using (hb.proper _ (hc 0 hm)).1
  have hd : 0 < rateWidth (s,t) m := div_pos (sub_pos.mpr hst) (by positivity)
  have he (i : ℕ) (hi : i < m) : binLossOf f X (z i) (z (i+1)) =
      sqErr f X B s (z (i+1)) - sqErr f X B s (z i) := by
    have hmem : (z i,z (i+1)) ∈ B := hc i hi
    have hp := hb.proper _ hmem
    have h1 : s ≤ z i := le_add_of_nonneg_right (by positivity)
    have h2 : z i ≤ z (i+1) := hp.2.1.le
    rw [← sqErr_add (X := X) hf hb hl h1 h2 hp.2.2,add_sub_cancel_left]
    rw [binLossOf,sqErr,intervalIntegral.integral_of_le h2,intervalIntegral.integral_of_le h2,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    rw [hb.histogram_eq X hmem hx]; exact sub_sq_comm _ _
  unfold chainLoss
  refine (Finset.sum_congr rfl (fun i hi => he i (Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_range_sub (fun i => sqErr f X B s (z i)),hz,hz']
  simp [sqErr]

private theorem right_bin (hb : FreePartition B) (hs : SharpRisk.IsKnot B s)
    (hs' : s < 1) : ∃ y, s < y ∧ (s,y) ∈ B := by
  obtain ⟨e,he,hl,hr⟩ := hb.covers s ⟨(hs.mem hb).1,hs'⟩
  have heq : s = e.1 := hl.eq_of_not_lt (fun h => hr.not_ge (hs.sep hb e he h)) |>.symm
  exact ⟨e.2,hr,by rw [heq]; exact he⟩

theorem greedy_chain (hb : FreePartition B) (hs : SharpRisk.IsKnot B s)
    (hd : 0 < d) (hr : r < 1) (hex : ∃ y, SharpRisk.IsKnot B y ∧ s+d ≤ y ∧ y ≤ r) :
    ∃ (u t : ℝ) (m : ℕ), SharpRisk.IsKnot B u ∧ SharpRisk.IsKnot B t ∧ s ≤ u ∧
      u < s+d ∧ s+d ≤ t ∧ t ≤ r ∧ 0 < m ∧ (∀ i < m, tile u (rateWidth (u,t) m) i ∈ B) ∧
      ((∀ y, SharpRisk.IsKnot B y → y ≤ r → y ≤ t) ∨ ∃ e ∈ runStarts B, e.1 = t) := by
  classical
  obtain ⟨y,hy,hxy,hyr⟩ := hex
  let K := (finite_knots B).toFinset
  have hk (x) : x ∈ K ↔ SharpRisk.IsKnot B x := (finite_knots B).mem_toFinset
  let U := K.filter (fun x => x < s+d)
  have hu : s ∈ U := Finset.mem_filter.mpr ⟨(hk _).mpr hs,lt_add_of_pos_right _ hd⟩
  obtain ⟨u,hu',huMax⟩ := Finset.exists_max_image U id ⟨s,hu⟩
  have hsu : s ≤ u := huMax s hu
  obtain ⟨huK,hux⟩ := Finset.mem_filter.mp hu'
  have huK' := (hk u).mp huK
  obtain ⟨v,huv,hbin⟩ := right_bin hb huK' (hux.trans_le hxy |>.trans_le hyr |>.trans hr)
  have hvK : SharpRisk.IsKnot B v := ⟨_,hbin,Or.inr rfl⟩
  have hxv : s+d ≤ v := not_lt.mp fun h => huv.not_ge
    (huMax v (Finset.mem_filter.mpr ⟨(hk _).mpr hvK,h⟩))
  have hvr : v ≤ r := (hy.sep hb _ hbin (hux.trans_le hxy)).trans hyr
  let w := v-u
  have hw : 0 < w := sub_pos.mpr huv
  let P := fun t : ℝ => t ≤ r ∧ ∃ m : ℕ, 0 < m ∧ u+m*w=t ∧ ∀ i < m, tile u w i ∈ B
  have hv : P v := by
    refine ⟨hvr,1,one_pos,by simp [w],?_⟩
    intro i hi
    have : i = 0 := by omega
    simpa [tile,w,this] using hbin
  let T := K.filter P
  have hvT : v ∈ T := Finset.mem_filter.mpr ⟨(hk _).mpr hvK,hv⟩
  obtain ⟨t,ht,htMax⟩ := Finset.exists_max_image T id ⟨v,hvT⟩
  have hvt : v ≤ t := htMax v hvT
  obtain ⟨htK,htr,m,hm,hend,hc⟩ := Finset.mem_filter.mp ht
  have htK' := (hk t).mp htK
  have he : rateWidth (u,t) m = w := by
    change (t-u)/m = w
    rw [div_eq_iff (by positivity)]
    linarith
  refine ⟨u,t,m,huK',htK',hsu,hux,hxv.trans hvt,htr,hm,by rwa [he],?_⟩
  by_cases hlast : ∀ y, SharpRisk.IsKnot B y → y ≤ r → y ≤ t
  · exact Or.inl hlast
  push Not at hlast
  obtain ⟨z,hz,hzr,htz⟩ := hlast
  obtain ⟨x,htx,hx⟩ := right_bin hb htK' (htr.trans_lt hr)
  have hxr : x ≤ r := (hz.sep hb _ hx htz).trans hzr
  refine Or.inr ⟨(t,x),mem_runStarts.mpr ⟨hx,?_⟩,rfl⟩
  intro hp
  have hm1 := hc (m-1) (by omega)
  have hlast' : (t-w,t) ∈ B := by
    convert hm1 using 1
    simp only [tile,Prod.mk.injEq,Nat.sub_add_cancel hm,Nat.cast_sub hm,Nat.cast_one]
    constructor <;> linarith
  have heq : prev (t,x) = (t-w,t) := by
    rcases hb.sep _ hp _ hlast' with h|h|h
    · exact h
    · change t ≤ t-w at h; linarith
    · change t ≤ 2*t-x at h; linarith
  have htx' : x = t+w := by
    have h1 : 2*t-x = t-w := congrArg Prod.fst heq
    linarith
  have hxT : x ∈ T := by
    refine Finset.mem_filter.mpr ⟨(hk _).mpr ⟨_,hx,Or.inr rfl⟩,hxr,m+1,by omega,
      by push_cast; linarith,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with h|h
    · subst i
      simpa only [tile,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,hend,← htx'] using hx
    · exact hc i h
  exact htx.not_ge (htMax _ hxT)

end OracleCount.PseudoRegular
