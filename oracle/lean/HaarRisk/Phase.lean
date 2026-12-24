module
public import HaarRisk.Delay
import Mathlib.Tactic

/-! Nonarithmetic convergence and arithmetic phase limits for one-sided
fragmentation recursions. No independence or renewal equation is required. -/
open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.DelayLaw
variable {A : Set ℝ} {g : ℝ → ℝ}

private theorem bounded (h : DelayLaw A g) (hc : Continuous g) :
    ∃ M : ℝ, ∀ x ≥ 0, g x ≤ M := by
  obtain ⟨W,_,hp⟩ := h.persist
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 0+W)).bddAbove_image hc.continuousOn
  exact ⟨M,hp 0 M (fun y hy => hM (mem_image_of_mem g hy))⟩

private theorem converge (h : DelayLaw A g) (hn : ∀ x, 0 ≤ g x)
    (hb : ∃ M : ℝ, ∀ᶠ x in atTop, g x ≤ M)
    (low : ∀ c d : ℝ, c < d → (∃ᶠ x in atTop, g x ≤ c) →
      ∃ s ∈ AddSubgroup.closure A, 0 < s ∧ ∃ᶠ x in atTop, ∀ y ∈ Ico x (x+s), g y ≤ d) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  obtain ⟨M,hM⟩ := hb
  let L := limsup g atTop
  have hu := isBoundedUnder_of_eventually_le hM
  have hl := (isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall hn)).isCoboundedUnder_le
  refine ⟨L,tendsto_order.2 ⟨fun c hc => ?_,fun b hL => eventually_lt_of_limsup_lt hL hu⟩⟩
  by_contra hbad
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  obtain ⟨s,hs,hs0,hdip⟩ := low c d hcd ((not_eventually.mp hbad).mono fun _ hx => le_of_not_gt hx)
  exact h.no_dip (L := L) (fun _ ha => (eventually_lt_of_limsup_lt ha hu).mono fun _ hx => hx.le)
    (fun _ ha => frequently_lt_of_lt_limsup hl ha) hd hs hs0 hdip

/-- Dense generated log group forces a single limit. The one-sided
growth condition is inherited from the cubic bias divided by length. -/
theorem nonarithmetic (h : DelayLaw A g) (hn : ∀ x, 0 ≤ g x)
    (hc : Continuous g) (hg : ∀ x y : ℝ, x ≤ y → g y ≤ Real.exp (2*(y-x))*g x)
    (ha : Dense (AddSubgroup.closure A : Set ℝ)) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  obtain ⟨M,hM⟩ := h.bounded hc
  refine h.converge hn ⟨M,eventually_atTop.2 ⟨0,hM⟩⟩ ?_
  intro c d hcd hf
  have hc0 : 0 ≤ c := by obtain ⟨x,hx⟩ := hf.exists; exact (hn x).trans hx
  have hcont : Continuous (fun t : ℝ => Real.exp (2*t)*c) := by fun_prop
  have hmem : {t : ℝ | Real.exp (2*t)*c < d} ∈ 𝓝 0 :=
    hcont.continuousAt (gt_mem_nhds (by simpa : Real.exp (2*0)*c < d))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨s,hs,hs0,hse⟩ := dense_iff_exists_between.mp ha 0 ε hε
  have hsc : Real.exp (2*s)*c < d :=
    he (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs0]; exact hse)
  refine ⟨s,hs,hs0,hf.mono fun x hx y hy => (hg x y hy.1).trans (le_trans ?_ hsc.le)⟩
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hy.2])) hx (hn x) (Real.exp_pos _).le

/-- In the lattice case there is convergence on each phase. A constant
phase function is allowed. -/
theorem arithmetic (h : DelayLaw A g) (hn : ∀ x, 0 ≤ g x) (hc : Continuous g)
    {s : ℝ} (hs : 0 < s) (ha : AddSubgroup.closure A = AddSubgroup.zmultiples s) (r : ℝ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => g (r+n*s)) atTop (𝓝 L) := by
  let t := fun x : ℝ => r+(⌊x/s⌋:ℝ)*s
  have shift (a : ℝ) (hat : a ∈ A) (x : ℝ) : t (x-a) = t x-a := by
    have hmem : a ∈ AddSubgroup.zmultiples s := ha ▸ AddSubgroup.subset_closure hat
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rw [zsmul_eq_mul] at hk
    unfold t
    rw [← hk,sub_div,mul_div_cancel_right₀ _ hs.ne',Int.floor_sub_intCast]
    push_cast
    ring
  have law : DelayLaw A (g ∘ t) := by
    refine ⟨h.active,h.pos,fun a ha' => ?_⟩
    obtain ⟨b,hb,p,hp,H⟩ := h.split a ha'
    exact ⟨b,hb,p,hp,fun x => by simp only [Function.comp_apply,shift a ha',shift b hb]; exact H _⟩
  obtain ⟨M,hM⟩ := h.bounded hc
  have near (x : ℝ) : (⌊x/s⌋:ℝ)*s ≤ x ∧ x < (⌊x/s⌋:ℝ)*s+s :=
    ⟨(le_div_iff₀ hs).mp (Int.floor_le _),by linarith [(div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x/s))]⟩
  have hb : ∀ᶠ x in atTop, (g ∘ t) x ≤ M := by
    filter_upwards [eventually_ge_atTop (s-r)] with x hx
    exact hM _ (by unfold t; linarith [(near x).2])
  have low (c d : ℝ) (hcd : c < d) (hf : ∃ᶠ x in atTop, (g ∘ t) x ≤ c) :
      ∃ u ∈ AddSubgroup.closure A, 0 < u ∧
        ∃ᶠ x in atTop, ∀ y ∈ Ico x (x+u), (g ∘ t) y ≤ d := by
    refine ⟨s,by rw [ha]; exact AddSubgroup.mem_zmultiples s,hs,frequently_atTop.2 fun z => ?_⟩
    obtain ⟨x,hx,hx'⟩ := frequently_atTop.1 hf (z+s)
    refine ⟨(⌊x/s⌋:ℝ)*s,by linarith [(near x).2],fun y hy => ?_⟩
    have he : ⌊y/s⌋ = ⌊x/s⌋ := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hs).mpr hy.1,(div_lt_iff₀ hs).mpr (by linarith [hy.2])⟩
    simp only [Function.comp_apply,t,he]
    exact hx'.trans hcd.le
  obtain ⟨L,hL⟩ := law.converge (fun x => hn _) ⟨M,hb⟩ low
  refine ⟨L,?_⟩
  have htop : Tendsto (fun n : ℕ => (n:ℝ)*s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  simpa [Function.comp_def,t,mul_div_cancel_right₀ _ hs.ne'] using hL.comp htop

end OracleCount.HaarRisk.DelayLaw
