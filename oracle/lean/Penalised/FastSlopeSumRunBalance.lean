module
public import Penalised.FastSlopeSumRunEvent
public import Penalised.FastShapeBalance
import Mathlib.Tactic

/-! Midpoint control of a collapsed cut in a local trial with bounded
additive marks. See oracle/notes/rare-exterior.md, A proxy for all
exterior choices, and oracle/notes/response-profile.md, Count tests
and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunBalance
open Real Set Filter ShapeReplace SlopeSumTrial SlopeSumMarked
open ShapeBalance (Accurate coeff quarter)

variable {n : ℕ} {Y : Fin n → ℝ} {D : Bins} {H : ℝ × ℝ → ℝ}
  {α p v a a₀ L h w d x y z R J K M A B t u : ℝ}

/-- A surcharge growing at most logarithmically fits in the same error
budget as the frozen long-bin profile. -/
theorem scale {V : ℕ → ℝ} (hL : Tendsto V atTop atTop) (hK : 0 ≤ K) (c : ℝ) :
    ∀ᶠ i in atTop, ∀ q ≤ c*log (V i), 7*(K+q)+1 ≤ √(V i*log (V i)) := by
  let C := 7*(K+c)+1
  filter_upwards [(tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    SlopeSumRunScale.small_log hL (C^2) zero_lt_one] with i hl hi q hq
  change 1 ≤ log (V i) at hl
  have hl' := zero_le_one.trans hl
  have h₁ : 7*(K+q)+1 ≤ C*log (V i) := by
    unfold C
    linarith only [hq,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 7*K+1)]
  refine h₁.trans (le_sqrt_of_sq_le ?_)
  rw [mul_pow,pow_two (log _),← mul_assoc]
  rw [one_mul] at hi
  exact mul_le_mul_of_nonneg_right hi hl'

/-- A one-bin short gap or no gap gives the same upper bound after
paying for up to three old bins and the two midpoint replacements. -/
theorem competition (hfit : Trial w x y 1 (marked α p Y H) D) (hv : 0 < v)
    (hM : 1/v^α ≤ M) (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K)
    (hh : 0 < h) (hL : 0 < L) (hw : w ≤ (B-A)/2)
    (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D) (htu : t ≤ u)
    (hmid : u = t ∨ ((t,u) ∈ D ∧ ShapeMerge.cost α p v Y t u ≤ p+R))
    (hleft : Accurate Y α p v a L z h R A t)
    (hright : Accurate Y α p v a L z h R u B)
    (hc : Accurate Y α p v a L z h R A ((A+B)/2))
    (hd : Accurate Y α p v a L z h R ((A+B)/2) B) :
    a^2*L*(((t-A)/h)^3+((B-u)/h)^3-((B-A)/h)^3/4) ≤ 12*(5*R+(7*K+1)*M) := by
  obtain ⟨hl,hA,_⟩ := hfit.feasible.1.proper _ h₁
  obtain ⟨_,hB,hr⟩ := hfit.feasible.1.proper _ h₂
  have hAB : A < B := (hA.trans_le htu).trans hB
  obtain ⟨E,hsub,hE,hS,hs,htiny⟩ := ShapeBalance.original hA hB htu h₁ h₂ hmid
  obtain ⟨F,hF,hcard,hcand⟩ := ShapeBalance.midpoint hAB hw hc hd
  have hpair := ShapeBalance.pair_card (B := B) hA htu
  have hsize : 2 ≤ E.card := hpair ▸ Finset.card_le_card hS
  have hpatch := SlopeSumTriplet.replacement hfit hsub hE hl hr hAB rfl hv hM hK
    (show 2 ≤ E.card+1 by omega) hF hcard (fun e _ => hmark e) (fun e _ => hmark e)
  have hlong : ∀ e ∈ ({(A,t),(u,B)} : Bins), Accurate Y α p v a L z h R e.1 e.2 := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hleft
    obtain rfl := Finset.mem_singleton.mp he
    exact hright
  have hold := ShapeUnequal.upper hE hAB hS hh hL hlong htiny
  have hne : (A,t) ≠ (u,B) :=
    fun he => (hA.trans_le htu).ne (congrArg Prod.fst he)
  rw [hpair,Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at hold
  push_cast at hpatch hold
  have hR : 0 ≤ R := (abs_nonneg _).trans hleft
  have hm : 0 ≤ M := (one_div_pos.mpr (rpow_pos_of_pos hv α)).le.trans hM
  have hk : (E.card:ℝ) ≤ 3 := by exact_mod_cast hs
  linarith only [hpatch,hold,hcand,mul_le_mul_of_nonneg_right hk hR,
    mul_le_mul_of_nonneg_right hk (mul_nonneg hK hm)]

/-- The original fourth-root constant suffices once the scaled mark
allowance is below the size of a single profile error. -/
theorem balance (hfit : Trial w x y 1 (marked α p Y H) D) (hv : 0 < v)
    (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K) (hscale : 7*K+1 ≤ √(L*log L))
    (hh : 0 < h) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hd : 0 < d) (hw : w ≤ d*h)
    (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D)
    (hs : d ≤ (t-A)/h) (hr : d ≤ (B-u)/h) (he : (u-t)/h ∈ Icc 0 (1/L^6))
    (hM : (B-A)/h ≤ M) (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hmid : u = t ∨ ((t,u) ∈ D ∧ ShapeMerge.cost α p v Y t u ≤ p+R))
    (hleft : Accurate Y α p v a L z h R A t)
    (hright : Accurate Y α p v a L z h R u B)
    (hc : Accurate Y α p v a L z h R A ((A+B)/2))
    (hc' : Accurate Y α p v a L z h R ((A+B)/2) B) :
    |(2*t-A-B)/h| ≤ coeff a₀ d J M * (log L/L)^(1/4:ℝ) := by
  have htu : t ≤ u := sub_nonneg.mp (by simpa using (le_div_iff₀ hh).mp he.1)
  have hw' : w ≤ (B-A)/2 := by
    linarith only [hw,htu,(le_div_iff₀ hh).mp hs,(le_div_iff₀ hh).mp hr]
  have hit := competition hfit hv hJ hK hmark hh (zero_lt_one.trans_le hL) hw' h₁ h₂ htu
    hmid hleft hright hc hc'
  have ht : (t-A)/h + (B-u)/h + (u-t)/h = (B-A)/h := by ring
  have hj := (one_div_pos.mpr (rpow_pos_of_pos hv α)).le.trans hJ
  rw [show (2*t-A-B)/h = (t-A)/h - (B-u)/h - (u-t)/h by ring]
  refine quarter hL hl hd hs hr he (ht.trans_le hM) ha ha' hj ?_
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_right hscale hj,hR,hit]

/-- The same comparison using a complete set of long and short interval
estimates inside the window. -/
theorem of_estimates {l r : ℝ} (est : ShapeBlock.Estimates Y α p v l r z a h w L R)
    (hfit : Trial w x y 1 (marked α p Y H) D) (hv : 0 < v)
    (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K) (hscale : 7*K+1 ≤ √(L*log L))
    (hh : 0 < h) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hd : 0 < d) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hA : l ≤ A) (hB : B ≤ r) (h₁ : (A,t) ∈ D) (h₂ : (u,B) ∈ D)
    (hs : d*h ≤ t-A) (hr : d*h ≤ B-u)
    (hmid : u = t ∨ ((t,u) ∈ D ∧ u-t ≤ h/L^6))
    (hM : (B-A)/h ≤ M) (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L)) :
    |(2*t-A-B)/h| ≤ coeff a₀ d J M * (log L/L)^(1/4:ℝ) := by
  have ht : A < t := (hfit.feasible.1.proper _ h₁).2.1
  have hu : u < B := (hfit.feasible.1.proper _ h₂).2.1
  have htu : t ≤ u := hmid.elim (fun h => h.ge)
    (fun h => (hfit.feasible.1.proper _ h.1).2.1.le)
  have h₃ : l ≤ t := hA.trans ht.le
  have h₄ : u ≤ r := hu.le.trans hB
  have he : u-t ≤ h/L^6 := hmid.elim (fun h => by rw [h,sub_self]; positivity) And.right
  have hsmall : (u-t)/h ∈ Icc 0 (1/L^6) := by
    refine ⟨div_nonneg (sub_nonneg.mpr htu) hh.le,(div_le_iff₀ hh).mpr ?_⟩
    exact he.trans_eq (by ring)
  have hx : d*h ≤ (A+B)/2-A := by linarith only [hs,hr,htu]
  have hy : d*h ≤ B-(A+B)/2 := by linarith only [hs,hr,htu]
  refine balance (z := z) hfit hv hK hmark hscale hh hL hl ha ha' hd hw h₁ h₂
    ((le_div_iff₀ hh).mpr hs) ((le_div_iff₀ hh).mpr hr)
    hsmall hM hJ hR ?_ ?_ ?_ ?_ ?_
  · exact hmid.imp_right fun h => ⟨h.1,est.tiny _ _ h₃ h₄ (hfit.feasible.2 _ h.1) h.2⟩
  · exact est.long _ _ hA (htu.trans h₄) (hw.trans hs) (hcut.trans hs)
  · exact est.long _ _ (h₃.trans htu) hB (hw.trans hr) (hcut.trans hr)
  · exact est.long _ _ hA (by linarith) (hw.trans hx) (hcut.trans hx)
  · exact est.long _ _ (by linarith) hB (hw.trans hy) (hcut.trans hy)

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunBalance
