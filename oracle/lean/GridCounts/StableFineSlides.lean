module
public import GridCounts.StableGroupTest
public import GridCounts.StableFineScale
public import GridCounts.StableFineShift
import Mathlib.Tactic

/-! # Short slides after removing adjacent tiny bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At fixed depth the forced visits now cost only the expected total knot count. Choose the oscillation depth separately, to absorb the small cell length in the noise bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem fine_slides {R G q : ℝ} (hR : 1 ≤ R) (hG : 0 < G) (hq : 0 < q) :
    GroupSlides R G q 16 144 152 (fun _ => 1) := by
  obtain ⟨K,hK,h₁⟩ := stable_fine_shift_many hR hq
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [fine_scale hG,eventually_ge_atTop (2:ℕ)] with d hd hd'
  filter_upwards [hd,h₁,self_mem_nhdsWithin] with u hs hc hu
  change 0 < u at hu
  intro t D
  have ht : 0 < t := by unfold t; positivity
  let γ := G/t^6
  have hγ : 0 ≤ γ := by unfold γ; positivity
  let n : ℕ := 2^(96*d)
  obtain ⟨m,hg,hsmall,hb,hgap,hJ,hl,hr,hb',hspan,hshort⟩ := hs
  let g := (m:ℝ)*u
  let h := n*g
  have hn : 0 < n := by unfold n; positivity
  have hh : 0 < h := mul_pos (by positivity) hg
  refine ⟨h,hh,?_⟩
  intro L
  have hD : L ≤ D := hshort.trans
    (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (sq_nonneg _))
  have hN : 3 ≤ (2:ℕ)^(16*d) :=
    le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hL : L = ((2^(16*d):ℕ):ℝ)*h := by push_cast; rfl
  refine ⟨hl,hr,hD,hb',by rw [Nat.cast_one,one_mul]; exact hspan,hshort,?_⟩
  intro _ k hk h₀ hk' I v hv
  have hf : ((2^(16*d-2):ℕ):ℝ)*h = L/4 := by
    unfold L
    push_cast
    rw [show (2:ℝ)^(16*d) = 2^(16*d-2)*2^2 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    ring
  obtain ⟨E,hE,he⟩ := hc k hk h₀ hk' hg hγ hn (m:=m) rfl (h:=h) rfl hN hL
    hf.le hsmall hb hD hgap hJ I v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  obtain ⟨U,hU,hv'⟩ := he w hw hx
  rw [hf] at hU
  refine ⟨U,hU,hv'.trans ?_⟩
  rw [show (n:ℝ) = 2^(96*d) by unfold n; push_cast; rfl]
  push_cast
  have hrt : 1/(2^(72*d)*t) ≤ √L := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,one_pow,mul_pow,← pow_mul,show 72*d*2 = 144*d by omega]
    exact hl
  have hrate : K*(I.card+1)*2^(16*d)/(2^(168*d)*√L) ≤ K*(I.card+1)*t/2^(80*d) := by
    calc
      _ ≤ K*(I.card+1)*2^(16*d)/(2^(168*d)*(1/(2^(72*d)*t))) := by gcongr
      _ = _ := by
        rw [show 168*d = 16*d+80*d+72*d by omega,pow_add,pow_add]
        field_simp
  refine (add_le_add le_rfl hrate).trans_eq ?_
  change K*(I.card+1)*2^(16*d)*t/2^(96*d) + _ = _
  rw [show 96*d = 16*d+80*d by omega,pow_add]
  field_simp
  ring

end OracleCount.GridCone
