module

public import PseudoRegular.RunWidths
public import PseudoRegular.RunGreedy
public import PseudoRegular.RunInterior
import Mathlib.Tactic

/-! Uniform comparison for each greedy step. Short steps are collapsed
to one bin, long steps either keep or pool their regular tail. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

private theorem charge_step {n E G L x y U ε W η ω D h Z C : ℝ}
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1/3) (hu : 0 < U)
    (hw : 0 < W) (hd : 0 < D) (hη : 100*W ≤ η) (hom : 0 ≤ ω)
    (hE : 0 ≤ E) (hG : G ≤ E) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hh : h ≤ 2*W*U) (hz : Z^2 ≤ 9*W*U*y)
    (hc : 8*ω/(ε*D^2) ≤ C) :
    n*(1+3*ε)*(L + 2*W*U*y*E) + n*(1+3*ε)*Z^2*G +
      n*(2*h*E + 8*(ω*U/n)/(ε*(D*U)^2))*x ≤
      (1+3*ε)*(n*L) + C*(y/U) + η*n*U*y*E := by
  have hy := hx.trans hxy
  have h1 : n*(1+3*ε)*Z^2*G ≤ n*2*(9*W*U*y)*E := by
    apply le_trans (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ n*(1+3*ε)*Z^2))
    gcongr
    linarith
  have h2 : n*(2*h*E)*x ≤ n*(2*(2*W*U)*E)*y := by gcongr
  have h3 : n*(8*(ω*U/n)/(ε*(D*U)^2))*x ≤ C*(y/U) := by
    rw [show n*(8*(ω*U/n)/(ε*(D*U)^2))*x = 8*ω/(ε*D^2)*(x/U) by field_simp]
    have h0 := (show 0 ≤ 8*ω/(ε*D^2) by positivity).trans hc
    gcongr
  have h4 : n*(1+3*ε)*(2*W*U*y*E) ≤ n*2*(2*W*U*y*E) := by gcongr; linarith
  have h5 : 26*W*(n*U*y*E) ≤ η*(n*U*y*E) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [h1,h2,h3,h4,h5]

theorem run_step {f g : ℝ → ℝ} {n N J T k K i j M : ℕ} {X : Fin n → ℝ} {B : Bins}
    {a b U θ ε η W ρ d ω₁ ω₂ ω₃ s u t : ℝ}
    (hf : Dens f g) (hn : 0 < n) (hx : ∀ i, 0 ≤ X i) (hb : FreePartition B)
    (he : 0 < ε) (he' : ε ≤ 1/3) (hw : Widths T k K ε η W ρ d) (hk : 0 < k)
    (hU : 0 < U) (hlen : b-a = T*U)
    (h1 : 0 ≤ ω₁) (h2 : 0 ≤ ω₂) (h3 : 0 ≤ ω₃)
    (o1 : OscOn f X a b U (2*ρ) ω₁) (o2 : OscOn f X a b U (2*d) ω₂)
    (o3 : OscOn f X a b U (1/k) ω₃)
    (hs : SharpRisk.IsKnot B s) (ht : SharpRisk.IsKnot B t)
    (hsu : s ≤ u) (hu : u < s+d*U) (hst : s+d*U ≤ t) (htb : t ≤ b)
    (hm : 0 < M) (hc : ∀ i < M, tile u (rateWidth (u,t) M) i ∈ B)
    (hij : i < j) (ha : a ≤ node N (T*k) J i)
    (hi : s - node N (T*k) J i ∈ Icc (0:ℝ) ((1/(k:ℝ))*U))
    (hj : t - node N (T*k) J j ∈ Icc (0:ℝ) ((1/(k:ℝ))*U)) :
    runV f X θ N T k K J j ≤ runV f X θ N T k K J i +
      (1+3*ε)*(n*sqErr f X B s t) +
      oscCost ε W ρ d ω₁ ω₂ ω₃ * ((t-s)/U) +
      η*n*U*(t-s)*en g a b + θ := by
  have hn' : (0:ℝ) < n := by positivity
  have wp := hw.wp
  have rp := hw.rp
  have dp := hw.dp
  have has := ha.trans (sub_nonneg.mp hi.1)
  have hut := hu.trans_le hst
  have hst' := hsu.trans_lt hut
  have heG := en_nonneg (g := g) (has.trans (hst'.le.trans htb))
  have step {l D H r Z δ ω : ℝ} {m q : ℕ}
      (hsl : s ≤ l) (hlt : l < t) (hd : 0 < D) (hδ : δ ≤ 2*W)
      (hr : 0 ≤ r) (hfine : H+r ≤ ε*(D*U)) (hshift : H+r ≤ δ*U)
      (hli : l - node N (T*k) J i ∈ Icc (0:ℝ) H)
      (hrj : t - node N (T*k) J j ∈ Icc (0:ℝ) H)
      (hq : 0 < q) (hmq : q ≤ m) (hK : q ≤ K)
      (hwidth : D*U+r ≤ rateWidth (l,t) q)
      (hsm : q ≠ m → rateWidth (l,t) m ≤ r)
      (hwi : q ≠ m → rateWidth (l,t) q + rateWidth (l,t) m ≤ Z)
      (hz : Z^2 ≤ 9*W*U*(t-s)) (hom : 0 ≤ ω) (ho : OscOn f X a b U δ ω)
      (hcst : 8*ω/(ε*D^2) ≤ oscCost ε W ρ d ω₁ ω₂ ω₃)
      (hloss : chainLoss f X (fun i => l + i*rateWidth (l,t) m) m ≤
        sqErr f X B s t + 2*W*U*(t-s)*en g a b) :
    runV f X θ N T k K J j ≤ runV f X θ N T k K J i +
      (1+3*ε)*(n*sqErr f X B s t) +
      oscCost ε W ρ d ω₁ ω₂ ω₃ * ((t-s)/U) +
      η*n*U*(t-s)*en g a b + θ := by
    have hos (x y) (ha' : a ≤ x) (hb' : y ≤ b) (hxy : y-x ∈ Icc (0:ℝ) (H+r)) :
        massErr f X x y ^ 2 ≤ ω*U/n :=
      (le_div_iff₀ hn').mpr ((mul_comm _ _).trans_le (ho x y ha' hb' ⟨hxy.1,hxy.2.trans hshift⟩))
    have h := run_interior X θ hf he he' (mul_pos hd hU) hr hfine hij ha htb hlt
      hli hrj hq hmq hK hwidth hsm hwi hos
    have hcost := charge_step (L := sqErr f X B s t) hn' he he' hU wp hd hw.wle hom heG
      (en_mono hf (has.trans hsl) hlt.le htb) (sub_nonneg.mpr hlt.le)
      (show t-l ≤ t-s by linarith) (hshift.trans (mul_le_mul_of_nonneg_right hδ hU.le))
      hz hcst
    change runV f X θ N T k K J j ≤ runV f X θ N T k K J i + _ + _ + _ + θ at h
    linarith only [h,hcost,mul_le_mul_of_nonneg_left hloss (show 0 ≤ n*(1+3*ε) by positivity)]
  have hρ : 2*ρ ≤ W := by nlinarith [hw.rle]
  have hρ' : 2*d ≤ ρ := by nlinarith [hw.dle]
  have hkd : 1/(k:ℝ) ≤ ε*d := (div_le_iff₀ (by positivity)).mpr hw.fine
  have hkd' : 1/(k:ℝ) ≤ d := hkd.trans (mul_le_of_le_one_left dp.le (by linarith))
  have hc₁ : 0 ≤ 8*ω₁/(ε*(W/2)^2) := by positivity
  have hc₂ : 0 ≤ 8*ω₂/(ε*ρ^2) := by positivity
  have hc₃ : 0 ≤ 8*ω₃/(ε*d^2) := by positivity
  have hK : 1 ≤ K := by
    by_contra! h
    have hz : K = 0 := by omega
    have hc' := hw.count
    rw [hz,Nat.cast_zero,div_le_iff₀ rp,zero_mul] at hc'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc' hU.le]
  have hts := sub_pos.mpr hst'
  by_cases hlong : W*U ≤ t-u
  case neg =>
    refine step (m := 1) (q := 1) (r := 0) (Z := 0) (D := d) le_rfl hst' dp
      (by linarith : 1/(k:ℝ) ≤ 2*W) le_rfl ?_ (by rw [add_zero]) hi hj one_pos
      le_rfl hK ?_ (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity) h3 o3 (by unfold oscCost; linarith) ?_
    · linarith [mul_le_mul_of_nonneg_right hkd hU.le]
    · simp only [rateWidth,Nat.cast_one,div_one]; linarith
    · have hle : t-s ≤ 2*W*U := by nlinarith
      have hbound : (t-s)^2*en g s t ≤ 2*W*U*(t-s)*en g a b := by
        rw [sq]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hle hts.le)
          (en_mono hf has hst'.le htb) (en_nonneg hst'.le) (by positivity)
      simp [chainLoss,rateWidth]
      exact (short_loss hf hn hx hb hs ht hst'.le).trans (add_le_add le_rfl hbound)
  have hleft : u - node N (T*k) J i ∈ Icc (0:ℝ) (2*d*U) :=
    ⟨by linarith only [hsu,hi.1],by
      linarith only [hu,hi.2,mul_le_mul_of_nonneg_right hkd' hU.le]⟩
  have hright : t - node N (T*k) J j ∈ Icc (0:ℝ) (2*d*U) :=
    ⟨hj.1,hj.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hkd',dp]) hU.le)⟩
  have hloss : chainLoss f X (fun i => u+i*rateWidth (u,t) M) M ≤
      sqErr f X B s t + 2*W*U*(t-s)*en g a b := by
    rw [chainLoss_sqErr hf.cont X hb hut hm hc]
    exact (sqErr_mono hf.cont hb (hs.mem hb).1 hsu hut.le le_rfl (ht.mem hb).2).trans
      (le_add_of_nonneg_right (by positivity))
  have hbnd : t-u ≤ (T:ℝ)*U := by linarith only [has,hsu,htb,hlen]
  have hcount : ((T:ℝ)*U)/(ρ*U) ≤ K := by rw [mul_div_mul_right _ _ hU.ne']; exact hw.count
  rcases le_total (ρ*U) (rateWidth (u,t) M) with hbig | hsmall
  · have hmk : M ≤ K := Nat.cast_le (α := ℝ) |>.mp
      ((retain_count hm (mul_pos rp hU) hbnd hbig).trans hcount)
    refine step (m := M) (q := M) (r := 0) (Z := 0) (D := ρ) hsu hut rp
      (by linarith only [hρ,hρ',wp] : 2*d ≤ 2*W) le_rfl ?_ (by rw [add_zero]) hleft hright hm
      le_rfl hmk (by rwa [add_zero]) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity) h2 o2
      (by unfold oscCost; linarith only [hc₁,hc₃]) hloss
    linarith only [mul_le_mul_of_nonneg_right hw.dle hU.le]
  · have hrw : ρ*U ≤ W*U := mul_le_mul_of_nonneg_right (by linarith only [hρ,rp]) hU.le
    obtain ⟨Q,hq,hqm,hqu,hlo,hhi⟩ :=
      select_pool hm (mul_pos wp hU) hrw hlong hbnd hsmall
    have hqk : Q ≤ K := Nat.cast_le (α := ℝ) |>.mp <|
      hqu.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hrw).trans hcount)
    refine step (m := M) (q := Q) (r := ρ*U) (Z := 3*W*U) (D := W/2) hsu hut (by positivity)
      (by linarith only [hρ,wp] : 2*ρ ≤ 2*W) (by positivity) ?_ ?_ hleft hright
      hq hqm hqk ?_ (fun _ => hsmall) (fun _ => ?_) ?_ h1 o1
      (by unfold oscCost; linarith only [hc₂,hc₃]) hloss
    · linarith only [mul_le_mul_of_nonneg_right hρ' hU.le,mul_le_mul_of_nonneg_right hw.rle hU.le]
    · linarith only [mul_le_mul_of_nonneg_right hρ' hU.le]
    · linarith only [hlo,mul_le_mul_of_nonneg_right hρ hU.le]
    · linarith only [hhi,hsmall,hrw]
    · have hlt : W*U ≤ t-s := by linarith only [hlong,hsu]
      linarith only [mul_le_mul_of_nonneg_left hlt (show 0 ≤ W*U by positivity)]

end OracleCount.PseudoRegular
