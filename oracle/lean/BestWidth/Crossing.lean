module
public import BestWidth.TwoSpikes
import Mathlib.Tactic

/-! Lower the second spike step by step. At some step neither choice of the cut is good for both slopes. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {s t z z' κ P π : ℝ} {l : List Bin} {y : ℝ → ℝ}

/-- The path with the second spike lowered to depth z. -/
def lowered (y : ℝ → ℝ) (z x : ℝ) : ℝ := y x-z*spike (37/2) x

def net (y : ℝ → ℝ) (P : ℝ) (l : List Bin) : ℝ := total (Local.energy y) l-P*l.length

theorem count_le {a b : ℝ} (h : Tiles a b l) : (l.length:ℝ) ≤ b-a := by
  induction h with
  | nil => simp
  | cons hab _ ih => rw [List.length_cons]; push_cast; linarith

theorem net_close (hl : Tiles s t l) (h1 : Spiky (lowered y z) s t z) (h2 : Spiky (lowered y z') s t z') (P : ℝ) :
    net (lowered y z) P l ≤ net (lowered y z') P l+211000*|z-z'| := by
  have big {w x : ℝ} (h : Spiky (lowered y w) s t w) (g1 : s ≤ x) (g2 : x ≤ t) : |lowered y w x| ≤ 2003 := by
    have h3 := abs_le.mp (h.close x g1 g2)
    have := spike_le 18 x
    have a := spike_le (37/2) x
    have := h.hz
    have : w*spike (37/2) x ≤ 2000 := by nlinarith
    have : 0 ≤ w*spike (37/2) x := mul_nonneg h.hz.1 a.1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : total (fun e => Local.energy (lowered y z) e-Local.energy (lowered y z') e) l ≤ 8100*(|z-z'|)*(t-s) := by
    refine tiles_sum hl fun e he => ?_
    obtain ⟨g1,g2,g3⟩ := tiles_mem hl e he
    have a1 := abs_le.mp (big h1 (x := e.1) g1 (by linarith))
    have a2 := abs_le.mp (big h1 (x := e.2) (by linarith) g3)
    have a3 := abs_le.mp (big h2 (x := e.1) g1 (by linarith))
    have a4 := abs_le.mp (big h2 (x := e.2) (by linarith) g3)
    have b1 := spike_le (37/2) e.1
    have b2 := spike_le (37/2) e.2
    set A := lowered y z e.2-lowered y z e.1
    set B := lowered y z' e.2-lowered y z' e.1
    have e1 : A-B = (z-z')*(spike (37/2) e.1-spike (37/2) e.2) := by unfold A B lowered; ring
    have c1 : |A-B| ≤ |z-z'| := by
      rw [e1,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have c2 : |A+B| ≤ 8100 := abs_le.mpr ⟨by unfold A B; linarith,by unfold A B; linarith⟩
    have c3 : A^2-B^2 ≤ 8100*|z-z'| := by
      calc A^2-B^2 = (A-B)*(A+B) := by ring
        _ ≤ (|A-B|)*(|A+B|) := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (|z-z'|)*8100 := mul_le_mul c1 c2 (abs_nonneg _) (abs_nonneg _)
        _ = _ := mul_comm _ _
    unfold Local.energy
    rw [← sub_div]
    rw [div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ 8100*|z-z'| := by positivity
    have : 1 ≤ (e.2-e.1)*(e.2-e.1) := by nlinarith
    calc A^2-B^2 ≤ 8100*|z-z'| := c3
      _ ≤ 8100*(|z-z'|)*((e.2-e.1)*(e.2-e.1)) := le_mul_of_one_le_right h0 this
      _ = _ := by ring
  have h4 : total (fun e => Local.energy (lowered y z) e-Local.energy (lowered y z') e) l =
      total (Local.energy (lowered y z)) l-total (Local.energy (lowered y z')) l := by
    clear * -
    induction l with
    | nil => simp [total]
    | cons e l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring
  have := h1.hs.1; have := h1.ht.2
  have : 8100*(|z-z'|)*(t-s) ≤ 8100*(|z-z'|)*26 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold net
  linarith [abs_nonneg (z-z')]

/-- Which cuts lie in the first spike does not change when the second is lowered. -/
theorem upCut_lowered : UpCut (lowered y z) l ↔ UpCut y l := by
  have e {x : ℝ} (hx : x ∈ Ioo (71/4:ℝ) (73/4)) : lowered y z x = y x := by
    unfold lowered; rw [spike_off (le_abs.mpr (by right; linarith [hx.2]))]; ring
  constructor <;> rintro ⟨l',a',x,b',r',h1,h2,h3⟩
  · exact ⟨l',a',x,b',r',h1,e h1 ▸ h2,h3⟩
  · exact ⟨l',a',x,b',r',h1,(e h1).symm ▸ h2,h3⟩

def supOver (S : List Bin → Prop) (F : List Bin → ℝ) (s t : ℝ) : ℝ := sSup {E | ∃ l, Tiles s t l ∧ S l ∧ F l = E}

theorem supOver_le {S : List Bin → Prop} {F : List Bin → ℝ} {c : ℝ} (h0 : ∃ l, Tiles s t l ∧ S l)
    (h : ∀ l, Tiles s t l → S l → F l ≤ c) : supOver S F s t ≤ c := by
  obtain ⟨l,h1,h2⟩ := h0
  exact csSup_le ⟨_,l,h1,h2,rfl⟩ (by rintro _ ⟨l,h1,h2,rfl⟩; exact h l h1 h2)

theorem le_supOver {S : List Bin → Prop} {F : List Bin → ℝ} {c : ℝ}
    (h : ∀ l, Tiles s t l → S l → F l ≤ c) (h1 : Tiles s t l) (h2 : S l) : F l ≤ supOver S F s t :=
  le_csSup ⟨c,by rintro _ ⟨l,h1,h2,rfl⟩; exact h l h1 h2⟩ ⟨l,h1,h2,rfl⟩

theorem near_sup {S : List Bin → Prop} {F : List Bin → ℝ} {ι : ℝ} (h0 : ∃ l, Tiles s t l ∧ S l) (hι : 0 < ι) :
    ∃ l, Tiles s t l ∧ S l ∧ supOver S F s t-ι < F l := by
  obtain ⟨l,h1,h2⟩ := h0
  obtain ⟨_,⟨k,k1,k2,rfl⟩,h3⟩ := exists_lt_of_lt_csSup (s := {E | ∃ l, Tiles s t l ∧ S l ∧ F l = E}) ⟨_,l,h1,h2,rfl⟩
    (sub_lt_self (sSup {E | ∃ l, Tiles s t l ∧ S l ∧ F l = E}) hι)
  exact ⟨k,k1,k2,h3⟩

theorem first_drop {f : ℕ → ℝ} {c : ℝ} {n : ℕ} (h0 : c < f 0) (hn : f n ≤ c) : ∃ k < n, c < f k ∧ f (k+1) ≤ c := by
  by_contra h
  push Not at h
  have : ∀ k ≤ n, c < f k := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih => exact fun hk => h k (by omega) (ih (by omega))
  exact absurd (this n le_rfl) (not_lt.mpr hn)

/-- **Some step has a gap.** For every tiling there are two others that together do better for the two slopes. -/
theorem spike_gap {n : ℕ} (hs : 5 ≤ s ∧ s ≤ 7) (ht : 29 ≤ t ∧ t ≤ 31)
    (hy : ∀ x, s ≤ x → x ≤ t → |y x-1000*spike 18 x| ≤ 2) (hκ : 0 < κ) (hκ1 : κ ≤ 1/1000)
    (hP : 0 ≤ P) (hπ : 0 ≤ π) (hP1 : P+π ≤ 1) (hπκ : 26*π ≤ 200*κ) (hn0 : 0 < n) (hn : 8*10^6 ≤ n*κ) :
    ∃ k ≤ n, ∀ l, Tiles s t l → ∃ a b, Tiles s t a ∧ Tiles s t b ∧
      net (lowered y (k*(2000/n))) P l+net (fun x => lowered y (k*(2000/n)) x+κ*x^2) (P+π) l+250*κ ≤
        net (lowered y (k*(2000/n))) P a+net (fun x => lowered y (k*(2000/n)) x+κ*x^2) (P+π) b := by
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn0
  have spk {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 2000) : Spiky (lowered y z) s t z :=
    ⟨hs,ht,hz,fun x h1 h2 => by
      have := hy x h1 h2
      have e : lowered y z x-1000*spike 18 x+z*spike (37/2) x = y x-1000*spike 18 x := by unfold lowered; ring
      rw [e]; linarith⟩
  have spk' {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 2000) : Spiky (fun x => lowered y z x+κ*x^2) s t z :=
    ⟨hs,ht,hz,fun x h1 h2 => by
      have h3 := abs_le.mp (hy x h1 h2)
      have e : lowered y z x+κ*x^2-1000*spike 18 x+z*spike (37/2) x = y x-1000*spike 18 x+κ*x^2 := by unfold lowered; ring
      have h4 : κ*x^2 ≤ 1 := by
        have : x^2 ≤ 961 := by nlinarith
        nlinarith [sq_nonneg x]
      have h5 : 0 ≤ κ*x^2 := by positivity
      rw [e]; exact abs_le.mpr ⟨by linarith,by linarith⟩⟩
  -- the two reference tilings
  have refUp {w : ℝ → ℝ} {z : ℝ} (hw : Spiky w s t z) {p : ℝ} (hp : p ≤ 1) :
      ∃ l, Tiles s t l ∧ 1976000 ≤ net w p l ∧ UpCut w l ∧ l = [(s,17)]++((17:ℝ),(18:ℝ))::((18:ℝ),(19:ℝ))::[(19,t)] := by
    have h1 := (abs_le.mp (hw.close 18 (by linarith [hs.2]) (by linarith [ht.1]))).1
    rw [spike_self,spike_off (c := 37/2) (x := 18) (by norm_num [abs_le])] at h1
    have h2 : 997 ≤ w 18 := by linarith
    obtain ⟨l,g1,g2,g3,_,g5⟩ := hw.energy_lower (x := 18) le_rfl (by norm_num) (K := 997) (by norm_num) (h2.trans (le_abs_self _))
    norm_num at g5
    refine ⟨l,g1,?_,⟨[(s,17)],17,18,19,[(19,t)],by constructor <;> norm_num,by linarith,g5⟩,g5⟩
    unfold net; rw [g2]; push_cast; linarith
  have refNo {w : ℝ → ℝ} {z : ℝ} (hw : Spiky w s t z) {p : ℝ} (hp : p ≤ 1) (hp0 : 0 ≤ p) :
      ∃ l, Tiles s t l ∧ NoUp l ∧ (z = 2000 → 7950000 ≤ net w p l) := by
    refine ⟨[(s,35/2),(35/2,37/2),(37/2,39/2),(39/2,t)],
      .cons (by linarith [hs.2]) (.cons (by norm_num) (.cons (by norm_num) (.cons (by linarith [ht.1]) (.nil _)))),?_,?_⟩
    · intro e he
      have a1 : s ∉ Ioo (71/4:ℝ) (73/4) := fun h => by linarith [h.1,hs.2]
      have a2 : t ∉ Ioo (71/4:ℝ) (73/4) := fun h => by linarith [h.2,ht.1]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact ⟨a1,by norm_num⟩
      · constructor <;> norm_num
      · constructor <;> norm_num
      · exact ⟨by norm_num,a2⟩
    · rintro rfl
      have h1 := (abs_le.mp (hw.close (37/2) (by linarith [hs.2]) (by linarith [ht.1]))).2
      rw [spike_self,spike_off (c := 18) (x := 37/2) (by norm_num [abs_le])] at h1
      have h2 : 1997 ≤ |w (37/2)| := by have := neg_abs_le (w (37/2)); linarith
      obtain ⟨l,g1,g2,g3,_,g5⟩ := hw.energy_lower (x := 37/2) (by norm_num) le_rfl (K := 1997) (by norm_num) h2
      norm_num at g5
      subst g5
      unfold net; rw [g2]; push_cast; linarith
  -- upper bounds
  have pos (p : ℝ) (hp : 0 ≤ p) (l : List Bin) : 0 ≤ p*l.length := by positivity
  have upUp {w : ℝ → ℝ} {z : ℝ} (hw : Spiky w s t z) {p : ℝ} (hp : 0 ≤ p) (l : List Bin) (hl : Tiles s t l)
      (hu : UpCut w l) : net w p l ≤ 2100000 := by
    obtain ⟨l',a',x,b',r',g1,_,rfl⟩ := hu
    have h1 := hw.up g1
    have := hw.energy_at hl (K := 1003) (by norm_num) ⟨g1.1,by linarith [g1.2]⟩ (abs_le.mpr ⟨by linarith,by linarith⟩)
    unfold net; linarith [pos p hp (l'++(a',x)::(x,b')::r')]
  have upNo {w : ℝ → ℝ} {z : ℝ} (hw : Spiky w s t z) {p : ℝ} (hp : 0 ≤ p) (l : List Bin) (hl : Tiles s t l)
      (hu : NoUp l) : net w p l ≤ 2*(z+6)^2+936 := by
    have := hw.energy_upper hl (K := z+3) (by linarith [hw.hz.1]) fun e he h1 => by
      have h2 := hw.below (x := e.1) (by linarith [h1.1,hs.2]) (by linarith [h1.2,ht.1]) (hu e he).1
      have h3 := (abs_le.mp (hw.close e.1 (by linarith [h1.1,hs.2]) (by linarith [h1.2,ht.1]))).1
      have := spike_le 18 e.1
      have := mul_le_of_le_one_right hw.hz.1 (spike_le (37/2) e.1).2
      exact abs_le.mpr ⟨by linarith,by linarith [hw.hz.1]⟩
    rw [show z+3+3 = z+6 by ring] at this
    unfold net; linarith [pos p hp l]
  let U : ℕ → ℝ := fun k => supOver (UpCut y) (net (lowered y (k*(2000/n))) P) s t
  let V : ℕ → ℝ := fun k => supOver NoUp (net (lowered y (k*(2000/n))) P) s t
  have rng {k : ℕ} (hk : k ≤ n) : 0 ≤ (k:ℝ)*(2000/n) ∧ (k:ℝ)*(2000/n) ≤ 2000 := by
    refine ⟨by positivity,?_⟩
    rw [← mul_div_assoc,div_le_iff₀ hn1]
    have : (k:ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have bU {k : ℕ} (hk : k ≤ n) (l) (hl : Tiles s t l) (hu : UpCut y l) : net (lowered y (k*(2000/n))) P l ≤ 2100000 :=
    upUp (spk (rng hk)) hP l hl (upCut_lowered.mpr hu)
  have bV {k : ℕ} (hk : k ≤ n) (l) (hl : Tiles s t l) (hu : NoUp l) : net (lowered y (k*(2000/n))) P l ≤ 2*(2006)^2+936 := by
    have := upNo (spk (rng hk)) hP l hl hu
    have := rng hk
    nlinarith
  have neU : ∃ l, Tiles s t l ∧ UpCut y l := by
    obtain ⟨l,h1,_,h2,_⟩ := refUp (spk (z := 0) (by norm_num)) (p := 0) (by norm_num)
    exact ⟨l,h1,upCut_lowered.mp h2⟩
  have neV : ∃ l, Tiles s t l ∧ NoUp l := by
    obtain ⟨l,h1,h2,_⟩ := refNo (spk (z := 0) (by norm_num)) (p := 0) (by norm_num) le_rfl
    exact ⟨l,h1,h2⟩
  -- one step
  have η : 211000*(2000/(n:ℝ)) ≤ 60*κ := by
    rw [← mul_div_assoc,div_le_iff₀ hn1]; linarith
  have step (k : ℕ) (hk : k+1 ≤ n) (l : List Bin) (hl : Tiles s t l) :
      |net (lowered y (k*(2000/n))) P l-net (lowered y ((k+1:ℕ)*(2000/n))) P l| ≤ 60*κ := by
    have e : |(k:ℝ)*(2000/n)-(k+1:ℕ)*(2000/n)| = 2000/n := by
      rw [show (k:ℝ)*(2000/n)-(k+1:ℕ)*(2000/n) = -(2000/n) by push_cast; ring,abs_neg,abs_of_pos (by positivity)]
    have h1 := net_close hl (spk (rng (show k ≤ n by omega))) (spk (rng hk)) P
    have h2 := net_close hl (spk (rng hk)) (spk (rng (show k ≤ n by omega))) P
    rw [abs_sub_comm] at h2
    rw [e] at h1 h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have stepU (k : ℕ) (hk : k+1 ≤ n) : U k ≤ U (k+1)+60*κ := supOver_le neU fun l h1 h2 => by
    have := (abs_le.mp (step k hk l h1)).2
    have := le_supOver (bU hk) h1 h2
    change _ ≤ U (k+1) at this
    linarith
  have stepV (k : ℕ) (hk : k+1 ≤ n) : V (k+1) ≤ V k+60*κ := supOver_le neV fun l h1 h2 => by
    have := (abs_le.mp (step k hk l h1)).1
    have := le_supOver (bV (show k ≤ n by omega)) h1 h2
    change _ ≤ V k at this
    linarith
  -- the crossing
  have start : 500*κ < U 0-V 0 := by
    have h1 : V 0 ≤ 2*6^2+936 := supOver_le neV fun l h1 h2 => by
      have := upNo (spk (rng (Nat.zero_le n))) hP l h1 h2
      simpa using this
    obtain ⟨l,g1,g2,g3,_⟩ := refUp (spk (rng (Nat.zero_le n))) (show P ≤ 1 by linarith)
    have h2 := le_supOver (bU (Nat.zero_le n)) g1 (upCut_lowered.mp g3)
    change _ ≤ U 0 at h2
    linarith
  have stop : U n-V n ≤ 500*κ := by
    have h1 : U n ≤ 2100000 := supOver_le neU (bU le_rfl)
    obtain ⟨l,g1,g2,g3⟩ := refNo (spk (rng (le_refl n))) (show P ≤ 1 by linarith) hP
    have h2 := le_supOver (bV le_rfl) g1 g2
    change _ ≤ V n at h2
    have := g3 (by field_simp)
    linarith
  obtain ⟨k,hk,c1,c2⟩ := first_drop (f := fun k => U k-V k) start stop
  have c3 := stepU k hk
  have c4 := stepV k hk
  refine ⟨k,hk.le,?_⟩
  have hz := rng hk.le
  set z := (k:ℝ)*(2000/n)
  have S := spk hz
  have S' := spk' hz
  -- comparing the two slopes
  have cmp {a b : List Bin} (ha : Tiles s t a) (hb : Tiles s t b) (ua : UpCut y a) (ub : NoUp b) :
      net (lowered y z) P b-net (lowered y z) P a+1000*κ ≤
        net (fun x => lowered y z x+κ*x^2) (P+π) b-net (fun x => lowered y z x+κ*x^2) (P+π) a := by
    have a1 := S.area_up ha (upCut_lowered.mpr ua)
    have a2 := S.area_no hb ub
    have a3 := count_le ha
    have a4 := count_le hb
    have q1 : total (fun e : Bin => (e.2-e.1)*(e.1+e.2)^2) a ≤ 3844*(t-s) := tiles_sum ha fun e he => by
      obtain ⟨g1,g2,g3⟩ := tiles_mem ha e he
      have : (e.1+e.2)^2 ≤ 3844 := by nlinarith [hs.1,ht.2]
      nlinarith
    have q2 : 0 ≤ total (fun e : Bin => (e.2-e.1)*(e.1+e.2)^2) b := by
      refine List.sum_nonneg ?_
      simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
      intro e he
      obtain ⟨g1,g2,g3⟩ := tiles_mem hb e he
      exact mul_nonneg (by linarith) (sq_nonneg _)
    unfold net
    rw [energy_slope ha,energy_slope hb]
    have r1 : κ^2*total (fun e : Bin => (e.2-e.1)*(e.1+e.2)^2) a ≤ 100*κ := by
      calc _ ≤ κ^2*(3844*(t-s)) := mul_le_mul_of_nonneg_left q1 (sq_nonneg κ)
        _ ≤ κ^2*99944 := mul_le_mul_of_nonneg_left (by linarith [hs.1,ht.2]) (sq_nonneg κ)
        _ ≤ _ := by nlinarith
    have r2 : 0 ≤ κ^2*total (fun e : Bin => (e.2-e.1)*(e.1+e.2)^2) b := by positivity
    have r3 : π*b.length ≤ 200*κ := by
      have : π*b.length ≤ π*26 := mul_le_mul_of_nonneg_left (by linarith [hs.1,ht.2]) hπ
      linarith
    have r4 : 0 ≤ π*a.length := by positivity
    have r5 := mul_le_mul_of_nonneg_left (show (682:ℝ) ≤ total (twiceArea (lowered y z)) a-total (twiceArea (lowered y z)) b by linarith)
      (show 0 ≤ 2*κ by linarith)
    linarith
  intro l hl
  by_cases hu : UpCut y l
  · obtain ⟨b,b1,b2,b3⟩ := near_sup (F := net (lowered y z) P) neV hκ
    change V k-κ < _ at b3
    have g1 := cmp hl b1 hu b2
    have g2 := le_supOver (bU hk.le) hl hu
    change _ ≤ U k at g2
    exact ⟨l,b,hl,b1,by linarith⟩
  by_cases hn : NoUp l
  · obtain ⟨a,a1,a2,a3⟩ := near_sup (F := net (lowered y z) P) neU hκ
    change U k-κ < _ at a3
    have g1 := cmp a1 hl a2 hn
    have g2 := le_supOver (bV hk.le) hl hn
    change _ ≤ V k at g2
    exact ⟨a,l,a1,hl,by linarith⟩
  · rcases tiles_cut hl (Ioo (71/4:ℝ) (73/4)) (fun h' => by linarith [h'.1,hs.2]) (fun h' => by linarith [h'.2,ht.1]) with
      g|⟨l',a',x,b',r',g1,_,_,_,_,rfl⟩
    · exact absurd g hn
    have h1 : y x < 500 := by
      by_contra h2; exact hu ⟨l',a',x,b',r',g1,not_lt.mp h2,rfl⟩
    have e : lowered y z x = y x := by
      unfold lowered; rw [spike_off (le_abs.mpr (by right; linarith [g1.2]))]; ring
    have h2 := S.up g1
    have h3 : 0 ≤ κ*x^2 ∧ κ*x^2 ≤ 1 := by
      have : x^2 ≤ 961 := by nlinarith [g1.1,g1.2]
      exact ⟨by positivity,by nlinarith [sq_nonneg x]⟩
    rw [e] at h2
    have g2 : x ∈ Ioo (71/4:ℝ) (75/4) := ⟨g1.1,by linarith [g1.2]⟩
    have k1 := S.energy_at hl (K := 501) (by norm_num) g2 (by rw [e]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
    have k2 := S'.energy_at hl (K := 501) (by norm_num) g2 (by simp only [e]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
    obtain ⟨a,a1,a2,_,a3⟩ := refUp S (show P ≤ 1 by linarith)
    obtain ⟨b,b1,b2,_,_⟩ := refUp S' hP1
    refine ⟨a,b,a1,b1,?_⟩
    have p1 := pos P hP (l'++(a',x)::(x,b')::r')
    have p2 := pos (P+π) (by linarith) (l'++(a',x)::(x,b')::r')
    have : net (lowered y z) P (l'++(a',x)::(x,b')::r') ≤ 510000 := by unfold net; linarith
    have : net (fun x => lowered y z x+κ*x^2) (P+π) (l'++(a',x)::(x,b')::r') ≤ 510000 := by unfold net; linarith
    linarith

end OracleCount.BestWidth
