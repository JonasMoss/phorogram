module
public import HistogramAIC.LikelihoodWidthFlow
import Mathlib.Tactic

/-! The short motion has a uniform speed bound on every legal path.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width

variable {n m K : ℕ} {X : Sample n} {l r δ t τ P J Q : ℝ} {φ v : Map}
  {L R : Fin m → ℝ} {c : Fin m → ℝ → Candidate}

def ValidCandidate (X : Sample n) (P : ℝ) (a : Candidate) :=
  a.amp ≠ 0 → |a.amp| ≤ 1 ∧ 0 ≤ a.left ∧ a.right ≤ 1 ∧ Bin X a.left a.right ∧
    (binCount X a.left a.right:ℝ) ≤ P ∧ (n:ℝ)*(a.right-a.left) ≤ P

def radius (P : ℝ) := P * log (2*P)

theorem radius_nonneg (hp : 1 ≤ P) : 0 ≤ radius P :=
  mul_nonneg (by linarith) (log_nonneg (by linarith))

private theorem switch_le (x : ℝ) : |smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (smoothTransition.nonneg x)]
  exact smoothTransition.le_one x

theorem gate_le (X : Sample n) (l r a b δ : ℝ) (f : ℝ → ℝ) :
    |gate X l r a b (pairSwitch n δ) f| ≤ 1 := by
  unfold gate
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro x _
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro y _
  split
  · exact switch_le _
  simp

theorem taper_le {a b : ℝ} (h : a < b) (z : ℝ) : |taper a b z| ≤ b-a := by
  unfold taper
  split
  · rename_i hz
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) (by linarith)
  by_cases hu : 2*b-a-z ≤ 0
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hu) (sub_nonneg.mpr h.le)),mul_zero,abs_zero]
    linarith
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (switch_le _)).trans
    (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem profile_le {a : Candidate} (hp : 1 ≤ P) (ha : ValidCandidate X P a)
    (δ L R z : ℝ) : |profileAt X δ L R a z| ≤ radius P / n := by
  by_cases h : a.amp = 0
  · simpa [profileAt,h] using div_nonneg (radius_nonneg hp) (Nat.cast_nonneg (α:=ℝ) n)
  obtain ⟨hb,hl,hr,e,hk,hw⟩ := ha h
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have ht := taper_le e.lt z
  have hh := rate_bound e hl hr hk hw
  unfold profileAt radius
  dsimp only
  simp only [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (by positivity) (switch_le _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (switch_le _)).trans hb)))
    (abs_nonneg _))
  refine (mul_le_mul hh ht (abs_nonneg _) ((abs_nonneg _).trans hh)).trans ?_
  rw [le_div_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_right hw ((abs_nonneg _).trans hh)]

theorem cells_le (hd : 0 < δ) (hp : 1 ≤ P)
    (sep : ∀ i j, i ≠ j → Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (ha : ∀ i, ValidCandidate (φ t ∘ X) P (c i t)) (z : ℝ) :
    |cells X l r δ L R c φ t z| ≤ radius P / n := by
  unfold cells short
  have off (i) (h : φ t z ∉ Ioo (L i) (R i)) :
      profileAt (φ t ∘ X) δ (L i) (R i) (c i t) (φ t z) = 0 := by
    by_contra hn
    obtain ⟨a,b⟩ := interior hd hn
    have : 0 ≤ 1/(n:ℝ) := by positivity
    exact h ⟨by linarith,by linarith⟩
  by_cases hit : ∃ i, φ t z ∈ Ioo (L i) (R i)
  · obtain ⟨i,hi⟩ := hit
    rw [Finset.sum_eq_single i]
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le ..)).trans (profile_le hp (ha i) ..)
    · intro j _ hj
      exact mul_eq_zero_of_right _ (off j (Set.disjoint_left.mp (sep i j hj.symm) hi))
    simp
  push Not at hit
  simp only [off _ (hit _),mul_zero,Finset.sum_const_zero,abs_zero]
  exact div_nonneg (radius_nonneg hp) (Nat.cast_nonneg _)

def charge (J Q : ℝ) := 2*Q*(3+6*Q+6*J) + 6*Q

theorem slope_le (e : Bin X l r) (hj : 0 ≤ J) (hq : 0 ≤ Q)
    (count : (binCount X l r:ℝ) ≤ 3*n*(r-l)+6*J)
    (hm : StrictMono (φ t)) (hl : 0 ≤ φ t l) (hr : φ t r ≤ 1)
    (hw : 1/(n:ℝ) ≤ φ t r-φ t l)
    (move : ∀ x ∈ Icc l r, |φ t x-x| ≤ Q/n)
    (vel : ∀ x ∈ Icc l r, |v t x| ≤ Q/n) :
    |slope X φ v l r t| ≤ charge J Q := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have ht := sub_pos.mpr (hm e.lt)
  have hh : (binCount X l r:ℝ) ≤ (3+6*Q+6*J)*n*(φ t r-φ t l) := by
    have hb := (div_le_iff₀ hn).mp hw
    have a := (le_div_iff₀ hn).mp (move l ⟨le_rfl,e.lt.le⟩)
    have b := (le_div_iff₀ hn).mp (move r ⟨e.lt.le,le_rfl⟩)
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*Q+6*J by positivity),
      mul_le_mul_of_nonneg_right (le_abs_self (φ t l-l)) hn.le,
      mul_le_mul_of_nonneg_right (neg_le_abs (φ t r-r)) hn.le]
  have hv (x) (hx : x ∈ Icc l r) := (le_div_iff₀ hn).mp (vel x hx)
  have first : |-(binCount X l r:ℝ)*((v t r-v t l)/(φ t r-φ t l))| ≤
      2*Q*(3+6*Q+6*J) := by
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_of_pos ht,
      ← mul_div_assoc,div_le_iff₀ ht]
    have h : |v t r-v t l| * n ≤ 2*Q := by
      linarith [mul_le_mul_of_nonneg_right (abs_sub (v t r) (v t l)) hn.le,
        hv l ⟨le_rfl,e.lt.le⟩,hv r ⟨e.lt.le,le_rfl⟩]
    linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (v t r-v t l)),
      mul_le_mul_of_nonneg_right h (show 0 ≤ (3+6*Q+6*J)*(φ t r-φ t l) by positivity)]
  have den (x) (hx : x ∈ Icc l r) : 1/2 ≤ density (φ t x) ∧ density (φ t x) ≤ 2 := by
    unfold density
    constructor <;> linarith [hm.monotone hx.1,hm.monotone hx.2]
  have endpt (x) (hx : x ∈ Icc l r) : |density (φ t x)*v t x| * n ≤ 2*Q := by
    rw [abs_mul,abs_of_nonneg (by linarith [(den x hx).1] : 0 ≤ density (φ t x)),mul_assoc]
    exact mul_le_mul (den x hx).2 (hv x hx) (by positivity) (by norm_num)
  have second : |(n:ℝ)*(density (φ t r)*v t r-density (φ t l)*v t l)| ≤ 4*Q := by
    rw [abs_mul,abs_of_pos hn]
    linarith [mul_le_mul_of_nonneg_right (abs_sub (density (φ t r)*v t r)
      (density (φ t l)*v t l)) hn.le,endpt l ⟨le_rfl,e.lt.le⟩,endpt r ⟨e.lt.le,le_rfl⟩]
  have third := observed_bound (l:=l) (r:=r) X (f:=fun x => v t x/density (φ t x))
    (B:=2*Q/n) (by
      intro x hx
      have h := Ioc_subset_Icc_self hx
      have hd := (den x h).1
      have hp : 0 < density (φ t x) := by linarith
      rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hn]
      linarith [hv x h,mul_le_mul_of_nonneg_left hd hq])
  have hb : (binCount X l r:ℝ) ≤ n := by
    have h : binCount X l r ≤ n := by
      unfold binCount
      exact (Finset.sum_le_sum (fun i _ => show (if X i ∈ Ioc l r then 1 else 0) ≤ 1 by
        split <;> decide)).trans (by simp)
    exact_mod_cast h
  have hh' := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*Q/n by positivity)
  rw [mul_div_cancel₀ _ hn.ne'] at hh'
  unfold slope charge
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) third).trans
  linarith

theorem fixed {z : ℝ} (hd : 0 < δ) (ht : t ∈ Icc (-τ) τ)
    (edge : ∀ i, z ≤ L i ∨ R i ≤ z) (hz : φ 0 z = z)
    (der : ∀ u ∈ Icc (-τ) τ, HasDerivAt (fun s => φ s z) (cells X l r δ L R c φ u z) u) :
    φ t z = z := by
  have freeze (u) (_hu : u ∈ Icc (-τ) τ) (h : |φ u z-z| ≤ δ) :
      cells X l r δ L R c φ u z = 0 := by
    unfold cells short
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    by_contra ha
    obtain ⟨a,b⟩ := interior hd (show profileAt (φ u ∘ X) δ (L i) (R i) (c i u) (φ u z) ≠ 0 from ha)
    have h0 : 0 ≤ 1/(n:ℝ) := by positivity
    rcases edge i with h'|h' <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  have lo := (barrier hd ht der freeze).mpr hz.ge
  have hi := (barrier (w:=-z) hd ht (fun u hu => (der u hu).neg) (by
    intro u hu h
    simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm z] at h
    exact neg_eq_zero.mpr (freeze u hu h))).mpr (neg_le_neg hz.le)
  exact le_antisymm (le_of_neg_le_neg hi) lo

theorem path_le {k : ℕ} {a : List (ℝ × ℝ)} {s : ℝ}
    (path : Chain X K l r k s a) (hj : 0 ≤ J) (hq : 0 ≤ Q)
    (count : ∀ x y, l ≤ x → y ≤ r → Bin X x y → (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*J)
    (hm : StrictMono (φ t)) (hl : 0 ≤ φ t l) (hr : φ t r ≤ 1)
    (hw : Stable X l r (φ t))
    (move : ∀ x ∈ Icc l r, |φ t x-x| ≤ Q/n)
    (vel : ∀ x ∈ Icc l r, |v t x| ≤ Q/n) :
    |sumOn a (slope X φ v) t| ≤ charge J Q*k := by
  induction path with
  | single e c =>
    simpa [sumOn] using slope_le e hj hq (count _ _ le_rfl le_rfl e) hm hl hr
      ((hw _ _ le_rfl e.lt le_rfl (.inl rfl) (.inr (.inl rfl))).mpr e.width) move vel
  | cons e _ cut tail ih =>
    have h := slope_le (v:=v) e hj hq (count _ _ le_rfl tail.lt.le e) hm hl
      ((hm tail.lt).le.trans hr)
      ((hw _ _ le_rfl e.lt tail.lt.le (.inl rfl) (.inr (.inr cut))).mpr e.width)
      (fun x hx => move x ⟨hx.1,hx.2.trans tail.lt.le⟩)
      (fun x hx => vel x ⟨hx.1,hx.2.trans tail.lt.le⟩)
    have h' := ih (fun x y hx => count x y (e.lt.le.trans hx)) (hl.trans (hm e.lt).le)
      hr (hw.tail e.lt cut) (fun x hx => move x ⟨e.lt.le.trans hx.1,hx.2⟩)
      (fun x hx => vel x ⟨e.lt.le.trans hx.1,hx.2⟩)
    rw [sumOn,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm (_ * _)]
    exact (abs_add_le _ _).trans (add_le_add h h')

theorem cells_speed (K : ℕ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r)
    (hd : 0 < δ) (hp : 1 ≤ P) (hj : 0 ≤ J) (ht : 0 < τ) (hu : τ ≤ 1)
    (inside : ∀ i, l ≤ L i ∧ R i ≤ r)
    (sep : ∀ i j, i ≠ j → Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (count : ∀ x y, l ≤ x → y ≤ r → Bin X x y → (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*J)
    (ha : ∀ u ∈ Icc (-τ) τ, ∀ i, ValidCandidate (φ u ∘ X) P (c i u))
    (hz : ∀ z, φ 0 z = z)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ z ∈ Icc l r,
      HasDerivAt (fun s => φ s z) (cells X l r δ L R c φ u z) u) :
    Speed X K l r τ (charge J (radius P)) 0 φ (cells X l r δ L R c φ) ∧
    ∀ u ∈ Icc (-τ) τ, Stable X l r (φ u) := by
  have sub (z) (h : z ∈ cuts X l r) : z ∈ Icc l r := by
    simp only [cuts,Finset.mem_insert,Finset.mem_filter] at h
    rcases h with rfl|rfl|h
    · exact ⟨le_rfl,hlr⟩
    · exact ⟨hlr,le_rfl⟩
    exact h.2
  have st (u) (h : u ∈ Icc (-τ) τ) := cells_stable (L:=L) (R:=R) (c:=c) hd h hz hm
    (fun s hs z he => der s hs z (sub z he))
  have left (u) (h : u ∈ Icc (-τ) τ) := fixed hd h (fun i => Or.inl (inside i).1)
    (hz l) (fun s hs => der s hs l ⟨le_rfl,hlr⟩)
  have right (u) (h : u ∈ Icc (-τ) τ) := fixed hd h (fun i => Or.inr (inside i).2)
    (hz r) (fun s hs => der s hs r ⟨hlr,le_rfl⟩)
  have hq := radius_nonneg hp
  refine ⟨⟨ht,by unfold charge; positivity,le_rfl,hz,hm,left,right,der,?_⟩,st⟩
  intro k s a path u h
  rw [add_zero]
  apply path_le path hj hq count (hm u h) (by rwa [left u h]) (by rwa [right u h])
    (st u h) _ (fun z _ => cells_le hd hp sep (ha u h) z)
  intro z he
  have df (w) (hw : w ∈ Icc (-τ) τ) := (der w hw z he).hasDerivWithinAt (s:=Icc (-τ) τ)
  have bd (w) (hw : w ∈ Icc (-τ) τ) : ‖cells X l r δ L R c φ w z‖ ≤ radius P/n := by
    rw [Real.norm_eq_abs]; exact cells_le hd hp sep (ha w hw) z
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := ⟨neg_nonpos.mpr ht.le,ht.le⟩
  have hmove := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df bd (convex_Icc _ _) h0 h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hz] at hmove
  exact hmove.trans (mul_le_of_le_one_right (by positivity) ((abs_le.mpr h).trans hu))

open Filter Rate Pair

theorem scheduled_count {W : ℝ} (ready : Ready X W) (hl : 0 ≤ l) (hr : r ≤ 1) :
    ∀ x y, l ≤ x → y ≤ r → Bin X x y →
      (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*scanLevel n := by
  intro x y hx hy e
  exact (ready.2.counts (by linarith [ready.1.sample]) (hl.trans hx) (hy.trans hr) e.width).2

theorem charge_le (hp : 1 ≤ P) (hj : J ≤ 12*P) :
    charge J (radius P) ≤ 360*P^4 := by
  have hq := radius_nonneg hp
  have hu : radius P ≤ 2*P^2 := by
    have ht : 0 < P := by linarith
    unfold radius
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 2*P)) ht.le]
  have hh : 3+6*radius P+6*J ≤ 87*P^2 := by nlinarith
  have h4 : P^2 ≤ P^4 := by gcongr; norm_num
  unfold charge
  linarith [mul_le_mul_of_nonneg_left hh hq,
    mul_le_mul_of_nonneg_right hu (sq_nonneg P)]

/-- Any fixed log power in the candidate cap fits inside the scheduled margin. -/
theorem margin {D : ℕ} (hD : 1 ≤ D) {M γ b : ℝ} (hM : 0 < M) (hg : 0 < γ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop,
      (1/(n:ℝ)^b)*charge (scanLevel n) (radius ((log n)^D)) ≤
        bottom n (1/(2*M*scale n)) γ - price n := by
  have grow := ((isLittleO_log_rpow_rpow_atTop ((D*4:ℕ):ℝ) hb).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show (0:ℝ) < 1/360 by norm_num)
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow,top.eventually_ge_atTop 508,top.eventually_ge_atTop (1152*M^3/γ),
    eventually_gt_atTop 1] with n hn hl hlarge hn'
  have ht : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' : 1 ≤ log n := by linarith
  have hj : scanLevel n ≤ 12*log n := by
    unfold scanLevel
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 507)]
  have hP : log n ≤ (log n)^D := le_self_pow₀ hl' (by omega)
  have hp : 0 < (n:ℝ)^b := by positivity
  have hu : (log n)^(D*4) ≤ 1/360*(n:ℝ)^b := by
    simpa only [Function.comp_apply,rpow_natCast,Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ log n) (D*4))] using hn
  apply le_trans (b:=(1:ℝ))
  · rw [one_div,inv_mul_le_iff₀ hp,mul_one]
    rw [pow_mul] at hu
    linarith [charge_le (hl'.trans hP) (hj.trans (mul_le_mul_of_nonneg_left hP (by norm_num)))]
  have hlog : 0 < log n := by linarith
  have hs : 0 < scale n := by unfold scale root factor; positivity
  rw [bottom,add_sub_cancel_left,Pair.slope_eq hn' hM,Pair.center]
  rw [div_le_iff₀ hg] at hlarge
  field_simp
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
