module

public import TameBins.GapShared
public import TameBins.NormalZoom
public import Rigid.HardMin
public import Rigid.BridgeOptimal

/-!
# Parts of best histograms are marked minimizers, in other units

A best part between two knots with left counts is a marked minimizer (`segMin`), as in
`Rigid.winMin_part`. The map `x ↦ t + s x` takes the problem for `f` on an interval to the problem for
`g`, if `f x = s g (t + s x)` there (`zoom_best`). So a cut for `g` is a cut for `f` (`cuts_of_local`).
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss height)
open FreeCuts.Notch (chain_iff)
open Rigid (IsSeg marks markNum binsOf cost_binsOf partOn_binsOf exists_knots mem_binsOf LocalCut)
open OracleCount (Bins draw)
open OracleCount.CLT (WinMin markCost_false)
open TameBins.Normal (Scaled)

variable {n : ℕ} {X Y : Fin n → ℝ} {f g : ℝ → ℝ} {D : Set ℝ} {s u v m : List Knot}
  {p q z : Knot} {a b t c lo hi p₀ q₀ τ : ℝ}

/-! ## Marks -/

theorem place_inj (h : Steps s) (hp : p ∈ s) (hq : q ∈ s) (e : p.1 = q.1) : p = q := by
  by_contra hne
  have : Std.Symm fun x y : Knot => x.1 ≠ y.1 := ⟨fun _ _ h => h.symm⟩
  exact ((chain_iff.1 h).imp fun h => h.1.ne : s.Pairwise fun x y => x.1 ≠ y.1).forall hp hq hne e

theorem marks_num (hY : Function.Injective Y) (h : Steps s)
    (hc : ∀ z ∈ s, below Y z.1 ≤ z.2 ∧ z.2 ≤ upto Y z.1) (hz : z ∈ s) :
    z.2 = markNum Y (marks Y s) z.1 := by
  obtain ⟨h1, h2⟩ := hc z hz
  have h3 := FreeCuts.upto_le_succ hY z.1
  by_cases hm : (z.1, upto Y z.1) ∈ s ∧ upto Y z.1 ≠ below Y z.1
  · have e := place_inj h hz hm.1 rfl
    rw [markNum, marks, decide_eq_true hm, ite_eq_left rfl]
    exact congrArg Prod.snd e
  · rw [markNum, marks, decide_eq_false hm, ite_eq_right (by simp)]
    by_contra h4
    have h5 : z.2 = upto Y z.1 := by omega
    exact hm ⟨by rw [← h5]; exact hz, by omega⟩

theorem marks_left (h : Steps s) (ha : (a, below Y a) ∈ s) : marks Y s a = false := by
  refine decide_eq_false fun hm => hm.2 ?_
  exact congrArg Prod.snd (place_inj h hm.1 ha rfl)

/-- **A best part between two knots with left counts is a marked minimizer.** -/
theorem segMin (hg : Continuous g) (hY : Function.Injective Y)
    (h : Rigid.IsBest g n (knots univ Y) (a, below Y a) (b, below Y b) s) (hab : a < b) :
    WinMin g n a b (draw n Y) (marks Y s) (binsOf s) ∧
      ∀ e ∈ binsOf s, (e.1, markNum Y (marks Y s) e.1) ∈ s := by
  have hc := h.1.chain
  have hnum {z : Knot} (hz : z ∈ s) := marks_num hY hc (fun z hz => (h.1.mem z hz).2) hz
  have ha : (a, below Y a) ∈ s := List.mem_of_head? h.1.first
  have hb : (b, below Y b) ∈ s := List.mem_of_getLast? h.1.last
  refine ⟨⟨?_, marks_left hc ha, marks_left hc hb, fun Q hQ => ?_⟩, fun e he => ?_⟩
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.1.first
    exact (partOn_binsOf _ _ hc h.1.last).2
  · obtain ⟨t, t1, t2, t3, t4⟩ := exists_knots Y b _ a Q le_rfl hab.le hQ
    have h1 : IsSeg (knots univ Y) (a, below Y a) (b, below Y b) ((a, below Y a) :: t) :=
      ⟨t1, rfl, t2, fun z hz => ⟨mem_univ _, by
        have : z.2 = below Y z.1 := by
          rcases List.mem_cons.1 hz with rfl | hz
          exacts [rfl, t3 z hz]
        exact ⟨this.ge, this ▸ FreeCuts.below_le_upto Y _⟩⟩⟩
    have h2 := h.2 _ h1
    have h5 := (cost_binsOf (X := Y) (σ := fun _ => false) hg _ _ t1 t2 fun z hz => by
      rw [markNum, ite_eq_right (by simp)]
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [rfl, t3 z hz]).1
    rw [t4, markCost_false] at h5
    obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 h.1.first
    rw [(cost_binsOf (X := Y) hg _ _ hc h.1.last fun z hz => hnum hz).1, h5]
    gcongr
  · obtain ⟨z, hz, h1⟩ := (mem_binsOf he).1
    rw [← h1, ← hnum hz]; exact hz

/-! ## Other units -/

/-- A knot in other units. -/
def move (t c : ℝ) (z : Knot) : Knot := (t + c * z.1, z.2)

theorem below_move (hc : 0 < c) (t : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    below (fun i => t + c * X i) (t + c * x) = below X x := by
  simp only [below, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hc]

theorem upto_move (hc : 0 < c) (t : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    upto (fun i => t + c * X i) (t + c * x) = upto X x := by
  simp only [upto, add_le_add_iff_left, mul_le_mul_iff_right₀ hc]

theorem steps_move (hc : 0 < c) (h : Steps s) : Steps (s.map (move t c)) :=
  List.isChain_map_of_isChain _ (fun p q h => ⟨by simp only [move]; gcongr; exact h.1, h.2⟩) h

theorem loss_move (h : Scaled f g t c a b) : ∀ s : List Knot, Steps s →
    (∀ z ∈ s, z.1 ∈ Icc a b) → loss f n s = c * loss g n (s.map (move t c))
  | [], _, _ => by simp [loss]
  | [p], _, _ => by simp [loss]
  | p :: q :: s, hs, hp => by
    have h0 := h.pos.ne'
    have h1 := List.isChain_cons_cons.1 hs
    have h2 := loss_move h (q :: s) h1.2 fun z hz => hp z (List.mem_cons_of_mem _ hz)
    have h3 : ∫ x in p.1..q.1, f x = ∫ y in (t + c * p.1)..(t + c * q.1), g y := by
      have : ∫ x in p.1..q.1, f x = ∫ x in p.1..q.1, c * g (t + c * x) := by
        refine intervalIntegral.integral_congr fun x hx => h.eq x ?_
        rw [uIcc_of_le h1.1.1.le] at hx
        exact ⟨(hp p (by simp)).1.trans hx.1, hx.2.trans (hp q (by simp)).2⟩
      rw [this, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_mul g h0, smul_eq_mul, mul_inv_cancel_left₀ h0]
    simp only [List.map_cons, loss] at h2 ⊢
    rw [h2, mul_add]
    congr 1
    have h4 : q.1 - p.1 ≠ 0 := (sub_pos.2 h1.1.1).ne'
    have h5 : t + c * q.1 - (t + c * p.1) = c * (q.1 - p.1) := by ring
    simp only [binLoss, height, move, h3, h5]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · field_simp

/-- **A best part in other units.** -/
theorem zoom_best (h : Scaled f g t c a b) (hI : Icc a b ⊆ D) (hp : a ≤ p.1) (hq : q.1 ≤ b)
    (hs : Rigid.IsBest f n (knots D X) p q s) :
    Rigid.IsBest g n (knots univ fun i => t + c * X i) (move t c p) (move t c q)
      (s.map (move t c)) := by
  have hc := h.pos
  have hin {s : List Knot} (hs : IsSeg (knots D X) p q s) : ∀ z ∈ s, z.1 ∈ Icc a b := by
    obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.1 hs.first
    intro z hz
    constructor
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hp
      · exact hp.trans ((List.pairwise_cons.1 (chain_iff.1 hs.chain)).1 z hz).1.le
    · obtain ⟨u, v, e⟩ := List.append_of_mem hz
      rw [e] at hs
      refine (seg_le (q := q) (A := knots D X) (s := v) (p := z) ⟨(List.isChain_split.1 hs.chain).2, rfl, ?_,
        fun x hx => hs.mem x (by simp only [List.mem_append]; tauto)⟩).1.trans hq
      have := hs.last; rwa [List.getLast?_append_of_ne_nil _ (by simp)] at this
  refine ⟨⟨steps_move hc hs.1.chain, by simp [hs.1.first], by simp [hs.1.last], fun z hz => ?_⟩,
    fun s' hs' => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    refine ⟨mem_univ _, ?_⟩
    have := (hs.1.mem y hy).2
    simpa only [Rigid.allowed, mem_ofPred_eq, move, below_move hc, upto_move hc] using this
  · -- back to the old units
    have e (z : Knot) : move t c (move (-(t / c)) c⁻¹ z) = z := by
      refine Prod.ext ?_ rfl
      simp only [move]; field_simp; ring
    have e' (z : Knot) : move (-(t / c)) c⁻¹ (move t c z) = z := by
      refine Prod.ext ?_ rfl
      simp only [move]; field_simp; ring
    set s'' := s'.map (move (-(t / c)) c⁻¹) with hs''
    have e2 : s''.map (move t c) = s' := by
      rw [hs'', List.map_map]
      conv_rhs => rw [← List.map_id s']
      exact List.map_congr_left fun z _ => e z
    have h1 : Steps s'' := steps_move (inv_pos.2 hc) hs'.chain
    have hp'' : s''.head? = some p := by rw [hs'', List.head?_map, hs'.first]; simp [e']
    have hq'' : s''.getLast? = some q := by rw [hs'', List.getLast?_map, hs'.last]; simp [e']
    have h2 : ∀ z ∈ s'', below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 := by
      intro z hz
      have h3 : move t c z ∈ s' := by rw [← e2]; exact List.mem_map_of_mem hz
      have := (hs'.mem _ h3).2
      simpa only [Rigid.allowed, mem_ofPred_eq, move, below_move hc, upto_move hc] using this
    have h4 : IsSeg (knots univ X) p q s'' := ⟨h1, hp'', hq'', fun z hz => ⟨mem_univ _, h2 z hz⟩⟩
    have h5 : ∀ z ∈ s'', z.1 ∈ Icc a b := by
      obtain ⟨t', e3⟩ := List.head?_eq_some_iff.1 hp''
      intro z hz
      constructor
      · rw [e3] at hz h1
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hp
        · exact hp.trans ((List.pairwise_cons.1 (chain_iff.1 h1)).1 z hz).1.le
      · obtain ⟨u, v, e4⟩ := List.append_of_mem hz
        rw [e4] at h4
        refine (seg_le (q := q) (A := knots univ X) (s := v) (p := z)
          ⟨(List.isChain_split.1 h4.chain).2, rfl, ?_,
          fun x hx => h4.mem x (by simp only [List.mem_append]; tauto)⟩).1.trans hq
        have := h4.last; rwa [List.getLast?_append_of_ne_nil _ (by simp)] at this
    have h6 := hs.2 s'' ⟨h1, hp'', hq'', fun z hz => ⟨hI (h5 z hz), h2 z hz⟩⟩
    rw [loss_move h _ hs.1.chain (hin hs.1), loss_move h _ h1 h5, e2] at h6
    exact le_of_mul_le_mul_left h6 hc

/-- **A cut for `g` is a cut for `f`.** -/
theorem cuts_of_local (h : Scaled f g t c lo hi) (hg : Continuous g) (hX : Function.Injective X)
    (hI : Icc lo hi ⊆ D) (hcut : LocalCut g n (draw n fun i => t + c * X i) (t + c * lo)
      (t + c * hi) (t + c * p₀) (t + c * q₀) (t + c * τ)) : Cuts f D X lo hi p₀ q₀ τ := by
  have hc := h.pos
  have hY : Function.Injective fun i => t + c * X i := fun i j e => hX (by
    simpa [hc.ne'] using e)
  have hm {x y : ℝ} : t + c * x < t + c * y ↔ x < y := by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hc]
  have hm' {x y : ℝ} (h : x ≤ y) : t + c * x ≤ t + c * y := by gcongr
  refine ⟨⟨hm.1 hcut.1.1, hm.1 hcut.1.2⟩, fun a b h1 h2 h3 h4 s hs => ?_⟩
  have h5 := zoom_best h hI h1 h4 hs
  have hab : a < b := by linarith [hm.1 hcut.1.1, hm.1 hcut.1.2]
  simp only [move] at h5
  rw [← below_move hc t X a, ← below_move hc t X b] at h5
  obtain ⟨k1, k2⟩ := segMin hg hY h5 (hm.2 hab)
  obtain ⟨k3, e, he, k4⟩ := hcut.2 _ _ (hm' h1) (hm' h2) (hm' h3) (hm' h4) _ _ k1
  have k5 := k2 e he
  rw [k4, markNum, k3, ite_eq_right (by simp), below_move hc] at k5
  obtain ⟨z, hz, e1⟩ := List.mem_map.1 k5
  have e2 := congrArg Prod.fst e1
  have e3 := congrArg Prod.snd e1
  simp only [move] at e2 e3
  have e4 : z.1 = τ := by simpa [hc.ne'] using e2
  rwa [← e3, ← e4, Prod.mk.eta]

end TameBins.Gap
