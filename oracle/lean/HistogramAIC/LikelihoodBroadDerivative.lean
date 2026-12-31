module
public import HistogramAIC.LikelihoodBroadApprox
import Mathlib.Tactic

/-! Freezing the coordinates in the broad likelihood derivative.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad


variable {n m c : ℕ} {X : Sample n} {l r d x y J B D τ s L : ℝ}

theorem relative_change {f g : ℝ → ℝ} (hL : 0 ≤ L) (small : L*τ ≤ 1/2)
    (df : ∀ t ∈ Icc (-τ) τ, HasDerivAt f (g t) t)
    (bd : ∀ t ∈ Icc (-τ) τ, |g t| ≤ L*f t)
    (pos : ∀ t, 0 < f t) (hs : s ∈ Icc (-τ) τ) :
    |f s-f 0| ≤ 2*L*τ*f 0 ∧ |g s/f s-g s/f 0| ≤ 2*L^2*τ := by
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [hs.1,hs.2]
  have hc : ContinuousOn f (Icc (-τ) τ) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  obtain ⟨u,hu,top⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hc
  have hb (t : ℝ) (ht : t ∈ Icc (-τ) τ) : ‖g t‖ ≤ L*f u := by
    rw [Real.norm_eq_abs]
    exact (bd t ht).trans (mul_le_mul_of_nonneg_left (top ht) hL)
  have aux (t : ℝ) (ht : t ∈ Icc (-τ) τ) : |f t-f 0| ≤ L*τ*f u := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (df z hz).hasDerivWithinAt) hb (convex_Icc _ _) h0 ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht)
      (mul_nonneg hL (pos u).le))).trans_eq (by ring)
  have hu' : f u ≤ 2*f 0 := by
    linarith [(abs_le.mp (aux u hu)).2,mul_le_mul_of_nonneg_right small (pos u).le]
  have hw := (aux s hs).trans ((mul_le_mul_of_nonneg_left hu' (mul_nonneg hL h0.2)).trans_eq
    (show L*τ*(2*f 0) = 2*L*τ*f 0 by ring))
  refine ⟨hw,?_⟩
  rw [show g s/f s-g s/f 0 = g s/f s*((f 0-f s)/f 0) by
    have := pos 0; have := pos s; field_simp,abs_mul,abs_div,abs_div,
    abs_of_pos (pos s),abs_of_pos (pos 0),abs_sub_comm (f 0)]
  exact (mul_le_mul ((div_le_iff₀ (pos s)).mpr (bd s hs))
    ((div_le_iff₀ (pos 0)).mpr hw) (div_nonneg (abs_nonneg _) (pos 0).le) hL).trans_eq (by ring)

theorem Ordered.cut_rank (h : Ordered X l) (hx : x ∈ Icc l r) (a : allowed X l r x) :
    ∃ u ≤ binCount X l r+1, pos X l r (binCount X l r) u = x := by
  rcases a with rfl|rfl|⟨i,rfl⟩
  · exact ⟨0,Nat.zero_le _,rfl⟩
  · exact ⟨_,le_rfl,by simp [pos,vertex,atNode]⟩
  have hi := (h.rank i r).mpr hx.2
  exact ⟨i.val+1,by omega,h.vertex_eq i hi⟩

def speedAt (T : Transport n) (X : Sample n) : Map :=
  fun t z => T.velocity (T.points X t,T.motion X t z)

variable [NeZero n]

theorem Controlled.cut_speed (ord : Ordered X l) (hlr : l ≤ r) (hd : 0 < d)
    (ctrl : Controlled (plan n (binCount X l r) m c) X hlr hd D τ)
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r)
    (a : allowed X l r x) (b : allowed X l r y) (hs : s ∈ Icc (-τ) τ) :
    let T := choose m c hlr hd X
    |speedAt T X s y-speedAt T X s x| ≤ D/d*(n/2)*(T.motion X s y-T.motion X s x) := by
  intro T
  let N := binCount X l r
  let p := plan n N m c
  obtain ⟨u,_,hu⟩ := ord.cut_rank ⟨hx,hxy.le.trans hy⟩ a
  obtain ⟨v,hv,he⟩ := ord.cut_rank ⟨hx.trans hxy.le,hy⟩ b
  have huv : u ≤ v := le_of_not_gt fun h =>
    hxy.not_ge (he.symm.trans_le ((pos_mono hlr ord.mono N h.le).trans_eq hu))
  have hm : Monotone (T.points X s) := by
    rw [← T.sample_eq]
    exact (T.mono X s).monotone.comp ord.mono
  have hp (t : ℕ) : pos (T.points X s) l r N t = T.motion X s (pos X l r N t) :=
    node_motion p X hlr hd _ s
  have h := ranks_bound (count_le X l r) hlr hm hd (ctrl s hs) huv hv
  change |field p l r d (T.points X s,pos (T.points X s) l r N v) -
    field p l r d (T.points X s,pos (T.points X s) l r N u)| ≤
      D/d*(n/2)*(pos (T.points X s) l r N v-pos (T.points X s) l r N u) at h
  rw [hp,hp] at h
  exact (by rw [← hu,← he]; exact h)

def stretch (n : ℕ) (d B D τ : ℝ) := (D+36*B*τ)/d*(n/2)

theorem Initial.cut_change (ord : Ordered X l) (hlr : l ≤ r) (hd : 0 < d)
    (init : Initial (plan n (binCount X l r) m c) X l r B D)
    (small : 18*τ ≤ 1) (budget : (D+36*B*τ)/d*τ ≤ 1/(n:ℝ))
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r)
    (a : allowed X l r x) (b : allowed X l r y) (hs : s ∈ Icc (-τ) τ) :
    let T := choose m c hlr hd X
    let L := stretch n d B D τ
    let w := T.motion X s y-T.motion X s x
    let g := speedAt T X s y-speedAt T X s x
    |w-(y-x)| ≤ 2*L*τ*(y-x) ∧ |g/w-g/(y-x)| ≤ 2*L^2*τ := by
  intro T L
  have ctrl := init.controlled ord.mono hlr hd small
  have hL : 0 ≤ L := mul_nonneg (div_nonneg ((abs_nonneg _).trans (ctrl s hs 0)) hd.le)
    (by positivity)
  have hτ : L*τ ≤ 1/2 := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    unfold L stretch
    linarith [(le_div_iff₀ hn).mp budget]
  have h := relative_change (f:=fun t => T.motion X t y-T.motion X t x)
    (g:=fun t => speedAt T X t y-speedAt T X t x) hL hτ
    (fun t _ => (T.deriv X y t).fun_sub (T.deriv X x t))
    (fun _ ht => ctrl.cut_speed ord hlr hd hx hxy hy a b ht)
    (fun t => sub_pos.mpr (T.mono X t hxy)) hs
  rw [T.zero,T.zero] at h
  exact h

omit [NeZero n] in
theorem freeze_slope {φ v : Map} {U A E : ℝ}
    (unit : ∀ z ∈ Icc x y, 0 ≤ z ∧ 0 ≤ φ s z)
    (hxy : x ≤ y) (speed : ∀ z ∈ Icc x y, |v s z| ≤ U)
    (shift : ∀ z ∈ Icc x y, |φ s z-z| ≤ A)
    (ratio : |(v s y-v s x)/(φ s y-φ s x) - (v s y-v s x)/(y-x)| ≤ E) :
    |slope X φ v x y s-slope X (fun _ => id) v x y s| ≤
      (binCount X x y:ℝ)*E + 2*n*(A*U) + (binCount X x y:ℝ)*(4*(A*U)) := by
  have bd (z) (hz : z ∈ Icc x y) :
      |(density (φ s z)-density z)*v s z| ≤ A*U := by
    rw [abs_mul,show density (φ s z)-density z = φ s z-z by unfold density; ring]
    exact mul_le_mul (shift z hz) (speed z hz) (abs_nonneg _) ((abs_nonneg _).trans (shift z hz))
  let f := fun z => v s z/density (φ s z)-v s z/density z
  have hf (z) (hz : z ∈ Ioc x y) : |f z| ≤ 4*(A*U) := by
    have hi := Ioc_subset_Icc_self hz
    have ha : 1/2 ≤ density z := by unfold density; linarith [(unit z hi).1]
    have hb : 1/2 ≤ density (φ s z) := by unfold density; linarith [(unit z hi).2]
    have pa : 0 < density z := by linarith
    have pb : 0 < density (φ s z) := by linarith
    have eq : f z * (density z*density (φ s z)) =
        -((density (φ s z)-density z)*v s z) := by unfold f; field_simp; ring
    have h := congrArg abs eq
    rw [abs_mul,abs_neg,abs_of_pos (mul_pos pa pb)] at h
    have hp := mul_le_mul ha hb (by norm_num) pa.le
    linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (f z)),bd z hi]
  have ho := observed_bound X hf
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp ratio).1
    (Nat.cast_nonneg (α:=ℝ) (binCount X x y))
  have hc' := mul_le_mul_of_nonneg_left (abs_le.mp ratio).2
    (Nat.cast_nonneg (α:=ℝ) (binCount X x y))
  have hb (z) (hz : z ∈ Icc x y) := abs_le.mp (show
      |(n:ℝ)*((density (φ s z)-density z)*v s z)| ≤ n*(A*U) by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (bd z hz) (Nat.cast_nonneg _))
  have hx := hb x ⟨le_rfl,hxy⟩
  have hy := hb y ⟨hxy,le_rfl⟩
  have eq : (∑ i, if X i ∈ Ioc x y then f (X i) else 0) =
      (∑ i, if X i ∈ Ioc x y then v s (X i)/density (φ s (X i)) else 0) -
      (∑ i, if X i ∈ Ioc x y then v s (X i)/density (X i) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [f]
  rw [eq] at ho
  simp only [slope,id_eq]
  apply abs_le.mpr
  constructor <;> linarith only [hc,hc',hx.1,hx.2,hy.1,hy.2,(abs_le.mp ho).1,(abs_le.mp ho).2]

def freezeCost (n k : ℕ) (L B τ : ℝ) := 2*k*L^2*τ + 24*n*B^2*τ

theorem Initial.freeze (ord : Ordered X l) (hlr : l ≤ r) (hd : 0 < d)
    (init : Initial (plan n (binCount X l r) m c) X l r B D)
    (small : 18*τ ≤ 1) (budget : (D+36*B*τ)/d*τ ≤ 1/(n:ℝ))
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r)
    (a : allowed X l r x) (b : allowed X l r y) (hs : s ∈ Icc (-τ) τ) :
    let T := choose m c hlr hd X
    let v := speedAt T X
    |Variation.slope X (T.motion X) v x y s-Variation.slope X (fun _ => id) v x y s| ≤
      freezeCost n (binCount X x y) (stretch n d B D τ) B τ := by
  intro T v
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [hs.1,hs.2]
  have hb := init.nonneg
  have bd (t : ℝ) (ht : t ∈ Icc (-τ) τ) (z : ℝ) : |v t z| ≤ 2*B :=
    init.velocity_bound ord.mono hlr hd small ht _
  have shift (z : ℝ) : |T.motion X s z-z| ≤ 2*B*τ := by
    have df (u : ℝ) (_ : u ∈ Icc (-τ) τ) :=
      (T.deriv X z u).hasDerivWithinAt (s:=Icc (-τ) τ)
    have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df
      (fun u hu => by rw [Real.norm_eq_abs]; exact bd u hu z)
      (convex_Icc _ _) h0 hs
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,T.zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity))
  have unit (z) (hz : z ∈ Icc x y) : 0 ≤ z ∧ 0 ≤ T.motion X s z := by
    have hl := hx.trans hz.1
    have eq : T.motion X s l = l := fixed _ hlr hd X (.inl le_rfl) _
    exact ⟨init.left.trans hl,init.left.trans (eq.symm.trans_le ((T.mono X s).monotone hl))⟩
  have ratio := (init.cut_change ord hlr hd small budget hx hxy hy a b hs).2
  apply (freeze_slope (X:=X) (v:=v) unit hxy.le (fun z _ => bd s hs z)
    (fun z _ => shift z) ratio).trans
  have hn : (binCount X x y:ℝ) ≤ n := by exact_mod_cast count_le X x y
  have ht := h0.2
  unfold freezeCost
  linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ B^2*τ by positivity)]

open PoissonGrid Rate

theorem Ready.freeze {h : Sizes n} (ready : Ready n h.floor_pos X)
    (i : Fin (Pair.joins n+1)) :
    let Y := decode n (record i (draw n X))
    let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le h.floor_pos Y
    let v := speedAt T Y
    let L := stretch n (floorWeight n) (amplitude n) (increment n) (duration n)
    ∀ x y, start i ≤ x → x < y → y ≤ stop i →
      allowed Y (start i) (stop i) x → allowed Y (start i) (stop i) y →
      ∀ s ∈ Icc (-(duration n)) (duration n),
        |slope Y (T.motion Y) v x y s-slope Y (fun _ => id) v x y s| ≤
          freezeCost n (binCount Y x y) L (amplitude n) (duration n) := by
  intro Y T v L x y hx hxy hy a b s hs
  exact (ready i).1.freeze (decoded n i _) ((equal_blocks _).2 i).le h.floor_pos
    h.short h.budget hx hxy hy a b hs
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
