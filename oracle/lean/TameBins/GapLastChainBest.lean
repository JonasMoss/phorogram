module

public import TameBins.GapLastChain
import Mathlib.Tactic

/-!
# The chain has the least loss

`Prim.best` and `chainLeast : ChainLeast` (Lemma 6 of `oracle/notes/gap-critical-lean.md`).
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)
open FreeCuts (Knot loss)

variable {k : Kind} {f F : ℝ → ℝ} {R a b E κ : ℝ} {n j m : ℕ} {c : List ℕ} {s : List Knot}

theorem large_ht {H u v e : ℝ} (h : 2 * u + 1 + |e| ≤ H) (hu : 0 < u) (hv : v ≤ u) :
    1 + |e| ≤ H * (H - 2 * v) ∧ 0 < H := by
  have h0 := abs_nonneg e
  have h1 : 1 ≤ H := by linarith
  have h2 : 1 + |e| ≤ H - 2 * v := by linarith
  have h3 : 1 * (1 + |e|) ≤ H * (H - 2 * v) := by gcongr
  exact ⟨by linarith, by linarith⟩

namespace Prim
variable (h : Prim k f F R)
include h

/-- The energy at the left end of a chain with a second place `x` is at least `(κ/(b-a))²`. -/
theorem state_ge (_ : b ∈ zone R k) {c : List ℝ} (hc : ∀ x ∈ κ :: c, 0 < x)
    (hz : (b, E) ∈ dom k f F R (κ :: c)) :
    (state k f F R (κ :: c) (b, E)).1 < b ∧
      κ / (b - (state k f F R (κ :: c) (b, E)).1) ≤ √(state k f F R (κ :: c) (b, E)).2 := by
  have hκ := hc κ List.mem_cons_self
  have hc' := fun x hx => hc x (List.mem_cons_of_mem κ hx)
  obtain ⟨s1, s2, s3⟩ := root_spec hz.2
  have hle : (state k f F R c (b, E)).1 ≤ b := by
    clear s1 s2 s3
    revert hz
    generalize hE : E = E'
    clear hE
    intro hz
    have key : ∀ {c : List ℝ}, (b, E') ∈ dom k f F R c → (state k f F R c (b, E')).1 ≤ b := by
      intro c
      induction c with
      | nil => exact fun _ => le_rfl
      | cons x c ih => exact fun hz => (root_spec hz.2).2.1.le.trans (ih hz.1)
    exact key hz.1
  refine ⟨s2.trans_le hle, Real.le_sqrt_of_sq_le ?_⟩
  refine le_trans ?_ (h.El_ge hκ s1 hz.2.1 s2)
  have : 0 < (state k f F R c (b, E)).1 - root k f F R κ (state k f F R c (b, E)) := sub_pos.2 s2
  have h1 : 0 < b - root k f F R κ (state k f F R c (b, E)) := by linarith
  simp only [state, step, ht]
  gcongr

/-- There is a chain with one more bin to the left. -/
theorem exists_cross (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b)
    {κ' : ℝ} {c : List ℝ} (hc : ∀ x ∈ κ' :: c, 0 < x) {e₀ : ℝ}
    (h0 : (b, e₀) ∈ dom k f F R (κ' :: c)) (h1 : (state k f F R (κ' :: c) (b, e₀)).1 = a)
    (hx : ∀ x ∈ Ioo a b, ∃ E, (b, E) ∈ dom k f F R (κ' :: c) ∧
      (state k f F R (κ' :: c) (b, E)).1 = x)
    {N N' : ℝ → ℝ} (hN : ∀ E, N E = (state k f F R (κ' :: c) (b, E)).2 -
      Er f F κ a (state k f F R (κ' :: c) (b, E)).1)
    (d1 : ∀ s > e₀, HasDerivAt N (N' s) s) (d2 : ∀ s > e₀, N s = 0 → 0 < N' s) :
    ∃ e₁ > e₀, N e₁ = 0 := by
  have hs := h.sub ha hb
  have hfa := h.pos ha
  -- a point with `N < 0`
  have hlow : ∃ e > e₀, N e < 0 := by
    obtain ⟨x', e', m1, m2, -⟩ := h.moves hb hc h0
    have t1 : Tendsto (fun E => (state k f F R (κ' :: c) (b, E)).1 - a) (𝓝[>] e₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (m1.continuousAt.tendsto.sub_const a).mono_left (nhdsWithin_le_nhds (s := Ioi e₀))
        rwa [h1, sub_self] at this
      · filter_upwards [self_mem_nhdsWithin] with E hE
        have := h.place_lt hb hc (by simp) hE h0
        rw [h1] at this
        exact sub_pos.2 this
    have t2 : Tendsto (fun E => ht κ a (state k f F R (κ' :: c) (b, E)).1) (𝓝[>] e₀) atTop := by
      simpa [ht, div_eq_mul_inv] using! (tendsto_inv_nhdsGT_zero.comp t1).const_mul_atTop hκ
    have t3 := (m2.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi e₀))).eventually (gt_mem_nhds (lt_add_one _))
    set e := (state k f F R (κ' :: c) (b, e₀)).2
    obtain ⟨E, h2, h4⟩ := ((t2.eventually_ge_atTop (2 * f a + 1 + |e|)).and
      (t3.and self_mem_nhdsWithin)).exists
    have h4' : e₀ < E := h4.2
    have h5 := h.dom_up hb hc h4'.le h0
    have h6 : a < (state k f F R (κ' :: c) (b, E)).1 := h1 ▸ h.place_lt hb hc (by simp) h4' h0
    have h7 := (h.state_anal hc h5).2.2.2
    refine ⟨E, h4', ?_⟩
    rw [hN]
    have h8 := (h.av_mem ha h7 h6).2
    have h9 := h.pos h7
    have h10 : e < e + 1 := lt_add_one e
    have h11 : (state k f F R (κ' :: c) (b, E)).2 < e + 1 := h4.1
    unfold Er
    obtain ⟨h12, h13⟩ := large_ht h2 hfa h8
    have h14 := mul_pos h13 h9
    linarith [le_abs_self e]
  -- a point with `N > 0`
  have hhigh : ∃ e > e₀, 0 < N e := by
    have hκ' := hc κ' List.mem_cons_self
    set H₀ := κ / ((b - a) / 2)
    have hba := sub_pos.2 hab
    have hH : 0 < H₀ := by positivity
    set B := H₀ ^ 2 + 2 * H₀ * f a + 1
    have hB : 0 < B := by positivity
    set x := max ((a + b) / 2) (b - κ' / B)
    have x1 : (a + b) / 2 ≤ x := le_max_left _ _
    have x2 : x < b := max_lt (by linarith) (sub_lt_self _ (by positivity))
    have x3 : b - x ≤ κ' / B := by linarith [le_max_right ((a + b) / 2) (b - κ' / B)]
    have x4 : a < x := by linarith
    have hxz := hs ⟨x4.le, x2.le⟩
    obtain ⟨E, h2, h3⟩ := hx x ⟨x4, x2⟩
    have h4 : e₀ < E := by
      by_contra! hle
      rcases hle.eq_or_lt with rfl | hlt
      · linarith
      · have := h.place_lt hb hc (by simp) hlt h2; linarith
    refine ⟨E, h4, ?_⟩
    have h5 := (h.state_ge hb hc h2).2
    rw [h3] at h5
    have h6 : B ≤ κ' / (b - x) := by
      rw [le_div_iff₀ (sub_pos.2 x2)]
      calc B * (b - x) ≤ B * (κ' / B) := by gcongr
        _ = κ' := by field_simp
    have h7 : B ^ 2 ≤ (state k f F R (κ' :: c) (b, E)).2 :=
      Real.le_sqrt' hB |>.1 (h6.trans h5)
    have h8 : ht κ a x ≤ H₀ := by
      unfold ht; simp only [H₀]; gcongr; linarith
    have h9 := ht_pos hκ x4
    have h10 := h.pos (h.sub ha hb ⟨x4.le, x2.le⟩)
    have h11 : 0 < av F a x := h10.trans_le (h.av_mem ha hxz x4).1
    have h12 := h.anti ha hxz x4.le
    rw [hN, h3]
    have h13 : Er f F κ a x ≤ H₀ ^ 2 + 2 * H₀ * f a := by
      have : 0 ≤ 2 * ht κ a x * av F a x := by positivity
      have : ht κ a x ^ 2 ≤ H₀ ^ 2 := by gcongr
      have : 2 * ht κ a x * f x ≤ 2 * H₀ * f a := by gcongr
      unfold Er; linarith
    have h14 : 1 ≤ B := by simp only [B]; have : 0 < H₀ ^ 2 + 2 * H₀ * f a := by positivity
                           linarith
    have : B ≤ B ^ 2 := by nlinarith
    simp only [B] at this h7
    linarith
  obtain ⟨u, u1, u2⟩ := hlow
  obtain ⟨v, v1, v2⟩ := hhigh
  have huv : u < v := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith
    · have := up_pos hlt (fun x hx => d1 x (lt_of_lt_of_le v1 hx.1))
        (fun x hx => d2 x (lt_of_lt_of_le v1 hx.1)) v2.le
      linarith
  obtain ⟨e, he, h2⟩ := intermediate_value_Ioo huv.le
    (fun x hx => (d1 x (lt_of_lt_of_le u1 hx.1)).continuousAt.continuousWithinAt) ⟨u2, v2⟩
  exact ⟨e, lt_trans u1 he.1, h2⟩

/-- **The chain between two places.** It exists, and its loss is less than that of all other lists
with the same contents. -/
theorem best (hn : 0 < n) (hb : b ∈ zone R k) : ∀ {c : List ℕ}, c ≠ [] → (∀ j ∈ c, 0 < j) →
    ∀ {a}, a ∈ zone R k → a < b → ∃ E, (b, E) ∈ dom k f F R (rel n c) ∧
      (state k f F R (rel n c) (b, E)).1 = a ∧ ∀ m s, IsList c a b m s →
        total k f F R (rel n c) (b, E) ≤ loss f n s ∧
        (loss f n s = total k f F R (rel n c) (b, E) → s = build k f F R n c m (b, E))
  | [], h0, _, _, _, _ => absurd rfl h0
  | [j], _, hc, a, ha, hab => by
    have hκ := rel_pos hn hc (j / n) (by simp [rel])
    have hr := h.root_eq hκ hb ha hab rfl
    refine ⟨Er f F (j / n) a b, ⟨hb, hb, a, ha, hab, rfl⟩, hr, fun m s hs => ?_⟩
    obtain ⟨x, t, h1, h2, rfl⟩ := isList_cons.1 hs
    obtain ⟨rfl, rfl⟩ := isList_nil.1 h2
    have e : total k f F R (rel n [j]) (x, Er f F (j / n) a x) = loss f n [(a, m), (x, m + j)] := by
      simp only [rel, List.map_cons, List.map_nil, total, state, hr, loss, h.binLoss_eq hn ha hb h1]
    refine ⟨e.le, fun _ => ?_⟩
    simp only [build, rel, List.map_cons, List.map_nil, state, step, hr]
  | j :: i :: c, _, hc, a, ha, hab => by
    have hκ := rel_pos hn hc (j / n) (by simp [rel])
    have hc' := fun x hx => hc x (List.mem_cons_of_mem j hx)
    have hcr := rel_pos hn hc'
    have hne : rel n (i :: c) ≠ [] := by simp [rel]
    have ih {x} (hx : x ∈ Ico a b) := best hn hb (c := i :: c) (by simp) hc'
      (h.sub ha hb ⟨hx.1, hx.2.le⟩) hx.2
    obtain ⟨e₀, d0, p0, -⟩ := ih ⟨le_rfl, hab⟩
    have hd (t) (ht : t > e₀) := h.dom_up hb hcr (le_of_lt ht) d0
    have hp (t) (ht : t > e₀) : a < (state k f F R (rel n (i :: c)) (b, t)).1 :=
      p0 ▸ h.place_lt hb hcr hne ht d0
    have hz (t) (ht : t > e₀) := (h.state_anal hcr (hd t ht)).2.2.2
    choose! x' e' d using fun t (ht : t > e₀) => h.moves hb hcr (hd t ht)
    let N : ℝ → ℝ := fun t => (state k f F R (rel n (i :: c)) (b, t)).2 -
      Er f F (j / n) a (state k f F R (rel n (i :: c)) (b, t)).1
    let W : ℝ → ℝ := fun t => cost F (j / n) a (state k f F R (rel n (i :: c)) (b, t)).1 +
      total k f F R (rel n (i :: c)) (b, t)
    have d1 (t) (ht : t > e₀) : HasDerivAt N (e' t - slope f F (j / n) a
        (state k f F R (rel n (i :: c)) (b, t)).1 * x' t) t :=
      ((d t ht).2.1.sub (h.der_Er (κ := j / n) ha (hz t ht) (hp t ht) (hasDerivAt_const t a)
        (d t ht).1 rfl rfl)).congr_deriv (by ring)
    have d2 (t) (ht : t > e₀) (h0 : N t = 0) := h.up (e' := e' t) (x' := x' t) hκ ha (hz t ht)
      (hp t ht) (by rw [← sub_eq_zero.1 h0]; exact (d t ht).2.2.1)
    have d3 (t) (ht : t > e₀) : HasDerivAt W (N t * x' t) t :=
      ((h.der_cost (κ := j / n) ha (hz t ht) (hp t ht) (hasDerivAt_const t a) (d t ht).1 rfl
        rfl).add (d t ht).2.2.2.2).congr_deriv (by simp only [N]; ring)
    obtain ⟨e₁, g1, g2⟩ := h.exists_cross hκ ha hb hab hcr d0 p0 (fun x hx => by
      obtain ⟨E, q1, q2, -⟩ := ih ⟨hx.1.le, hx.2⟩
      exact ⟨E, q1, q2⟩) (fun _ => rfl) d1 d2
    have hg : state k f F R (rel n (i :: c)) (b, e₁) =
        ((state k f F R (rel n (i :: c)) (b, e₁)).1,
          Er f F (j / n) a (state k f F R (rel n (i :: c)) (b, e₁)).1) :=
      Prod.ext rfl (sub_eq_zero.1 g2)
    have hr : root k f F R (j / n) (state k f F R (rel n (i :: c)) (b, e₁)) = a := by
      rw [hg]; exact h.root_eq hκ (hz e₁ g1) ha (hp e₁ g1) rfl
    have hst : (state k f F R (rel n (j :: i :: c)) (b, e₁)).1 = a := hr
    have hW : total k f F R (rel n (j :: i :: c)) (b, e₁) = W e₁ := by
      change cost F (j / n) (root k f F R (j / n) (state k f F R (rel n (i :: c)) (b, e₁))) _ + _ = _
      rw [hr]
      rfl
    refine ⟨e₁, ⟨hd e₁ g1, ?_⟩, hst, fun m s hs => ?_⟩
    · change state k f F R (rel n (i :: c)) (b, e₁) ∈ _
      rw [hg]
      exact ⟨hz e₁ g1, a, ha, hp e₁ g1, rfl⟩
    obtain ⟨x, t, h1, h2, rfl⟩ := isList_cons.1 hs
    have hxb := isList_lt (by simp) h2
    obtain ⟨E, q1, q2, q3⟩ := ih ⟨h1.le, hxb⟩
    obtain ⟨q4, q5⟩ := q3 _ t h2
    have hE : e₀ < E := by
      by_contra! hle
      rcases hle.eq_or_lt with rfl | hlt
      · linarith
      · have := h.place_lt hb hcr hne hlt q1; linarith
    have hl : loss f n ((a, m) :: t) = cost F (j / n) a x + loss f n t := by
      obtain ⟨t', rfl⟩ := isList_head h2
      rw [loss, h.binLoss_eq hn ha (h.sub ha hb ⟨h1.le, hxb.le⟩) h1]
    have hWE : W E = cost F (j / n) a x + total k f F R (rel n (i :: c)) (b, E) := by
      simp only [W, q2]
    rw [hW, hl]
    rcases eq_or_ne E e₁ with rfl | hne'
    · refine ⟨by rw [hWE]; linarith, fun e => ?_⟩
      rw [hWE] at e
      rw [build, hst, ← q5 (by linarith)]
    · have := valley d1 d2 d3 (fun t ht => (d t ht).2.2.2.1 hne) g1 g2 hE hne'
      exact ⟨by linarith, fun e => by linarith⟩

end Prim
end TameBins.Last.Chain
