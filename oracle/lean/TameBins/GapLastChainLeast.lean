module

public import TameBins.GapLastChainBest
import Mathlib.Tactic

/-!
# `ChainLeast`

The bounds for the least loss, and that it is analytic (Lemma 6 of
`oracle/notes/gap-critical-lean.md`).
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)
open FreeCuts (Knot loss)

variable {k : Kind} {f F : ℝ → ℝ} {R a b E : ℝ} {n j m : ℕ} {c : List ℕ} {s : List Knot}

theorem titu {u v p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (u + v) ^ 2 / (p + q) ≤ u ^ 2 / p + v ^ 2 / q := by
  rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u * q - v * p)]

namespace Prim
variable (h : Prim k f F R)
include h

theorem lower (hn : 0 < n) (hb : b ∈ zone R k) {a₀ : ℝ} (ha₀ : a₀ ∈ zone R k) :
    ∀ {c : List ℕ} {a m s}, a₀ ≤ a → IsList c a b m s →
      ((c.sum : ℝ) / n) ^ 2 / (b - a) - 2 * (c.sum / n) * f a₀ ≤ loss f n s
  | [], a, m, s, _, hs => by
    obtain ⟨rfl, rfl⟩ := isList_nil.1 hs
    simp [loss]
  | j :: c, a, m, s, ha, hs => by
    obtain ⟨x, t, h1, h2, rfl⟩ := isList_cons.1 hs
    have hxb := isList_le h2
    have ih := lower hn hb ha₀ (ha.trans h1.le) h2
    have haz := h.sub ha₀ hb ⟨ha, h1.le.trans hxb⟩
    have hxz := h.sub ha₀ hb ⟨ha.trans h1.le, hxb⟩
    have hl : loss f n ((a, m) :: t) = cost F (j / n) a x + loss f n t := by
      obtain ⟨t', rfl⟩ := isList_head h2
      rw [loss, h.binLoss_eq hn haz hxz h1]
    have hav := (h.av_mem haz hxz h1).2.trans (h.anti ha₀ haz ha)
    have hκ : (0 : ℝ) ≤ j / n := by positivity
    have h3 := mul_le_mul_of_nonneg_left hav hκ
    have h4 : ((j : ℝ) / n + c.sum / n) ^ 2 / (b - a) ≤
        ((j : ℝ) / n) ^ 2 / (x - a) + ((c.sum : ℝ) / n) ^ 2 / (b - x) := by
      rcases hxb.eq_or_lt with rfl | hlt
      · have : c = [] := by
          by_contra hc
          exact (isList_lt hc h2).false
        subst this
        simp
      · have := titu (u := (j : ℝ) / n) (v := c.sum / n) (sub_pos.2 h1) (sub_pos.2 hlt)
        rwa [show x - a + (b - x) = b - a by ring] at this
    rw [hl, List.sum_cons, Nat.cast_add, add_div]
    unfold cost
    linarith

theorem upper (hn : 0 < n) (hb : b ∈ zone R k) : ∀ {c : List ℕ}, c ≠ [] → (∀ j ∈ c, 0 < j) →
    ∀ {a m}, a ∈ zone R k → a < b →
      ∃ s, IsList c a b m s ∧ loss f n s ≤ ((c.sum : ℝ) / n) ^ 2 / (b - a)
  | [], h0, _, _, _, _, _ => absurd rfl h0
  | [j], _, _, a, m, ha, hab => by
    refine ⟨_, isList_cons.2 ⟨b, _, hab, isList_nil.2 ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    have h1 : 0 < av F a b := (h.pos hb).trans_le (h.av_mem ha hb hab).1
    have h2 : loss f n [(b, m + j)] = 0 := rfl
    rw [loss, h.binLoss_eq hn ha hb hab, h2, cost]
    have : 0 ≤ 2 * ((j : ℝ) / n) * av F a b := by positivity
    simp only [List.sum_cons, List.sum_nil, add_zero]
    linarith
  | j :: i :: c, _, hc, a, m, ha, hab => by
    have hba := sub_pos.2 hab
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hj : (0 : ℝ) < j := by exact_mod_cast hc j (by simp)
    have hi : 0 < (i :: c).sum := by
      have := hc i (by simp)
      simp only [List.sum_cons]; omega
    have hS : (0 : ℝ) < (i :: c).sum := by exact_mod_cast hi
    set S : ℝ := (((i :: c).sum : ℕ) : ℝ)
    set x := a + j * (b - a) / (j + S)
    have h1 : a < x := lt_add_of_pos_right _ (by positivity)
    have e1 : x - a = j * (b - a) / (j + S) := by simp only [x]; ring
    have e2 : b - x = S * (b - a) / (j + S) := by simp only [x]; field_simp; ring
    have h2 : x < b := sub_pos.1 (by rw [e2]; positivity)
    have hx := h.sub ha hb ⟨h1.le, h2.le⟩
    obtain ⟨t, h3, h4⟩ := upper hn hb (c := i :: c) (m := m + j) (by simp)
      (fun x hx => hc x (List.mem_cons_of_mem j hx)) hx h2
    refine ⟨_, isList_cons.2 ⟨x, t, h1, h3, rfl⟩, ?_⟩
    have hl : loss f n ((a, m) :: t) = cost F (j / n) a x + loss f n t := by
      obtain ⟨t', rfl⟩ := isList_head h3
      rw [loss, h.binLoss_eq hn ha hx h1]
    have h5 : 0 < av F a x := (h.pos hx).trans_le (h.av_mem ha hx h1).1
    have h6 : 0 ≤ 2 * ((j : ℝ) / n) * av F a x := by positivity
    have e3 : ((j : ℝ) / n) ^ 2 / (x - a) + (S / n) ^ 2 / (b - x) =
        (((j :: i :: c).sum : ℝ) / n) ^ 2 / (b - a) := by
      have : (((j :: i :: c).sum : ℕ) : ℝ) = j + S := by
        rw [List.sum_cons, Nat.cast_add]
      rw [this, e1, e2]
      field_simp
    rw [hl, ← e3, cost]
    linarith

/-- The chain from `a` to `b` gives the least loss. -/
theorem least_eq (hn : 0 < n) (hc : Full c) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b)
    (hz : (b, E) ∈ dom k f F R (rel n c)) (he : (state k f F R (rel n c) (b, E)).1 = a) :
    least f n c a b = total k f F R (rel n c) (b, E) ∧ ∀ m s, IsList c a b m s →
      total k f F R (rel n c) (b, E) ≤ loss f n s ∧
        (loss f n s = total k f F R (rel n c) (b, E) → s = build k f F R n c m (b, E)) := by
  have hcr := rel_pos hn hc.2
  have hne : rel n c ≠ [] := by simpa [rel] using hc.1
  obtain ⟨E', h1, h2, h3⟩ := h.best hn hb hc.1 hc.2 ha hab
  have : E' = E := by
    rcases lt_trichotomy E' E with h4 | h4 | h4
    · have := h.place_lt hb hcr hne h4 h1; linarith
    · exact h4
    · have := h.place_lt hb hcr hne h4 hz; linarith
  subst this
  obtain ⟨b1, b2⟩ := h.build_spec hn hc.2 (m := 0) hz
  rw [he] at b1
  refine ⟨IsLeast.csInf_eq ⟨⟨_, b1, b2⟩, ?_⟩, h3⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (h3 0 s hs).1

theorem least_anal (hn : 0 < n) (hc : Full c) (ha : a ∈ zone R k) (hb : b ∈ zone R k)
    (hab : a < b) : AnalyticAt ℝ (fun z : ℝ × ℝ => least f n c z.1 z.2) (a, b) := by
  have hcr := rel_pos hn hc.2
  have hne : rel n c ≠ [] := by simpa [rel] using hc.1
  obtain ⟨E, h1, h2, -⟩ := h.best hn hb hc.1 hc.2 ha hab
  obtain ⟨s1, s2, s3, -⟩ := h.state_anal hcr h1
  obtain ⟨x', e', d1, -, -, d4, -⟩ := h.moves hb hcr h1
  have hs : AnalyticAt ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) (E, b) := analyticAt_snd.prod analyticAt_fst
  have hΨ : AnalyticAt ℝ (fun z : ℝ × ℝ => (state k f F R (rel n c) z.swap).1) (E, b) :=
    analyticAt_fst.comp (AnalyticAt.comp (g := state k f F R (rel n c)) (f := Prod.swap) s1 hs)
  obtain ⟨g, g1, g2, g3⟩ := solve hΨ d1 (d4 hne).ne'
  simp only [Prod.swap_prod_mk, h2] at g1 g2 g3
  let P : ℝ × ℝ → ℝ × ℝ := fun z => (z.2, g z)
  have hP : AnalyticAt ℝ P (a, b) := analyticAt_snd.prod g1
  have hPe : P (a, b) = (b, E) := Prod.ext rfl g2
  have hT : AnalyticAt ℝ (total k f F R (rel n c)) (P (a, b)) := by rw [hPe]; exact s2
  refine (hT.comp hP).congr ?_
  have t1 : Tendsto P (𝓝 (a, b)) (𝓝 (b, E)) := hPe ▸ hP.continuousAt.tendsto
  filter_upwards [g3, t1.eventually s3,
    (continuous_fst.tendsto ((a, b) : ℝ × ℝ)).eventually (isOpen_zone.mem_nhds ha),
    (continuous_snd.tendsto ((a, b) : ℝ × ℝ)).eventually (isOpen_zone.mem_nhds hb),
    (isOpen_lt continuous_fst continuous_snd).mem_nhds (show (a, b).1 < (a, b).2 from hab)]
    with z z1 z2 z3 z4 z5
  exact (h.least_eq hn hc z3 z4 z5 z2 z1).1.symm

end Prim

end Chain

/-- **The least loss for given contents.** -/
theorem chainLeast : ChainLeast := by
  intro k f R n c hN hn hc
  obtain ⟨F, h⟩ := Chain.exists_prim hN
  refine ⟨fun z hz => h.least_anal hn hc hz.1 hz.2.1 hz.2.2, fun a ha b hb hab => ?_⟩
  obtain ⟨E, h1, h2, -⟩ := h.best hn hb hc.1 hc.2 ha hab
  obtain ⟨e, h3⟩ := h.least_eq hn hc ha hb hab h1 h2
  have hb' (m : ℕ) := h.build_spec hn hc.2 (m := m) h1
  simp only [h2] at hb'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hba := sub_pos.2 hab
  have e1 : (c.sum : ℝ) ^ 2 / (n ^ 2 * (b - a)) = ((c.sum : ℝ) / n) ^ 2 / (b - a) := by field_simp
  rw [e, e1]
  refine ⟨fun m s hs => (h3 m s hs).1, fun m => ⟨_, hb' m, fun s hs => (h3 m s hs.1).2 hs.2⟩,
    fun m s hs hst => ?_, ?_, ?_⟩
  · obtain ⟨E', q1, q2, q3, -⟩ := h.stationary hn hb hc.1 hc.2 ha hs hst
    rw [q2, (h.build_spec hn hc.2 (m := m) q1).2, ← e, (h.least_eq hn hc ha hb hab q1 q3).1]
  · have := h.lower hn hb ha le_rfl (hb' 0).1
    rw [(hb' 0).2] at this
    refine le_trans (le_of_eq ?_) this
    ring
  · obtain ⟨s, q1, q2⟩ := h.upper hn hb hc.1 hc.2 (m := 0) ha hab
    exact ((h3 0 s q1).1).trans q2

end TameBins.Last
