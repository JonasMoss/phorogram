module

public import TameBins.GapLastChainMove
public import TameBins.GapLastChainTools
import Mathlib.Tactic

/-!
# Chains of bins

Section 3 of `oracle/notes/gap-critical-lean.md`. From the state `(x,E)` at the right end of a bin
with the content `κ`, `step` gives the state at the left end, where `E_r = E`. `state c (b,E)` is the
state at the left end of a chain with the contents `c` and the right end `b`, and `total` is its
loss. The states for which the chain exists are `dom c`. This set is open, it is closed under larger
energies (`dom_up`), and the chain moves to the right if `E` grows (`moves`).
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)

variable {k : Kind} {f F : ℝ → ℝ} {R κ a b x E t : ℝ} {c : List ℝ} {z : ℝ × ℝ}

/-- The states that have a bin with the content `κ` to the left. -/
def gate (k : Kind) (f F : ℝ → ℝ) (R κ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ zone R k ∧ ∃ a ∈ zone R k, a < z.1 ∧ Er f F κ a z.1 = z.2}

open scoped Classical in
/-- The left end of the bin with the state `z` at the right end. -/
def root (k : Kind) (f F : ℝ → ℝ) (R κ : ℝ) (z : ℝ × ℝ) : ℝ :=
  if h : ∃ a ∈ zone R k, a < z.1 ∧ Er f F κ a z.1 = z.2 then h.choose else 0

def step (k : Kind) (f F : ℝ → ℝ) (R κ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (root k f F R κ z, El f F κ (root k f F R κ z) z.1)

def state (k : Kind) (f F : ℝ → ℝ) (R : ℝ) : List ℝ → ℝ × ℝ → ℝ × ℝ
  | [], z => z
  | κ :: c, z => step k f F R κ (state k f F R c z)

def total (k : Kind) (f F : ℝ → ℝ) (R : ℝ) : List ℝ → ℝ × ℝ → ℝ
  | [], _ => 0
  | κ :: c, z => cost F κ (root k f F R κ (state k f F R c z)) (state k f F R c z).1 +
      total k f F R c z

def dom (k : Kind) (f F : ℝ → ℝ) (R : ℝ) : List ℝ → Set (ℝ × ℝ)
  | [] => {z | z.1 ∈ zone R k}
  | κ :: c => {z | z ∈ dom k f F R c ∧ state k f F R c z ∈ gate k f F R κ}

theorem isOpen_zone : IsOpen (zone R k) := by
  cases k
  exacts [isOpen_Ioo, isOpen_Ioi]

namespace Prim
variable (h : Prim k f F R)
include h

/-! ## Derivatives -/

section
variable {u v : ℝ → ℝ} {u' v' : ℝ} (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b)
  (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (eu : u t = a) (ev : v t = b)
include ha hb hab hu hv eu ev

omit h ha hb in
theorem der_ht : HasDerivAt (fun t => ht κ (u t) (v t)) (ht κ a b / (b - a) * (u' - v')) t := by
  subst eu ev
  have := (sub_pos.2 hab).ne'
  refine (((hasDerivAt_const t κ).div (hv.sub hu) this)).congr_deriv ?_
  simp only [ht, Pi.sub_apply]
  field_simp
  ring

theorem der_av : HasDerivAt (fun t => av F (u t) (v t))
    (((f b - av F a b) * v' + (av F a b - f a) * u') / (b - a)) t := by
  subst eu ev
  have := (sub_pos.2 hab).ne'
  refine ((((h.der _ hb).comp t hv).sub ((h.der _ ha).comp t hu)).div (hv.sub hu) this).congr_deriv ?_
  simp only [av, Pi.sub_apply, Function.comp_apply]
  field_simp
  ring

theorem der_Er : HasDerivAt (fun t => Er f F κ (u t) (v t))
    ((El f F κ a b + Er f F κ a b) / (b - a) * u' + slope f F κ a b * v') t := by
  have d1 := der_ht (κ := κ) hab hu hv eu ev
  have d2 := h.der_av ha hb hab hu hv eu ev
  have d3 : HasDerivAt (fun t => f (v t)) (deriv f b * v') t :=
    HasDerivAt.comp t (h₂ := f) (by rw [ev]; exact h.der_f hb) hv
  subst eu ev
  refine (((d1.pow 2).sub ((d1.const_mul 2).mul d2)).add ((d1.const_mul 2).mul d3)).congr_deriv ?_
  have := (sub_pos.2 hab).ne'
  simp only [El, slope, Er]
  field_simp
  ring

theorem der_El : HasDerivAt (fun t => El f F κ (u t) (v t))
    ((2 * El f F κ a b / (b - a) + 2 * ht κ a b * deriv f a) * u' -
      (El f F κ a b + Er f F κ a b) / (b - a) * v') t := by
  have d1 := der_ht (κ := κ) hab hu hv eu ev
  have d2 := h.der_av ha hb hab hu hv eu ev
  have d3 : HasDerivAt (fun t => f (u t)) (deriv f a * u') t :=
    HasDerivAt.comp t (h₂ := f) (by rw [eu]; exact h.der_f ha) hu
  subst eu ev
  refine (((d1.pow 2).sub ((d1.const_mul 2).mul d2)).add ((d1.const_mul 2).mul d3)).congr_deriv ?_
  have := (sub_pos.2 hab).ne'
  simp only [El, Er]
  field_simp
  ring

theorem der_cost : HasDerivAt (fun t => cost F κ (u t) (v t))
    (El f F κ a b * u' - Er f F κ a b * v') t := by
  have d1 := der_ht (κ := κ) hab hu hv eu ev
  have d2 := h.der_av ha hb hab hu hv eu ev
  subst eu ev
  have := (sub_pos.2 hab).ne'
  have e : (fun t => cost F κ (u t) (v t)) =
      fun t => κ * ht κ (u t) (v t) - 2 * κ * av F (u t) (v t) := by
    funext s; simp only [cost, ht]; ring
  rw [e]
  refine ((d1.const_mul κ).sub (d2.const_mul (2 * κ))).congr_deriv ?_
  simp only [El, Er, ht]
  field_simp
  ring

end

/-! ## One step -/

theorem Er_lt (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) {a' : ℝ} (h1 : a < a')
    (h2 : a' < b) : Er f F κ a b < Er f F κ a' b := by
  have hs := h.sub ha hb
  have key (x) (hx : x ∈ Icc a a') : HasDerivAt (fun t => Er f F κ t b - Er f F κ a b)
      ((El f F κ x b + Er f F κ x b) / (b - x)) x := by
    have hxb := hx.2.trans_lt h2
    simpa using! (h.der_Er (κ := κ) (hs ⟨hx.1, hxb.le⟩) hb hxb (hasDerivAt_id x)
      (hasDerivAt_const x b) rfl rfl).sub_const (Er f F κ a b)
  have := up_pos h1 key (fun x hx _ => by
    have hxb := hx.2.trans_lt h2
    exact div_pos (h.sum_pos hκ (hs ⟨hx.1, hxb.le⟩) hb hxb) (sub_pos.2 hxb)) (by simp)
  linarith

theorem exists_root (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b)
    (hE : Er f F κ a b ≤ E) : ∃ a' ∈ zone R k, a ≤ a' ∧ a' < b ∧ Er f F κ a' b = E := by
  have hs := h.sub ha hb
  set B := 2 * f a + 1 + |E|
  have hB : 0 < B := by have := h.pos ha; positivity
  set y := max a (b - κ / B)
  have hy1 : a ≤ y := le_max_left _ _
  have hy2 : y < b := max_lt hab (sub_lt_self _ (by positivity))
  have hyz := hs ⟨hy1, hy2.le⟩
  have hH : B ≤ ht κ y b := by
    rw [ht, le_div_iff₀ (sub_pos.2 hy2)]
    have : b - y ≤ κ / B := by linarith [le_max_right a (b - κ / B)]
    calc B * (b - y) ≤ B * (κ / B) := by gcongr
      _ = κ := by field_simp
  have hEy : E ≤ Er f F κ y b := by
    have h1 := (h.av_mem hyz hb hy2).2.trans (h.anti ha hyz hy1)
    have h2 := h.pos hb
    have h3 := h.pos ha
    have hH0 : 0 < ht κ y b := hB.trans_le hH
    have h4 : 1 + |E| ≤ ht κ y b - 2 * av F y b := by simp only [B] at hH; linarith
    have h5 : 1 ≤ ht κ y b := by simp only [B] at hH; linarith [abs_nonneg E]
    have h6 : 1 * (1 + |E|) ≤ ht κ y b * (ht κ y b - 2 * av F y b) := by gcongr
    have h7 : 0 < ht κ y b * f b := by positivity
    unfold Er
    linarith [le_abs_self E]
  obtain ⟨a', h1, h2⟩ := intermediate_value_Icc hy1 (f := fun t => Er f F κ t b)
    (fun t ht => (h.der_Er (κ := κ) (hs ⟨ht.1, ht.2.trans hy2.le⟩) hb (ht.2.trans_lt hy2)
      (hasDerivAt_id t) (hasDerivAt_const t b) rfl rfl).continuousAt.continuousWithinAt) ⟨hE, hEy⟩
  exact ⟨a', hs ⟨h1.1, h1.2.trans hy2.le⟩, h1.1, h1.2.trans_lt hy2, h2⟩

omit h in
theorem root_spec (hz : z ∈ gate k f F R κ) : root k f F R κ z ∈ zone R k ∧
    root k f F R κ z < z.1 ∧ Er f F κ (root k f F R κ z) z.1 = z.2 := by
  have := hz.2
  rw [root, dite_eq_left this]
  exact this.choose_spec

theorem root_eq (hκ : 0 < κ) (hb : b ∈ zone R k) (ha : a ∈ zone R k) (hab : a < b)
    (hE : Er f F κ a b = E) : root k f F R κ (b, E) = a := by
  obtain ⟨h1, h2, h3⟩ := root_spec (z := (b, E)) (κ := κ) (f := f) (F := F) ⟨hb, a, ha, hab, hE⟩
  simp only at h2 h3
  rcases lt_trichotomy (root k f F R κ (b, E)) a with h4 | h4 | h4
  · have := h.Er_lt hκ h1 hb h4 hab; linarith
  · exact h4
  · have := h.Er_lt hκ ha hb h4 h2; linarith

theorem anal_F (hx : x ∈ zone R k) : AnalyticAt ℝ F x :=
  analyticAt_primitive (h.near.anal x hx) ((isOpen_zone.eventually_mem hx).mono h.der)

theorem anal_bin (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => Er f F κ z.1 z.2) (a, b) ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => El f F κ z.1 z.2) (a, b) ∧
    AnalyticAt ℝ (fun z : ℝ × ℝ => cost F κ z.1 z.2) (a, b) := by
  have h0 : (b - a : ℝ) ≠ 0 := (sub_pos.2 hab).ne'
  have f1 : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1) (a, b) :=
    (h.near.anal a ha).comp (f := Prod.fst) analyticAt_fst
  have f2 : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.2) (a, b) :=
    (h.near.anal b hb).comp (f := Prod.snd) analyticAt_snd
  have f3 : AnalyticAt ℝ (fun z : ℝ × ℝ => F z.1) (a, b) :=
    (h.anal_F ha).comp (f := Prod.fst) analyticAt_fst
  have f4 : AnalyticAt ℝ (fun z : ℝ × ℝ => F z.2) (a, b) :=
    (h.anal_F hb).comp (f := Prod.snd) analyticAt_snd
  have f5 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2 - z.1) (a, b) := analyticAt_snd.sub analyticAt_fst
  have d1 : AnalyticAt ℝ (fun z : ℝ × ℝ => ht κ z.1 z.2) (a, b) := analyticAt_const.div f5 h0
  have d2 : AnalyticAt ℝ (fun z : ℝ × ℝ => av F z.1 z.2) (a, b) := (f4.sub f3).div f5 h0
  refine ⟨?_, ?_, ?_⟩
  · exact ((d1.pow 2).sub ((analyticAt_const.mul d1).mul d2)).add ((analyticAt_const.mul d1).mul f2)
  · exact ((d1.pow 2).sub ((analyticAt_const.mul d1).mul d2)).add ((analyticAt_const.mul d1).mul f1)
  · exact (analyticAt_const.div f5 h0).sub (analyticAt_const.mul d2)

/-- The gate is open, and the root is analytic there. -/
theorem root_anal (hκ : 0 < κ) (hz : z ∈ gate k f F R κ) :
    AnalyticAt ℝ (root k f F R κ) z ∧ ∀ᶠ y in 𝓝 z, y ∈ gate k f F R κ := by
  obtain ⟨h1, h2, h3⟩ := root_spec hz
  obtain ⟨b, E⟩ := z
  set a := root k f F R κ (b, E)
  simp only at h2 h3
  have hb : b ∈ zone R k := hz.1
  have hd := h.der_Er (κ := κ) h1 hb h2 (hasDerivAt_id a) (hasDerivAt_const a b) rfl rfl
  obtain ⟨g, g1, g2, g3⟩ := solve (h.anal_bin (κ := κ) h1 hb h2).1 hd (by
    have := div_pos (h.sum_pos hκ h1 hb h2) (sub_pos.2 h2)
    simp only [mul_one, mul_zero, add_zero]; exact this.ne')
  simp only [h3] at g1 g2 g3
  have hsw : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 (b, E)) (𝓝 (E, b)) :=
    continuous_swap.tendsto (b, E)
  have e1 := hsw.eventually g3
  have e2 := hsw.eventually (g1.continuousAt.eventually_mem (g2 ▸ isOpen_zone.mem_nhds h1))
  have e3 := (continuous_fst.tendsto ((b, E) : ℝ × ℝ)).eventually (isOpen_zone.mem_nhds hb)
  have e4 := (g1.continuousAt.comp_of_eq (x := ((b, E) : ℝ × ℝ)) continuous_swap.continuousAt
    rfl).eventually_lt (continuous_fst.continuousAt) (by simpa [g2] using h2)
  have hall : ∀ᶠ y : ℝ × ℝ in 𝓝 (b, E), y ∈ gate k f F R κ ∧ root k f F R κ y = g y.swap := by
    filter_upwards [e1, e2, e3, e4] with y y1 y2 y3 y4
    exact ⟨⟨y3, g y.swap, y2, y4, y1⟩, h.root_eq hκ y3 y2 y4 y1⟩
  refine ⟨?_, hall.mono fun y hy => hy.1⟩
  have hs : AnalyticAt ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) (b, E) := analyticAt_snd.prod analyticAt_fst
  have g1' : AnalyticAt ℝ g (Prod.swap (b, E)) := g1
  exact (g1'.comp hs).congr (hall.mono fun y hy => hy.2.symm)

/-- The set of the chains is open, and all functions are analytic there. -/
theorem state_anal : ∀ {c : List ℝ}, (∀ κ ∈ c, 0 < κ) → ∀ {z}, z ∈ dom k f F R c →
    AnalyticAt ℝ (state k f F R c) z ∧ AnalyticAt ℝ (total k f F R c) z ∧
      (∀ᶠ y in 𝓝 z, y ∈ dom k f F R c) ∧ (state k f F R c z).1 ∈ zone R k
  | [], _, z, hz => ⟨analyticAt_id, analyticAt_const,
      (continuous_fst.tendsto z).eventually (isOpen_zone.mem_nhds hz), hz⟩
  | κ :: c, hc, z, hz => by
    obtain ⟨h1, h2, h3, -⟩ := state_anal (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hz.1
    obtain ⟨r1, r2⟩ := h.root_anal (hc κ List.mem_cons_self) hz.2
    obtain ⟨s1, s2, s3⟩ := root_spec hz.2
    have hr := r1.comp h1
    have hp : AnalyticAt ℝ (fun z => (root k f F R κ (state k f F R c z), (state k f F R c z).1)) z :=
      hr.prod (analyticAt_fst.comp h1)
    obtain ⟨-, b2, b3⟩ := h.anal_bin (κ := κ) s1 hz.2.1 s2
    let P : ℝ × ℝ → ℝ × ℝ := fun z => (root k f F R κ (state k f F R c z), (state k f F R c z).1)
    refine ⟨hr.prod (AnalyticAt.comp (g := fun z : ℝ × ℝ => El f F κ z.1 z.2) (f := P) b2 hp),
      (AnalyticAt.comp (g := fun z : ℝ × ℝ => cost F κ z.1 z.2) (f := P) b3 hp).add h2,
      h3.and (h1.continuousAt.eventually r2), s1⟩

/-! ## The chain moves to the right -/

/-- The speeds of the state and of the loss, for a fixed right end. -/
theorem moves (hb : b ∈ zone R k) : ∀ {c : List ℝ}, (∀ κ ∈ c, 0 < κ) → ∀ {E},
    (b, E) ∈ dom k f F R c → ∃ x' e' : ℝ,
      HasDerivAt (fun t => (state k f F R c (b, t)).1) x' E ∧
      HasDerivAt (fun t => (state k f F R c (b, t)).2) e' E ∧
      Cone k f (state k f F R c (b, E)).1 (state k f F R c (b, E)).2 x' e' ∧ (c ≠ [] → 0 < x') ∧
      HasDerivAt (fun t => total k f F R c (b, t)) ((state k f F R c (b, E)).2 * x') E
  | [], _, E, _ => ⟨0, 1, hasDerivAt_const E b, hasDerivAt_id E,
      ⟨le_rfl, fun h => (lt_irrefl _ h).elim, by
        have := h.near.pos_of_mem hb
        simp only [state, mul_zero, mul_one, add_zero]; positivity⟩, by simp,
      by simpa [total] using hasDerivAt_const E (0 : ℝ)⟩
  | κ :: c, hc, E, hz => by
    have hκ := hc κ List.mem_cons_self
    have hc' := fun x hx => hc x (List.mem_cons_of_mem κ hx)
    obtain ⟨x', e', d1, d2, d3, -, d5⟩ := moves hb hc' hz.1
    obtain ⟨-, -, o1, -⟩ := h.state_anal hc hz
    obtain ⟨r1, -⟩ := h.root_anal hκ hz.2
    obtain ⟨s1, s2, s3⟩ := root_spec hz.2
    have hp : HasDerivAt (fun t => state k f F R c (b, t)) (x', e') E := d1.prodMk d2
    have hr : HasDerivAt (fun t => root k f F R κ (state k f F R c (b, t)))
        (fderiv ℝ (root k f F R κ) (state k f F R c (b, E)) (x', e')) E := by
      have h1 : HasFDerivAt (root k f F R κ) _ (state k f F R c (b, E)) :=
        r1.differentiableAt.hasFDerivAt
      exact h1.comp_hasDerivAt E hp
    set a' := fderiv ℝ (root k f F R κ) (state k f F R c (b, E)) (x', e')
    have hline : Tendsto (fun t : ℝ => (b, t)) (𝓝 E) (𝓝 (b, E)) :=
      (Continuous.prodMk_right b).tendsto E
    have he := ((h.der_Er (κ := κ) s1 hz.2.1 s2 hr d1 rfl rfl).congr_of_eventuallyEq
      ((hline.eventually o1).mono fun t ht => (root_spec ht.2).2.2.symm)).unique d2
    obtain ⟨m1, m2⟩ := h.move hκ s1 hz.2.1 s2 (by rw [s3]; exact d3) he.symm
    refine ⟨a', _, hr, h.der_El s1 hz.2.1 s2 hr d1 rfl rfl, m2, fun _ => m1, ?_⟩
    refine ((h.der_cost (κ := κ) s1 hz.2.1 s2 hr d1 rfl rfl).add d5).congr_deriv ?_
    rw [s3]
    simp only [state, step]
    ring

/-- The set of the chains contains all larger energies. -/
theorem dom_up (hb : b ∈ zone R k) : ∀ {c : List ℝ}, (∀ κ ∈ c, 0 < κ) → ∀ {E E'}, E ≤ E' →
    (b, E) ∈ dom k f F R c → (b, E') ∈ dom k f F R c
  | [], _, _, _, _, _ => hb
  | κ :: c, hc, E, E', hE, hz => by
    have hκ := hc κ List.mem_cons_self
    have hc' := fun x hx => hc x (List.mem_cons_of_mem κ hx)
    have hd (t) (ht : t ∈ Icc E E') : (b, t) ∈ dom k f F R c := dom_up hb hc' ht.1 hz.1
    rcases hE.eq_or_lt with rfl | hE
    · exact hz
    choose! x' e' d using fun t (ht : t ∈ Icc E E') => h.moves hb hc' (hd t ht)
    obtain ⟨s1, s2, s3⟩ := root_spec hz.2
    set a := root k f F R κ (state k f F R c (b, E))
    have hx (t) (ht : t ∈ Icc E E') : a < (state k f F R c (b, t)).1 :=
      s2.trans_le (le_of_der (u := fun t => (state k f F R c (b, t)).1) ht.1
        (fun s hs => (d s ⟨hs.1, hs.2.trans ht.2⟩).1)
        fun s hs => (d s ⟨hs.1, hs.2.trans ht.2⟩).2.2.1.1)
    have hxz (t) (ht : t ∈ Icc E E') := (h.state_anal hc' (hd t ht)).2.2.2
    have hN := up_pos hE (fun t ht => (d t ht).2.1.sub (h.der_Er (κ := κ) s1 (hxz t ht) (hx t ht)
      (hasDerivAt_const t a) (d t ht).1 rfl rfl)) (fun t ht h0 => by
        have h1 : Er f F κ a (state k f F R c (b, t)).1 = (state k f F R c (b, t)).2 :=
          (sub_eq_zero.1 h0).symm
        have := h.up hκ s1 (hxz t ht) (hx t ht) (by rw [h1]; exact (d t ht).2.2.1)
        simpa using this) (sub_eq_zero.2 s3.symm).ge
    have hE' := right_mem_Icc.2 hE.le
    obtain ⟨a', a1, -, a2, a3⟩ := h.exists_root hκ s1 (hxz _ hE') (hx _ hE') (sub_pos.1 hN).le
    exact ⟨hd _ hE', hxz _ hE', a', a1, a2, a3⟩

/-- The left end grows with the energy. -/
theorem place_lt (hb : b ∈ zone R k) (hc : ∀ κ ∈ c, 0 < κ) (h0 : c ≠ []) {E'} (hE : E < E')
    (hz : (b, E) ∈ dom k f F R c) :
    (state k f F R c (b, E)).1 < (state k f F R c (b, E')).1 := by
  choose! x' e' d using fun t (ht : t ∈ Icc E E') => h.moves hb hc (h.dom_up hb hc ht.1 hz)
  have := up_pos hE (fun t ht => (d t ht).1.sub_const (state k f F R c (b, E)).1)
    (fun t ht _ => (d t ht).2.2.2.1 h0) (sub_self _).ge
  exact sub_pos.1 this

end Prim
end TameBins.Last.Chain
