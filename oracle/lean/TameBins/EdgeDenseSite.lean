module

public import TameBins.EdgeDenseLists
public import TameBins.EdgeDenseSlow
public import TameBins.LongMonoMain
public import TameBins.ZoneCuts
import Mathlib.Tactic

/-!
# Dense cells: common knots near the ends of a zone

`mid_gain`: on the event `Long.Tame` a bin over a stretch can be cut in the middle with a gain. The
density is monotone on `(0,∞) ∩ I`, but the interval `I` may contain the pole 0, where the value of the
density means nothing. A knot at 0 is the limit of places `t > 0`, since there is no observation at 0.
`block`: three stretches of the same length in a row, with `Long.Tame` for the outer ones and a cut
in the middle one. All best lists over them can take the cut. `site`: two such blocks at the ends of
an interval give `Site`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Dense
open FreeCuts (Knot below upto)
open Rest (inside inside_mono inside_congr)
open OracleCount (Batch draw)
open Long (Tame MonoStretch mid mid_mem)

variable {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {w : Batch} {p z : Knot} {e : Option Knot} {k : ℕ}
  {α β φ s x h lo hi τ τ' a b M Y Y' : ℝ} {good : Prop}

/-! ## The gain -/

theorem mass_cont (hf : Density f) (n : ℕ) : Continuous (mass f n) :=
  continuous_const.mul (intervalIntegral.continuous_primitive
    (fun _ _ => hf.integrable.intervalIntegrable) 0)

theorem price_cont (hf : Density f) (n k : ℕ) (h : a < z.1) :
    ContinuousAt (fun t => price (mass f n) (t, k) z) a := by
  simp only [price]
  have := (mass_cont hf n).continuousAt (x := a)
  refine ContinuousAt.div (by fun_prop) (by fun_prop) (sub_pos.2 h).ne'

/-- What holds for the places `t > 0` holds for the pole. -/
theorem at_pole {F : Knot → ℝ} (hX : ∀ i, w.2 i ≠ 0) (hI : ∀ x ∈ I, 0 ≤ x) (hc : I.OrdConnected)
    (hα : α ∈ off I) (hF : ∀ k, ContinuousAt (fun t => F (t, k)) 0)
    (h : ∀ y ∈ Gap.knots I w.2, 0 < y.1 → y.1 ≤ α → F y ≤ 0) :
    ∀ y ∈ Gap.knots I w.2, y.1 ≤ α → F y ≤ 0 := by
  rintro ⟨t, k⟩ hy hyα
  rcases (hI t hy.1).lt_or_eq with h0 | rfl
  · exact h _ hy h0 hyα
  refine le_of_tendsto ((hF k).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  have e0 : below w.2 0 = upto w.2 0 := by
    unfold below upto
    congr 1
    exact Finset.filter_congr fun i _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h (hX i)⟩
  filter_upwards [Long.below_right w 0, Ioc_mem_nhdsGT hα.2] with r h1 h2
  have h3 := hy.2.1
  have h4 := hy.2.2
  have h5 := FreeCuts.below_le_upto w.2 r
  dsimp only at h3 h4
  exact h (r, k) ⟨hc.out hy.1 hα.1 ⟨h2.1.le, h2.2⟩, by change below w.2 r ≤ k; omega,
    by change k ≤ upto w.2 r; omega⟩ h2.1 h2.2

/-- **The cut in the middle of a stretch** makes each bin over it cheaper. -/
theorem mid_gain (hw : Tame f n (off I) α β (3 / 4) w) (h : MonoStretch f (off I) α β φ s)
    (hf : Density f) (hn : 0 < n) (hd : AntitoneOn f (off I)) (hI : ∀ x ∈ I, 0 ≤ x)
    (hc : I.OrdConnected) (hX : ∀ i, w.2 i ≠ 0) :
    (mid α β, below w.2 (mid α β)) ∈ Gap.knots I w.2 ∧
    (∀ y ∈ Gap.knots I w.2, ∀ q ∈ Gap.knots I w.2, y.1 ≤ α → β ≤ q.1 →
      price (mass f n) y (mid α β, below w.2 (mid α β)) +
        price (mass f n) (mid α β, below w.2 (mid α β)) q < price (mass f n) y q) ∧
    ∀ y ∈ Gap.knots I w.2, y.1 ≤ α → price (mass f n) y (mid α β, below w.2 (mid α β)) < 0 := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  have hα := h.sub (left_mem_Icc.2 h.lt.le)
  have hm := h.mem_mid
  have hG : 0 < (n : ℝ) ^ 2 * Long.room α β s := by
    have := h.slope_pos
    have := sub_pos.2 h.lt
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold Long.room; positivity
  set G := (n : ℝ) ^ 2 * Long.room α β s
  set z : Knot := (mid α β, below w.2 (mid α β)) with hz
  have hz1 : z.1 = mid α β := rfl
  refine ⟨⟨hm.1, le_rfl, FreeCuts.below_le_upto _ _⟩, fun y hy q hq h1 h2 => ?_, fun y hy h1 => ?_⟩
  · have hq0 : 0 < q.1 := by have := hα.2; simp only [mem_Ioi] at this; linarith [h.lt]
    have := at_pole (F := fun y => price (mass f n) y z + price (mass f n) z q +
      4 * (1 - (3 / 4) ^ 2) * G - price (mass f n) y q) hX hI hc hα (fun k => by
        have := price_cont (z := z) (a := 0) hf n k hm.2
        have := price_cont (z := q) (a := 0) hf n k hq0
        fun_prop) (fun y hy h0 h1 => by
        have := hw.gain h hf (by norm_num) (by norm_num) hy.2 hq.2 ⟨hy.1, h0⟩ ⟨hq.1, hq0⟩ h1 h2
        simp only [price, mass_sub hf, hz]
        linarith) y hy h1
    linarith
  · have := at_pole (F := fun y => price (mass f n) y z + 2 * (1 - (3 / 4) ^ 2) * G) hX hI hc hα
      (fun k => (price_cont (z := z) (a := 0) hf n k hm.2).add continuousAt_const) (fun y hy h0 h1 => by
        have := hw.last h hf (by norm_num) (by norm_num) hd hy.2 ⟨hy.1, h0⟩ h1
        simp only [price, mass_sub hf, hz]
        linarith) y hy h1
    linarith

/-! ## Common knots -/

/-- **A block.** Two stretches with a cut between them: all best lists can take the cut. -/
theorem block (hcut : CutInsert) (hf : Density f) (hn : 0 < n) (hX : Function.Injective w.2)
    (hX0 : ∀ i, w.2 i ≠ 0) (hIc : IsClosed I) (hI : ∀ x ∈ I, 0 ≤ x) (hc : I.OrdConnected)
    (hd : AntitoneOn f (off I)) (hsub : Icc lo hi ⊆ I) (hcont : ContinuousOn f (Icc lo hi))
    (h1 : MonoStretch f (off I) x (x + h) φ s)
    (h2 : MonoStretch f (off I) (x + 2 * h) (x + 3 * h) φ s)
    (w1 : Tame f n (off I) x (x + h) (3 / 4) w)
    (w2 : Tame f n (off I) (x + 2 * h) (x + 3 * h) (3 / 4) w)
    (hτ : Rigid.LocalCut f n w lo hi (x + h) (x + 2 * h) τ) (hlo : lo ≤ x) (hhi : x + 3 * h ≤ hi)
    (hY : ∀ p e s, Opt (mass f n) I w.2 p e s → (inside (Icc x (x + 3 * h)) s : ℝ) ≤ Y)
    (hp : p.1 ≤ x) (he : ∀ q ∈ e, x + 3 * h ≤ q.1) :
    Passes (mass f n) I w.2 p e (τ, below w.2 τ) Y := by
  intro t ht
  have hlt1 := h1.lt
  have hlt2 := h2.lt
  obtain ⟨a1, a2, a3⟩ := mid_gain w1 h1 hf hn hd hI hc hX0
  obtain ⟨b1, b2, b3⟩ := mid_gain w2 h2 hf hn hd hI hc hX0
  obtain ⟨y, hy, y1, y2⟩ := hits ht a1 (mid_mem hlt1).1 (mid_mem hlt1).2 a2 a3 hp
    fun q hq => by linarith [he q hq]
  obtain ⟨q, hq, q1, q2⟩ := hits ht b1 (mid_mem hlt2).1 (mid_mem hlt2).2 b2 b3 (by linarith) he
  obtain ⟨t', ht', c1, c2⟩ := hcut f I n w.1 w.2 lo hi (x + h) (x + 2 * h) τ hf hn hX hIc hsub hcont
    hτ p e t ht y hy q hq (by linarith) y2 q1 (by linarith)
  refine ⟨t', ht', c1, ?_⟩
  have hyq : y.1 ≤ q.1 := by linarith
  have hy' : y ∈ t' := (c2 y (.inl le_rfl)).2 hy
  have hq' : q ∈ t' := (c2 q (.inr le_rfl)).2 hq
  have parts {r : List Knot} (hr : Opt (mass f n) I w.2 p e r) (k1 : y ∈ r) (k2 : q ∈ r) :
      inside univ r = inside (Iic y.1) r + inside (Icc y.1 q.1) r + inside (Ici q.1) r ∧
      (inside (Icc y.1 q.1) r : ℝ) ≤ Y := by
    have e1 := Zone.inside_split univ r hr.1.chain k1
    have e2 := Zone.inside_split (Ici y.1) r hr.1.chain k2
    rw [univ_inter, univ_inter] at e1
    rw [Ici_inter_Iic, inter_eq_right.2 (Ici_subset_Ici.2 hyq)] at e2
    refine ⟨by omega, le_trans ?_ (hY p e r hr)⟩
    exact_mod_cast inside_mono (Icc_subset_Icc y1.le q2.le) r
  obtain ⟨d1, d2⟩ := parts ht hy hq
  obtain ⟨d3, d4⟩ := parts ht' hy' hq'
  have e1 := inside_congr ordConnected_Iic ht'.1.chain ht.1.chain fun z hz => c2 z (.inl hz)
  have e2 := inside_congr ordConnected_Ici ht'.1.chain ht.1.chain fun z hz => c2 z (.inr hz)
  rw [length_eq, length_eq, d1, d3, e1, e2]
  have : (0 : ℝ) ≤ inside (Icc y.1 q.1) t := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ inside (Icc y.1 q.1) t' := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

/-- The event of a block for one sample. `J` is the set of places that it looks at. -/
def Fine (f : ℝ → ℝ) (n : ℕ) (J : Set ℝ) (θ x h : ℝ) (w : Batch) : Prop :=
  Tame f n J x (x + h) θ w ∧ Tame f n J (x + 2 * h) (x + 3 * h) θ w

/-- **The site.** Two blocks at the ends of `[a,b]`, each with a cut. -/
theorem site (hcut : CutInsert) (hf : Density f) (hn : 0 < n) (hX : Function.Injective w.2)
    (hX0 : ∀ i, w.2 i ≠ 0) (hIc : IsClosed I) (hI : ∀ x ∈ I, 0 ≤ x) (hc : I.OrdConnected)
    (hd : AntitoneOn f (off I)) (hsub : Icc a b ⊆ I) (hcont : ContinuousOn f (Icc a b)) (h0 : 0 < h)
    (hs : ∀ x, a ≤ x → x + h ≤ b → MonoStretch f (off I) x (x + h) φ s) (hab : a + 3 * h ≤ b)
    (hg : good → Fine f n (off I) (3 / 4) a h w ∧ Fine f n (off I) (3 / 4) (b - 3 * h) h w ∧
      (∃ τ, Rigid.LocalCut f n w a b (a + h) (a + 2 * h) τ) ∧
      ∃ τ, Rigid.LocalCut f n w a b (b - 3 * h + h) (b - 3 * h + 2 * h) τ)
    (hY : ∀ p e s, Opt (mass f n) I w.2 p e s → (inside (Icc a (a + 3 * h)) s : ℝ) ≤ M ∧
      (inside (Icc (b - 3 * h) (b - 3 * h + 3 * h)) s : ℝ) ≤ M)
    (hall : ¬good → ∀ p e s, Opt (mass f n) I w.2 p e s → (inside (Icc a b) s : ℝ) ≤ M) :
    Site (mass f n) I w.2 a b good M := by
  refine ⟨fun h1 => ?_, hall⟩
  obtain ⟨g1, g2, ⟨τ, t1⟩, τ', t2⟩ := hg h1
  have hs' (x) (h1 : a ≤ x) (h2 : x + 3 * h ≤ b) :
      MonoStretch f (off I) (x + 2 * h) (x + 3 * h) φ s := by
    have := hs (x + 2 * h) (by linarith) (by linarith)
    rwa [show x + 2 * h + h = x + 3 * h by ring] at this
  have knot {v : ℝ} (hv : v ∈ Icc a b) : (v, below w.2 v) ∈ Gap.knots I w.2 :=
    ⟨hsub hv, le_rfl, FreeCuts.below_le_upto _ _⟩
  have p1 := t1.1
  have p2 := t2.1
  simp only [mem_Ioo] at p1 p2
  refine ⟨_, knot (v := τ) ⟨by linarith, by linarith⟩, _, knot (v := τ') ⟨by linarith, by linarith⟩,
    ⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
    fun p e hp he _ => ⟨?_, ?_⟩, fun p e r hr => ⟨?_, ?_⟩⟩
  · exact block hcut hf hn hX hX0 hIc hI hc hd hsub hcont (hs a le_rfl (by linarith))
      (hs' a le_rfl hab) g1.1 g1.2 t1 le_rfl hab (fun p e s hs => (hY p e s hs).1) hp
      fun q hq => hab.trans (he q hq)
  · exact block hcut hf hn hX hX0 hIc hI hc hd hsub hcont (hs _ (by linarith) (by linarith))
      (hs' _ (by linarith) (by linarith)) g2.1 g2.2 t2 (by linarith) (by linarith)
      (fun p e s hs => (hY p e s hs).2) (by linarith) fun q hq => by linarith [he q hq]
  · refine le_trans ?_ (hY p e r hr).1
    exact_mod_cast inside_mono (Icc_subset_Icc_right (by linarith)) r
  · refine le_trans ?_ (hY p e r hr).2
    exact_mod_cast inside_mono (Icc_subset_Icc (by linarith) (by linarith)) r

end TameBins.Edge.Dense
