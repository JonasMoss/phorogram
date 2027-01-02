import RandomCuts.CalmBound
import Mathlib.Tactic

/-! # Greedy splitting with known slope and all cuts on offer

The local model with slope one: a bin (a,c) costs (c-a)³/12 + (W(c)-W(a))²/(c-a). Greedy splitting
cuts every bin at a place that lowers the cost most, among all places in the bin, and keeps a bin
that no cut improves. There is no least length, so the splitting may never end. `all_cuts_bounded`
bounds the mean cost by a constant times the length. The proof is that of `greedy_bounded`, but the
cut in the middle is always on offer, so nothing is random except the path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
variable {w : ℝ → ℝ} {a c u v l : ℝ} {W : Path} {d : ℕ}

/-- The cut u lowers the cost of (a,c), and no cut of (a,c) lowers it more. -/
def TopCut (w : ℝ → ℝ) (a c u : ℝ) : Prop :=
  u ∈ Ioo a c ∧ after w a c u < cost w a c ∧ ∀ t ∈ Ioo a c, after w a c u ≤ after w a c t

/-- `Grown w d a c v`: d rounds of greedy splitting of (a,c), with all cuts on offer and ties broken
in some way, end with total cost v. -/
inductive Grown (w : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | zero (a c : ℝ) : Grown w 0 a c (cost w a c)
  | keep (d : ℕ) {a c : ℝ} (h : ∀ u ∈ Ioo a c, cost w a c ≤ after w a c u) :
      Grown w (d+1) a c (cost w a c)
  | cut (d : ℕ) {a c u x y : ℝ} (h : TopCut w a c u) (h1 : Grown w d a u x)
      (h2 : Grown w d u c y) : Grown w (d+1) a c (x+y)

theorem Grown.le_cost (h : Grown w d a c v) : v ≤ cost w a c := by
  induction h with
  | zero | keep => exact le_rfl
  | cut d h _ _ i1 i2 => exact (add_le_add i1 i2).trans h.2.1.le

/-- The best cut exists as soon as one cut helps. So the splitting can always go on. -/
theorem exists_top (hw : Continuous w) (hh : ∃ u ∈ Ioo a c, after w a c u < cost w a c) :
    ∃ u, TopCut w a c u := by
  obtain ⟨t, ht, hlt⟩ := hh
  have gain (u : ℝ) : cost w a c - after w a c u =
      3/12*((c-a)*((u-a)*(c-u))) - bump w a c u := by
    unfold after cost bump; ring
  have b0 (u : ℝ) (hu : u ∈ Ioo a c) := bump_nonneg (w := w) hu.1 hu.2
  obtain ⟨g, hg⟩ : ∃ g, g = cost w a c - after w a c t := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; linarith
  -- near the ends a cut saves less than the cut t
  obtain ⟨S, hS⟩ : ∃ S, S = Icc a c ∩ {u | g ≤ 3/12*((c-a)*((u-a)*(c-u)))} := ⟨_, rfl⟩
  have hK : IsCompact S := by
    rw [hS]; exact isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hKi : ∀ u ∈ S, u ∈ Ioo a c := fun u hu => by
    rw [hS] at hu
    obtain ⟨hu, h1⟩ := hu
    have h2 : 0 < 3/12*((c-a)*((u-a)*(c-u))) := g0.trans_le h1
    refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
    · rw [← e] at h2; simp at h2
    · rw [e] at h2; simp at h2
  have ht' : t ∈ S := by
    rw [hS]
    exact ⟨Ioo_subset_Icc_self ht, by simp only [mem_ofPred_eq]; linarith [gain t, b0 t ht]⟩
  have hc : ContinuousOn (after w a c) S := by
    have c1 : ContinuousOn (fun u => (w u - w a)^2/(u-a)) S :=
      ((hw.sub continuous_const).pow 2).continuousOn.div (by fun_prop)
        fun u hu => (sub_pos.2 (hKi u hu).1).ne'
    have c2 : ContinuousOn (fun u => (w c - w u)^2/(c-u)) S :=
      ((continuous_const.sub hw).pow 2).continuousOn.div (by fun_prop)
        fun u hu => (sub_pos.2 (hKi u hu).2).ne'
    have c3 : Continuous fun u : ℝ => (u-a)^3/12 := by fun_prop
    have c4 : Continuous fun u : ℝ => (c-u)^3/12 := by fun_prop
    exact (c3.continuousOn.add c1).add (c4.continuousOn.add c2)
  obtain ⟨u, hu, hm⟩ := hK.exists_isMinOn ⟨t, ht'⟩ hc
  have hut : after w a c u ≤ after w a c t := hm ht'
  refine ⟨u, hKi u hu, hut.trans_lt hlt, fun s hs => ?_⟩
  by_cases h1 : g ≤ 3/12*((c-a)*((s-a)*(c-s)))
  · exact hm (show s ∈ S by rw [hS]; exact ⟨Ioo_subset_Icc_self hs, h1⟩)
  · linarith [gain s, b0 s hs]

theorem exists_grown (hw : Continuous w) (d : ℕ) : ∀ {a c : ℝ}, a < c → ∃ v, Grown w d a c v := by
  induction d with
  | zero => exact fun _ => ⟨_, .zero _ _⟩
  | succ d ih =>
    intro a c h
    by_cases hh : ∃ u ∈ Ioo a c, after w a c u < cost w a c
    · obtain ⟨u, hu⟩ := exists_top hw hh
      obtain ⟨x, hx⟩ := ih hu.1.1
      obtain ⟨y, hy⟩ := ih hu.1.2
      exact ⟨_, .cut d hu hx hy⟩
    · push Not at hh
      exact ⟨_, .keep d hh⟩

/-- One round, with the cut in the middle as the comparison. -/
theorem all_step (h : a < c) {O : ℝ} (hO : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, |w s - w t| ≤ O) :
    ((∀ u ∈ Ioo a c, cost w a c ≤ after w a c u) → (c-a)^3/12 ≤ 16*(O^2/(c-a))) ∧
    ∀ p ∈ Ioo (0:ℝ) 1, TopCut w a c (place a c p) → (c-a)^3/12 ≤ 16*(O^2/(c-a)) ∨
      1/8 ≤ p*(1-p) ∧ bump w a c (place a c p) ≤ 4*(O^2/(c-a)) := by
  have key (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) := calm_step (M := 2) (U := ![1/2, p]) (j := 0) h hO
    (fun i => by fin_cases i <;> [norm_num; exact hp])
    (fun i => by fin_cases i <;> simp; nlinarith [sq_nonneg (p-1/2)])
  constructor
  · intro hn
    refine ((key (1/2) (by norm_num)).1 fun i hi => ?_).trans_eq (by simp; ring)
    refine absurd hi.1 (not_lt.2 (hn _ (place_mem h ?_)))
    fin_cases i <;> norm_num
  · intro p hp ht
    have hb : Best w a c ![1/2, p] 1 := ⟨ht.2.1, fun i => ht.2.2 _ (place_mem h (by
      fin_cases i <;> [norm_num; exact hp]))⟩
    rcases (key p hp).2 1 hb with h1 | ⟨h1, h2⟩
    · exact .inl (h1.trans_eq (by simp; ring))
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      exact .inr ⟨by linarith, h2.trans_eq (by ring)⟩

/-- **The bound for one path**, after any number of rounds and for every way to break ties. -/
theorem Grown.bound (h : Grown W d a c v) (ha : 0 ≤ a) (hac : a < c) :
    ENNReal.ofReal v ≤ ENNReal.ofReal (plain W ((3/4)^d) a c) +
      ENNReal.ofReal 512 * upTo W a c (c-a) := by
  induction h with
  | zero a c =>
    have := sub_pos.2 hac
    refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    unfold cost plain; rw [pow_zero, one_mul]; linarith
  | @keep d a c h =>
    have r0 := sub_pos.2 hac
    have B0 : 0 ≤ (3/4:ℝ)^(d+1)*((c-a)^3/12) := by positivity
    rcases le_or_gt (c-a) 1 with hr | hr
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have h2 : (c-a)^3 ≤ c-a := by nlinarith [mul_pos r0 r0, mul_nonneg r0.le (sub_nonneg.2 hr)]
      unfold cost plain; linarith
    obtain ⟨O, hO1, hO2⟩ := largest W hac
    have drop := upTo_drop (W := W) (β := 1/4) ha hr.le (by norm_num) le_rfl hO1
    have h1 := (all_step hac hO2).1 h
    have D0 : 0 ≤ O^2/(c-a) := by positivity
    calc ENNReal.ofReal (cost W a c) ≤
        ENNReal.ofReal (plain W ((3/4)^(d+1)) a c + 512*(1/4/8*(O^2/(c-a)))) :=
          ENNReal.ofReal_le_ofReal (by unfold cost plain; linarith)
      _ = ENNReal.ofReal (plain W ((3/4)^(d+1)) a c) +
          ENNReal.ofReal 512 * ENNReal.ofReal (1/4/8*(O^2/(c-a))) := by
        rw [ENNReal.ofReal_add (plain_nonneg (by positivity) hac) (by positivity),
          ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := by gcongr; exact le_self_add.trans drop
  | @cut d a c u x y h h1 h2 i1 i2 =>
    have r0 := sub_pos.2 hac
    have hle := (Grown.cut d h h1 h2).le_cost
    have i1 := i1 ha h.1.1
    have i2 := i2 (ha.trans h.1.1.le) h.1.2
    have B0 : 0 ≤ (3/4:ℝ)^(d+1)*((c-a)^3/12) := by positivity
    rcases le_or_gt (c-a) 1 with hr | hr
    · refine le_add_right (ENNReal.ofReal_le_ofReal (hle.trans ?_))
      have h2 : (c-a)^3 ≤ c-a := by nlinarith [mul_pos r0 r0, mul_nonneg r0.le (sub_nonneg.2 hr)]
      unfold cost plain; linarith
    obtain ⟨O, hO1, hO2⟩ := largest W hac
    have drop := upTo_drop (W := W) (β := 1/4) ha hr.le (by norm_num) le_rfl hO1
    have D0 : 0 ≤ O^2/(c-a) := by positivity
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ Ioo (0:ℝ) 1, place a c p = u := ⟨(u-a)/(c-a),
      ⟨div_pos (sub_pos.2 h.1.1) r0, (div_lt_one r0).2 (by linarith [h.1.2])⟩, by
        unfold place; field_simp; ring⟩
    rcases (all_step hac hO2).2 p hp h with hb | ⟨hb, hV⟩
    · calc ENNReal.ofReal (x+y) ≤
          ENNReal.ofReal (plain W ((3/4)^(d+1)) a c + 512*(1/4/8*(O^2/(c-a)))) :=
            ENNReal.ofReal_le_ofReal (hle.trans (by unfold cost plain; linarith))
        _ = ENNReal.ofReal (plain W ((3/4)^(d+1)) a c) +
            ENNReal.ofReal 512 * ENNReal.ofReal (1/4/8*(O^2/(c-a))) := by
          rw [ENNReal.ofReal_add (plain_nonneg (by positivity) hac) (by positivity),
            ENNReal.ofReal_mul (by norm_num)]
        _ ≤ _ := by gcongr; exact le_self_add.trans drop
    set u := place a c p with hu
    have l1 : u-a = p*(c-a) := by simp only [u, place]; ring
    have l2 : c-u = (1-p)*(c-a) := by simp only [u, place]; ring
    have p1 : p ≤ 1-1/4/2 := by nlinarith [mul_pos hp.1 hp.1, hp.1]
    have p2 : 1-p ≤ 1-1/4/2 := by nlinarith [hp.1, hp.2, mul_pos hp.1 hp.1]
    have m1 := upTo_mono (W := W) (a := a) (c := u) (show u-a ≤ (1-1/4/2)*(c-a) by rw [l1]; gcongr)
    have m2 := upTo_mono (W := W) (a := u) (c := c) (show c-u ≤ (1-1/4/2)*(c-a) by rw [l2]; gcongr)
    have θ0 : (0:ℝ) ≤ (3/4)^d := by positivity
    have h3 : plain W ((3/4)^d) a u + plain W ((3/4)^d) u c ≤
        plain W ((3/4)^(d+1)) a c + 512*(1/4/8*(O^2/(c-a))) := by
      have n1 : (W u - W a)^2/(u-a) + (W c - W u)^2/(c-u) = (W c - W a)^2/(c-a) + bump W a c u := by
        unfold bump; ring
      have n3 : (u-a)^3 + (c-u)^3 = (c-a)^3*(1-3*(p*(1-p))) := by rw [l1, l2]; ring
      have n4 : (3/4:ℝ)^d*((u-a)^3/12) + (3/4)^d*((c-u)^3/12) ≤ (3/4)^(d+1)*((c-a)^3/12) := by
        calc _ = (3/4:ℝ)^d*(((u-a)^3 + (c-u)^3)/12) := by ring
          _ = (3/4:ℝ)^d*((c-a)^3/12)*(1-3*(p*(1-p))) := by rw [n3]; ring
          _ ≤ (3/4:ℝ)^d*((c-a)^3/12)*(3/4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      unfold plain; linarith
    calc ENNReal.ofReal (x+y) ≤ ENNReal.ofReal x + ENNReal.ofReal y := ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal (plain W ((3/4)^d) a u) + ENNReal.ofReal 512 * upTo W a u ((1-1/4/2)*(c-a))) +
          (ENNReal.ofReal (plain W ((3/4)^d) u c) + ENNReal.ofReal 512 * upTo W u c ((1-1/4/2)*(c-a))) := by
        gcongr
        · exact i1.trans (by gcongr)
        · exact i2.trans (by gcongr)
      _ = ENNReal.ofReal (plain W ((3/4)^d) a u + plain W ((3/4)^d) u c) +
          ENNReal.ofReal 512 * upTo W a c ((1-1/4/2)*(c-a)) := by
        rw [ENNReal.ofReal_add (plain_nonneg θ0 h.1.1) (plain_nonneg θ0 h.1.2),
          ← upTo_split h.1.1.le h.1.2.le]; ring
      _ ≤ (ENNReal.ofReal (plain W ((3/4)^(d+1)) a c) +
          ENNReal.ofReal 512 * ENNReal.ofReal (1/4/8*(O^2/(c-a)))) +
          ENNReal.ofReal 512 * upTo W a c ((1-1/4/2)*(c-a)) := by
        gcongr
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
          (plain_nonneg (by positivity) hac) (by positivity)]
        exact ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (plain W ((3/4)^(d+1)) a c) + ENNReal.ofReal 512 *
          (ENNReal.ofReal (1/4/8*(O^2/(c-a))) + upTo W a c ((1-1/4/2)*(c-a))) := by ring
      _ ≤ _ := by gcongr

/-- **Greedy splitting with known slope and all cuts on offer has bounded cost per length.** One
constant C serves all lengths l ≥ 1. For each l some G(W) with mean at most Cl bounds the cost after
d rounds up to (3/4)^d l³/12, for every d, every path and every way to break ties. So it bounds the
cost in the limit of infinitely many rounds. -/
theorem all_cuts_bounded : ∃ C : ℝ, ∀ l, 1 ≤ l → ∃ G : Path → ℝ≥0∞,
    ∫⁻ W, G W ∂wiener ≤ ENNReal.ofReal (C*l) ∧
    (∀ (W : Path) d v, Grown W d 0 l v → ENNReal.ofReal v ≤ G W + ENNReal.ofReal ((3/4)^d*(l^3/12))) ∧
    ∀ (W : Path) (v : ℕ → ℝ) (x : ℝ), (∀ d, Grown W d 0 l (v d)) → Tendsto v atTop (𝓝 x) →
      ENNReal.ofReal x ≤ G W := by
  have w0 := wave_nonneg
  refine ⟨1 + 1/12 + 512*(8*wave), fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith
  let G (W : Path) : ℝ≥0∞ := ENNReal.ofReal ((W l - W 0)^2/(l-0)) + (ENNReal.ofReal (l/12) +
    ENNReal.ofReal 512 * upTo W 0 l (l-0))
  have part (W : Path) (d : ℕ) (v : ℝ) (h : Grown W d 0 l v) :
      ENNReal.ofReal v ≤ G W + ENNReal.ofReal ((3/4)^d*(l^3/12)) := by
    refine (h.bound le_rfl hl0).trans (le_of_eq ?_)
    simp only [G, plain, sub_zero]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    ring
  refine ⟨G, ?_, part, fun W v x h hx => ?_⟩
  · have e1 := inc_sq le_rfl hl0
    have hm : Measurable fun W : Path => ENNReal.ofReal ((W l - W 0)^2/(l-0)) := by
      have m (x : ℝ) : Measurable fun W : Path => W x := ContinuousMap.measurable_eval x
      exact ((((m l).sub (m 0)).pow_const 2).div_const _).ennreal_ofReal
    have h1 : ∫⁻ W : Path, ENNReal.ofReal ((W l - W 0)^2/(l-0)) ∂wiener = ENNReal.ofReal 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal e1.1 (ae_of_all _ fun W => by positivity), e1.2]
    simp only [G]
    rw [lintegral_add_left hm, lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1]
    refine (add_le_add_right (add_le_add_right (mul_le_mul_right (upTo_mean _) _) _) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h1 : Tendsto (fun d : ℕ => ENNReal.ofReal ((3/4:ℝ)^d*(l^3/12))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const
        (l^3/12)
      rw [zero_mul] at this
      simpa using ENNReal.tendsto_ofReal this
    have h2 : Tendsto (fun d : ℕ => G W + ENNReal.ofReal ((3/4:ℝ)^d*(l^3/12))) atTop (𝓝 (G W)) := by
      simpa using tendsto_const_nhds.add h1
    exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal hx) h2 fun d => part W d _ (h d)

end OracleCount.RandomCuts
