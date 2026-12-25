module

public import TameBins.GapLastChainLeast
import Mathlib.Tactic

/-!
# The least loss to second order near the end

Sections 4 and 5 of `oracle/notes/gap-critical-lean.md`. A list is given by its places `t 0, ..., t N`
(`exists_places`, `exists_list`). `sum_cost` is the identity of Lemma 7, before the squares are
completed. `close` says that `f(x y)/ψ(x)` tends to `1/(x y)` uniformly on `[l,1]`.
-/

open Set Filter Finset
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)
open FreeCuts (Knot loss)

variable {k : Kind} {f F : ℝ → ℝ} {R a b l x : ℝ} {n m N : ℕ} {c : List ℕ} {s : List Knot}

/-! ## Lists as functions -/

/-- The content of the bin `i`, divided by `n`. -/
def con (n : ℕ) (c : List ℕ) (i : ℕ) : ℝ := (c.getD i 0 : ℝ) / n

theorem con_pos (hn : 0 < n) (hc : ∀ j ∈ c, 0 < j) {i : ℕ} (hi : i < c.length) : 0 < con n c i := by
  have h1 : 0 < c.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi]; exact hc _ (List.getElem_mem hi)
  have : (0 : ℝ) < c.getD i 0 := by exact_mod_cast h1
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold con; positivity

theorem sum_con : ∀ c : List ℕ, ∑ i ∈ range c.length, con n c i = (c.sum : ℝ) / n
  | [] => by simp
  | j :: c => by
    rw [List.length_cons, sum_range_succ']
    have : ∑ i ∈ range c.length, con n (j :: c) (i + 1) = ∑ i ∈ range c.length, con n c i := rfl
    rw [this, sum_con c, List.sum_cons, Nat.cast_add, add_div, add_comm]
    rfl

namespace Prim
variable (h : Prim k f F R)
include h

theorem exists_places (hn : 0 < n) (hb : b ∈ zone R k) : ∀ {c : List ℕ} {a m s}, a ∈ zone R k →
    IsList c a b m s → ∃ t : ℕ → ℝ, t 0 = a ∧ t c.length = b ∧ (∀ i < c.length, t i < t (i + 1)) ∧
      loss f n s = ∑ i ∈ range c.length, cost F (con n c i) (t i) (t (i + 1))
  | [], a, m, s, _, hs => by
    obtain ⟨rfl, rfl⟩ := isList_nil.1 hs
    exact ⟨fun _ => a, rfl, rfl, by simp, by simp [loss]⟩
  | j :: c, a, m, s, ha, hs => by
    obtain ⟨x, t, h1, h2, rfl⟩ := isList_cons.1 hs
    have hx := h.sub ha hb ⟨h1.le, isList_le h2⟩
    obtain ⟨u, u1, u2, u3, u4⟩ := exists_places hn hb hx h2
    refine ⟨fun i => Nat.casesOn i a u, rfl, u2, fun i hi => ?_, ?_⟩
    · cases i with
      | zero => simpa [u1] using h1
      | succ i => exact u3 i (by simpa using hi)
    · obtain ⟨t', rfl⟩ := isList_head h2
      rw [loss, h.binLoss_eq hn ha hx h1, u4, List.length_cons, sum_range_succ', add_comm, ← u1]
      rfl

theorem exists_list (hn : 0 < n) : ∀ {c : List ℕ} {m} {t : ℕ → ℝ},
    (∀ i ≤ c.length, t i ∈ zone R k) → (∀ i < c.length, t i < t (i + 1)) →
    ∃ s, IsList c (t 0) (t c.length) m s ∧
      loss f n s = ∑ i ∈ range c.length, cost F (con n c i) (t i) (t (i + 1))
  | [], m, t, _, _ => ⟨_, isList_nil.2 ⟨rfl, rfl⟩, by simp [loss]⟩
  | j :: c, m, t, hz, ht => by
    obtain ⟨s, h1, h2⟩ := exists_list hn (c := c) (m := m + j) (t := fun i => t (i + 1))
      (fun i hi => hz _ (by simpa using hi)) fun i hi => ht _ (by simpa using hi)
    have h3 : t 0 < t 1 := ht 0 (by simp)
    refine ⟨_, isList_cons.2 ⟨t 1, s, h3, h1, rfl⟩, ?_⟩
    obtain ⟨s', rfl⟩ := isList_head h1
    rw [loss, h.binLoss_eq hn (hz 0 (by simp)) (hz 1 (by simp)) h3, h2, List.length_cons,
      sum_range_succ', add_comm]
    rfl

end Prim

/-! ## The identity -/

/-- **Lemma 7.** `v i` is the difference between the length of the bin and its length in the list with
equal heights `H`. -/
theorem sum_cost {κ τ v : ℕ → ℝ} {G : ℝ → ℝ} {C H L : ℝ} (hτ : ∀ i < N, τ i < τ (i + 1))
    (hH : H ≠ 0) (hC : ∑ i ∈ range N, κ i = C) (hL : τ N - τ 0 = L) (hL0 : L ≠ 0) (hHL : C = H * L)
    (hv : ∀ i, v i = τ (i + 1) - τ i - κ i / H) :
    ∑ i ∈ range N, cost G (κ i) (τ i) (τ (i + 1)) = C ^ 2 / L - 2 * C * av G (τ 0) (τ N) +
      ∑ i ∈ range N, (H ^ 2 * v i ^ 2 / (τ (i + 1) - τ i) +
        2 * H * v i * (av G (τ i) (τ (i + 1)) - av G (τ 0) (τ N))) := by
  set M := av G (τ 0) (τ N)
  have h1 : ∑ i ∈ range N, (τ (i + 1) - τ i) = L := by rw [sum_range_sub, hL]
  have h2 : ∑ i ∈ range N, v i = 0 := by
    simp only [hv]
    rw [sum_sub_distrib, h1, ← sum_div, hC, hHL]
    field_simp
    ring
  have h3 : ∑ i ∈ range N, (G (τ (i + 1)) - G (τ i)) = L * M := by
    rw [sum_range_sub (fun i => G (τ i))]
    simp only [M, av, hL]
    field_simp
  have h4 : ∀ i ∈ range N, cost G (κ i) (τ i) (τ (i + 1)) =
      (H ^ 2 * v i ^ 2 / (τ (i + 1) - τ i) + 2 * H * v i * (av G (τ i) (τ (i + 1)) - M)) +
      (H ^ 2 * (τ (i + 1) - τ i) - 2 * H ^ 2 * v i - 2 * H * (G (τ (i + 1)) - G (τ i)) +
        2 * H * M * v i) := fun i hi => by
    have h5 := (sub_pos.2 (hτ i (Finset.mem_range.1 hi))).ne'
    have h6 : κ i = H * (τ (i + 1) - τ i - v i) := by rw [hv]; field_simp; ring
    rw [h6, cost, av]
    field_simp
    ring
  have h5 : ∑ i ∈ range N, (H ^ 2 * (τ (i + 1) - τ i) - 2 * H ^ 2 * v i -
      2 * H * (G (τ (i + 1)) - G (τ i)) + 2 * H * M * v i) = C ^ 2 / L - 2 * C * M := by
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ← mul_sum, h1, h2, h3, hHL]
    field_simp
    ring
  rw [sum_congr rfl h4, sum_add_distrib, h5, add_comm]

/-! ## The density near the end -/

theorem av_log (hl : 0 < l) (ha : l ≤ a) (hab : a < b) : 0 < av Real.log a b ∧
    av Real.log a b ≤ 1 / l := by
  have ha0 := hl.trans_le ha
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) hab
    (fun x hx => (Real.continuousAt_log (ha0.trans_le hx.1).ne').continuousWithinAt)
    (fun x hx => Real.hasDerivAt_log (ha0.trans hx.1).ne')
  have hy0 := ha0.trans hy.1
  rw [av, ← e]
  refine ⟨by positivity, ?_⟩
  rw [one_div]
  exact inv_anti₀ hl (ha.trans hy.1.le)

namespace Prim
variable (h : Prim k f F R)
include h

/-- Near the end, `ψ` changes little between `l x` and `x`. -/
theorem psi_close (hl : 0 < l) (hl1 : l < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in tipFilter k, 0 < x ∧ (∀ y ∈ Icc l 1, x * y ∈ zone R k) ∧
      ∀ y ∈ Icc l 1, |psi f (x * y) - psi f x| ≤ δ * psi f x := by
  set ε := min (1 / 2) (δ / 2) * l
  have hm : 0 < min (1 / 2) (δ / 2) := by positivity
  have hε : 0 < ε := by positivity
  have h1 := (Metric.tendsto_nhds.1 h.near.flat) ε hε
  -- all points beyond `x`, and `l x`
  obtain ⟨P, hP, hPz⟩ : ∃ P : ℝ → Prop, (∀ᶠ x in tipFilter k, 0 < x ∧ ∀ y ∈ Icc l 1, P (x * y)) ∧
      ∀ x, P x → x ∈ zone R k ∧ |x * deriv (psi f) x / psi f x| < ε := by
    refine ⟨fun x => x ∈ zone R k ∧ |x * deriv (psi f) x / psi f x| < ε, ?_, fun x h => h⟩
    simp only [Real.dist_eq, sub_zero] at h1
    cases k with
    | pole =>
      have h2 := h1.and (Ioo_mem_nhdsGT h.near.R_pos)
      obtain ⟨u, hu, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
      filter_upwards [Ioo_mem_nhdsGT hu] with x hx
      refine ⟨hx.1, fun y hy => ?_⟩
      have hy0 := hl.trans_le hy.1
      have := h3 (show x * y ∈ Ioo 0 u from ⟨mul_pos hx.1 hy0, by nlinarith [hx.1, hx.2, hy.2]⟩)
      exact ⟨this.2, this.1⟩
    | tail =>
      obtain ⟨u, h3⟩ := eventually_atTop.1 (h1.and (Ioi_mem_atTop R))
      filter_upwards [eventually_ge_atTop (max u 1 / l)] with x hx
      have h4 : max u 1 ≤ x * l := (div_le_iff₀ hl).1 hx
      have hx0 : 0 < x := by
        have : 0 < x * l := lt_of_lt_of_le (by positivity) h4
        exact pos_of_mul_pos_left this hl.le
      refine ⟨hx0, fun y hy => ?_⟩
      have := h3 (x * y) ((le_max_left _ _).trans (h4.trans (by gcongr; exact hy.1)))
      exact ⟨this.2, this.1⟩
  filter_upwards [hP] with x ⟨hx, hx1⟩
  refine ⟨hx, fun y hy => (hPz _ (hx1 y hy)).1, fun y hy => ?_⟩
  have hy0 := hl.trans_le hy.1
  -- the derivative of `ψ` on `[x y, x]`
  have hsub (t) (ht : t ∈ Icc (x * y) x) : P t := by
    have ht0 : 0 < t := (mul_pos hx hy0).trans_le ht.1
    have := hx1 (t / x) ⟨by rw [le_div_iff₀ hx]; nlinarith [ht.1, hy.1], (div_le_one hx).2 ht.2⟩
    rwa [mul_div_cancel₀ _ hx.ne'] at this
  have hxy : x * y ≤ x := by nlinarith [hy.2]
  have hpos (t) (ht : t ∈ Icc (x * y) x) : 0 < psi f t :=
    mul_pos ((mul_pos hx hy0).trans_le ht.1) (h.pos (hPz t (hsub t ht)).1)
  set T := max (psi f (x * y)) (psi f x)
  have hT : ∀ t ∈ Icc (x * y) x, psi f t ≤ T := fun t ht => by
    cases k with
    | pole =>
      refine le_trans ?_ (le_max_right _ _)
      exact le_of_der ht.2 (fun s hs => h.der_psi (hPz s (hsub s ⟨ht.1.trans hs.1, hs.2⟩)).1)
        fun s hs => (h.near.bend s (hPz s (hsub s ⟨ht.1.trans hs.1, hs.2⟩)).1).1
    | tail =>
      refine le_trans ?_ (le_max_left _ _)
      have := le_of_der (u := fun t => -psi f t) ht.1
        (fun s hs => (h.der_psi (hPz s (hsub s ⟨hs.1, hs.2.trans ht.2⟩)).1).neg)
        fun s hs => neg_nonneg.2 (h.near.bend s (hPz s (hsub s ⟨hs.1, hs.2.trans ht.2⟩)).1).1
      linarith
  have hd (t) (ht : t ∈ Icc (x * y) x) : |deriv (psi f) t| ≤ ε * T / (x * l) := by
    have ht0 : 0 < t := (mul_pos hx hy0).trans_le ht.1
    have h2 := (hPz t (hsub t ht)).2.le
    rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (hpos t ht), div_le_iff₀ (hpos t ht)] at h2
    rw [le_div_iff₀ (by positivity)]
    have h3 : x * l ≤ t := le_trans (by gcongr; exact hy.1) ht.1
    calc |deriv (psi f) t| * (x * l) ≤ |deriv (psi f) t| * t := by gcongr
      _ ≤ ε * psi f t := by linarith
      _ ≤ ε * T := by gcongr; exact hT t ht
  have hz (t) (ht : t ∈ Icc (x * y) x) := (hPz t (hsub t ht)).1
  have g1 := le_of_der (u := fun t => ε * T / (x * l) * t - psi f t) hxy
    (fun t ht => ((hasDerivAt_id t).const_mul _).sub (h.der_psi (hz t ht)))
    fun t ht => by simp only [mul_one]; linarith [(abs_le.1 (hd t ht)).2]
  have g2 := le_of_der (u := fun t => ε * T / (x * l) * t + psi f t) hxy
    (fun t ht => ((hasDerivAt_id t).const_mul _).add (h.der_psi (hz t ht)))
    fun t ht => by simp only [mul_one]; linarith [(abs_le.1 (hd t ht)).1]
  have hT0 : 0 < T := (hpos x ⟨hxy, le_rfl⟩).trans_le (le_max_right _ _)
  have e : ε * T / (x * l) * x = min (1 / 2) (δ / 2) * T := by simp only [ε]; field_simp
  have g3 : 0 ≤ ε * T / (x * l) * (x * y) := by positivity
  have g4 : |psi f (x * y) - psi f x| ≤ min (1 / 2) (δ / 2) * T := by
    rw [abs_le]; constructor <;> linarith
  have g5 : T ≤ 2 * psi f x := by
    refine max_le ?_ (by linarith [hpos x ⟨hxy, le_rfl⟩])
    by_contra! hc
    have : T = psi f (x * y) := max_eq_left (by linarith [hpos x ⟨hxy, le_rfl⟩])
    have g6 : min (1 / 2) (δ / 2) * T ≤ 1 / 2 * T := by gcongr; exact min_le_left _ _
    have := (abs_le.1 (g4.trans g6)).2
    linarith
  calc _ ≤ min (1 / 2) (δ / 2) * T := g4
    _ ≤ δ / 2 * (2 * psi f x) := by gcongr; exact min_le_right _ _
    _ = _ := by ring

/-- The means of `x f(x y)` are near those of `ψ(x)/y`. -/
theorem close (hl : 0 < l) (hl1 : l < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in tipFilter k, 0 < x ∧ (∀ y ∈ Icc l 1, x * y ∈ zone R k) ∧ 0 < psi f x ∧
      ∀ u v, l ≤ u → u < v → v ≤ 1 →
        |av (fun y => F (x * y)) u v / psi f x - av Real.log u v| ≤ δ := by
  filter_upwards [h.psi_close hl hl1 (mul_pos hδ hl)] with x ⟨hx, hz, hc⟩
  have hx1 : x ∈ zone R k := by simpa using hz 1 ⟨hl1.le, le_rfl⟩
  have hψ : 0 < psi f x := mul_pos hx (h.pos hx1)
  refine ⟨hx, hz, hψ, fun u v hu huv hv => ?_⟩
  have hd (y) (hy : y ∈ Icc u v) : HasDerivAt (fun y => F (x * y)) (f (x * y) * x) y := by
    have hyz := hz y ⟨hu.trans hy.1, hy.2.trans hv⟩
    simpa using! (h.der _ hyz).comp y ((hasDerivAt_id y).const_mul x)
  have hlog (y) (hy : y ∈ Icc u v) : HasDerivAt Real.log y⁻¹ y :=
    Real.hasDerivAt_log (hl.trans_le (hu.trans hy.1)).ne'
  have key (y) (hy : y ∈ Icc u v) : |f (x * y) * x - psi f x * y⁻¹| ≤ δ * psi f x := by
    have hy0 : 0 < y := hl.trans_le (hu.trans hy.1)
    have h1 := hc y ⟨hu.trans hy.1, hy.2.trans hv⟩
    have e : f (x * y) * x - psi f x * y⁻¹ = (psi f (x * y) - psi f x) * y⁻¹ := by
      simp only [psi]; field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hy0), ← div_eq_mul_inv, div_le_iff₀ hy0]
    refine h1.trans ?_
    have : δ * l * psi f x ≤ δ * y * psi f x := by gcongr; exact hu.trans hy.1
    linarith
  have g1 := le_of_der (u := fun y => δ * psi f x * y - (F (x * y) - psi f x * Real.log y)) huv.le
    (fun y hy => ((hasDerivAt_id y).const_mul _).sub ((hd y hy).sub ((hlog y hy).const_mul _)))
    fun y hy => by simp only [mul_one]; linarith [(abs_le.1 (key y hy)).2]
  have g2 := le_of_der (u := fun y => δ * psi f x * y + (F (x * y) - psi f x * Real.log y)) huv.le
    (fun y hy => ((hasDerivAt_id y).const_mul _).add ((hd y hy).sub ((hlog y hy).const_mul _)))
    fun y hy => by simp only [mul_one]; linarith [(abs_le.1 (key y hy)).1]
  have huv' := sub_pos.2 huv
  have e : av (fun y => F (x * y)) u v / psi f x - av Real.log u v =
      ((F (x * v) - psi f x * Real.log v) - (F (x * u) - psi f x * Real.log u)) /
        (psi f x * (v - u)) := by
    simp only [av]; field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hψ huv'), div_le_iff₀ (mul_pos hψ huv'), abs_le]
  constructor <;> linarith

/-- The means converge if the ends do. -/
theorem means (hl : 0 < l) (hl1 : l < 1) {u v : ℝ → ℝ} {u₀ v₀ : ℝ}
    (hu : Tendsto u (tipFilter k) (𝓝 u₀)) (hv : Tendsto v (tipFilter k) (𝓝 v₀)) (h0 : 0 < u₀)
    (h1 : u₀ < v₀) (huv : ∀ᶠ x in tipFilter k, l ≤ u x ∧ u x < v x ∧ v x ≤ 1) :
    Tendsto (fun x => av (fun y => F (x * y)) (u x) (v x) / psi f x) (tipFilter k)
      (𝓝 (av Real.log u₀ v₀)) := by
  have g1 : Tendsto (fun x => av (fun y => F (x * y)) (u x) (v x) / psi f x -
      av Real.log (u x) (v x)) (tipFilter k) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h.close hl hl1 (half_pos hε), huv] with x hx ⟨h2, h3, h4⟩
    rw [Real.dist_eq, sub_zero]
    exact (hx.2.2.2 _ _ h2 h3 h4).trans_lt (half_lt_self hε)
  have g2 : Tendsto (fun x => av Real.log (u x) (v x)) (tipFilter k) (𝓝 (av Real.log u₀ v₀)) :=
    ((hv.log (h0.trans h1).ne').sub (hu.log h0.ne')).div (hv.sub hu) (sub_pos.2 h1).ne'
  simpa using g1.add g2

end Prim
end TameBins.Last.Chain
