module

public import CantorBins.SlowNext
import Mathlib.Tactic

/-!
# The limit of the stages

`tower`: there is a continuous slope `g ≥ 0` that is positive somewhere in each interval and zero up
to a set of measure `θ`, and the density `dens g` meets the requirements of all stages. The
requirement `Q K` is chosen for a positive slope, `Q' K` for a slope `t K` that is zero on many
short intervals. The sets where `g` and `t K` are zero are almost the same for large `K`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins

/-- A countable union with small measures. -/
theorem union_small {A : ℕ → Set ℝ} {r : ℝ} {c : ℕ → ℝ} (hA : ∀ j, A j ⊆ Icc 0 1)
    (h : ∀ j, volume.real (A j) ≤ c j) (hc : ∀ n, ∑ j ∈ Finset.range n, c j ≤ r) :
    volume.real (⋃ j, A j) ≤ r := by
  have h1 := tendsto_measure_iUnion_accumulate (μ := (volume : Measure ℝ)) (s := A)
  have hfin : volume (⋃ j, A j) ≠ ∞ := ((measure_mono (iUnion_subset hA)).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have h2 := (ENNReal.tendsto_toReal hfin).comp h1
  refine le_of_tendsto h2 (.of_forall fun n => ?_)
  have h3 : volume.real (accumulate A n) ≤ ∑ j ∈ Finset.range (n + 1), volume.real (A j) := by
    have : accumulate A n = ⋃ j ∈ Finset.range (n + 1), A j := by
      ext x; simp [accumulate]
    rw [this]; exact measureReal_biUnion_finset_le _ _
  exact (h3.trans (Finset.sum_le_sum fun j _ => h j)).trans (hc _)

theorem half_sum (θ : ℝ) (K n : ℕ) : ∑ j ∈ Finset.range n, θ * (1 / 2 : ℝ) ^ (K + j + 2) =
    θ * (1 / 2) ^ (K + 1) * (1 - (1 / 2) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

variable {B θ : ℝ} {M r : ℕ → ℝ} {Q : ℕ → (ℝ → ℝ) → Prop} {Q' : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  {S : ℕ → Stage} {t : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}

/-- **The limit.** -/
theorem tower_limit (hB : 0 < B) (hB4 : B ≤ 1 / 4) (hθ : 0 < θ) (hr : ∀ K : ℕ, r K ≤ 1 / (K + 1))
    (hS : ∀ K, Good B M Q K (S K)) (h0 : ∀ x, (S 0).h x ≤ (S 0).β)
    (hL : ∀ K, Link B (fun K => θ * (1 / 2) ^ (K + 2)) r Q' K (S K) (S (K + 1)) (t K) (δ K)) :
    ∃ g, Slope g ∧ (∀ x, g x ≤ B) ∧
      (∀ b c : ℝ, 0 ≤ b → b < c → c ≤ 1 → ∃ x ∈ Icc b c, 0 < g x) ∧
      volume.real {x ∈ Icc (0 : ℝ) 1 | g x ≠ 0} ≤ θ ∧ ∀ K, Q K (dens g) ∧ Q' K (t K) (dens g) ∧
        volume.real {x ∈ Icc (0 : ℝ) 1 | t K x = 0 ∧ g x ≠ 0} ≤ θ * (1 / 2) ^ (K + 2) ∧
        volume.real {x ∈ Icc (0 : ℝ) 1 | t K x ≠ 0 ∧ g x = 0} ≤ θ * (1 / 2) ^ (K + 2) := by
  -- uniform convergence
  have hd x K : dist ((S K).h x) ((S (K + 1)).h x) ≤ B / 4 * (1 / 2) ^ K := by
    rw [dist_comm, Real.dist_eq]
    exact ((hL K).change x).trans (le_of_eq (by ring))
  have hlim x : ∃ y, Tendsto (fun K => (S K).h x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) (B / 4) (by norm_num) (hd x))
  choose g hg using hlim
  have hdist K x : |(S K).h x - g x| ≤ B / 2 * (1 / 2) ^ K := by
    have := dist_le_of_le_geometric_of_tendsto (1 / 2) (B / 4) (by norm_num) (hd x) (hg x) K
    rw [Real.dist_eq] at this
    exact this.trans (le_of_eq (by ring))
  have hpow : Tendsto (fun K : ℕ => B / 2 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul
      (B / 2)
  have hunif : TendstoUniformly (fun K x => (S K).h x) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hpow.eventually_lt_const hε] with K hK x
    rw [dist_comm, Real.dist_eq]
    exact (hdist K x).trans_lt hK
  have cg : Continuous g := hunif.continuous (.of_forall fun K => (hS K).smooth.continuous)
  have hle K x : (S K).h x ≤ B := ((hS K).le x).trans
    (mul_le_of_le_one_right hB.le (by have : (0 : ℝ) < (1 / 2) ^ (K + 1) := by positivity
                                      linarith))
  have gB x : g x ≤ B := le_of_tendsto' (hg x) fun K => hle K x
  have g0 x : 0 ≤ g x := ge_of_tendsto' (hg x) fun K => ((hS K).pos x).le
  have sg : Slope g := ⟨cg, g0, fun x => (gB x).trans hB4⟩
  have sS K : Slope (S K).h :=
    ⟨(hS K).smooth.continuous, fun x => ((hS K).pos x).le, fun x => (hle K x).trans hB4⟩
  -- the integrals of the slopes
  have p1 K j : ∀ x ∈ Icc (0 : ℝ) 1, |prim (S (K + j)).h x - prim (S K).h x| ≤
      ((S K).e - (S (K + j)).e) / 2 := by
    induction j with
    | zero => intro x _; simp
    | succ j ih =>
      intro x hx
      have h1 := abs_le.1 (ih x hx)
      have h2 := abs_le.1 ((hL (K + j)).prim_le x hx)
      rw [← add_assoc, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have p2 K : ∀ x ∈ Icc (0 : ℝ) 1, |prim g x - prim (S K).h x| ≤ (S K).e / 2 := by
    intro x hx
    have h1 : Tendsto (fun j => prim (S j).h x) atTop (𝓝 (prim g x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hpow
      rw [Real.dist_eq, prim, prim, ← intervalIntegral.integral_sub
        ((hS j).smooth.continuous.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
        (C := B / 2 * (1 / 2) ^ j) (f := fun y => (S j).h y - g y) fun y _ => hdist j y
      rw [sub_zero, abs_of_nonneg hx.1] at this
      exact this.trans (mul_le_of_le_one_right (by positivity) hx.2)
    have h2 := (h1.comp (tendsto_add_atTop_nat K)).sub_const (prim (S K).h x)
    refine le_of_tendsto' h2.abs fun j => ?_
    have := p1 K j x hx
    rw [add_comm K j] at this
    exact this.trans (by linarith [(hS (j + K)).tol])
  -- positive slopes stay
  have frozen {K : ℕ} {x : ℝ} (hx : 2 * (S K).β ≤ (S K).h x) : g x = (S K).h x := by
    have h1 : ∀ j, (S (K + j)).h x = (S K).h x ∧ 2 * (S (K + j)).β ≤ (S (K + j)).h x := by
      intro j
      induction j with
      | zero => exact ⟨rfl, hx⟩
      | succ j ih =>
        have h2 := (hL (K + j)).frozen x ih.2
        rw [← add_assoc, h2]
        exact ⟨ih.1, le_trans (by linarith [(hL (K + j)).level_le]) ih.2⟩
    refine tendsto_nhds_unique ((hg x).comp (tendsto_add_atTop_nat K)) ?_
    refine tendsto_const_nhds.congr fun j => ?_
    have := (h1 j).1
    rw [add_comm K j] at this
    exact this.symm
  -- a slope below the level becomes zero, up to a small set
  have low K : volume.real {x ∈ Icc (0 : ℝ) 1 | (S K).h x ≤ (S K).β ∧ g x ≠ 0} ≤
      θ * (1 / 2) ^ (K + 1) := by
    let A : ℕ → Set ℝ := fun j => {x ∈ Icc (0 : ℝ) 1 | (S (K + j)).h x ≤ (S (K + j)).β ∧
      ¬ (S (K + j + 1)).h x ≤ (S (K + j + 1)).β}
    have hA j : A j ⊆ Icc 0 1 := fun x hx => hx.1
    refine (measureReal_mono (s₂ := ⋃ j, A j) ?_ ?_).trans (union_small hA
      (fun j => (hL (K + j)).bad) fun n => ?_)
    · rintro x ⟨hx, h1, h2⟩
      by_contra h3
      have h4 : ∀ j, (S (K + j)).h x ≤ (S (K + j)).β := by
        intro j
        induction j with
        | zero => exact h1
        | succ j ih =>
          by_contra h5
          exact h3 (mem_iUnion.2 ⟨j, hx, ih, h5⟩)
      have h5 : g x ≤ 0 := by
        refine le_of_tendsto_of_tendsto' ((hg x).comp (tendsto_add_atTop_nat K))
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)).comp (tendsto_add_atTop_nat K)) fun j => ?_
        have := h4 j
        rw [add_comm K j] at this
        exact this.trans (hS (j + K)).level_le
      exact h2 (le_antisymm h5 (g0 x))
    · exact ((measure_mono (iUnion_subset hA)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    · rw [half_sum]
      exact mul_le_of_le_one_right (by positivity)
        (by have : (0 : ℝ) < (1 / 2) ^ n := by positivity
            linarith)
  have around {h : ℝ → ℝ} (hh : Slope h) {e : ℝ}
      (hp : ∀ x ∈ Icc (0 : ℝ) 1, |prim g x - prim h x| ≤ e / 2) : Around (dens h) e (dens g) :=
    ⟨sg.density, isDomain_dens g, fun x hx =>
      (dens_close sg hh hp hx).trans (le_of_eq (by ring))⟩
  refine ⟨g, sg, gB, fun b c hb hbc hc => ?_, ?_, fun K => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.2 hbc)
    obtain ⟨x, hx, h1⟩ := (hL K).top b c hb hc ((hr K).trans hK.le)
    exact ⟨x, hx, (frozen h1).symm ▸ (hS (K + 1)).pos x⟩
  · refine ((low 0).trans' (unit_mono fun x _ hx => ⟨h0 x, hx⟩)).trans ?_
    norm_num; linarith
  · exact (hS K).req _ (around (sS K) (p2 K))
  · refine (hL K).req' _ (around (hL K).nice.slope fun x hx => ?_)
    exact (abs_sub_le _ (prim (S (K + 1)).h x) _).trans
      (by linarith [p2 (K + 1) x hx, (hL K).mid x hx])
  · exact (low (K + 1)).trans' (unit_mono fun x _ hx => ⟨(hL K).zero x hx.1, hx.2⟩)
  · refine (hL K).small.trans' (unit_mono fun x _ hx => ⟨hx.1, ?_⟩)
    by_contra! h1
    exact ((hS (K + 1)).pos x).ne' ((frozen h1).symm.trans hx.2)

/-- **The construction.** For each stage the requirement `Q K` holds for all densities close enough
to `dens h` for any positive slope `h`. The requirement `Q' K t` holds for all densities close
enough to `dens t` for any slope `t` that is zero only on intervals shorter than `r K`. Then one
density `dens g` with a slope that is mostly zero meets all requirements. -/
theorem tower (hB : 0 < B) (hB4 : B ≤ 1 / 4) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hr0 : ∀ K, 0 < r K) (hr : ∀ K : ℕ, r K ≤ 1 / (K + 1))
    (hQ : ∀ K h, Nice h → (∀ x, 0 < h x) → ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens h) δ f → Q K f)
    (hQ' : ∀ (K : ℕ) t, Nice t → Short (r K) t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ f, Around (dens t) δ f → Q' K t f) :
    ∃ g, Slope g ∧ (∀ x, g x ≤ B) ∧
      (∀ b c : ℝ, 0 ≤ b → b < c → c ≤ 1 → ∃ x ∈ Icc b c, 0 < g x) ∧
      volume.real {x ∈ Icc (0 : ℝ) 1 | g x ≠ 0} ≤ θ ∧ (∀ K, Q K (dens g)) ∧
      ∃ t : ℕ → ℝ → ℝ, ∀ K, Nice (t K) ∧ Short (r K) (t K) ∧ Q' K (t K) (dens g) ∧
        volume.real {x ∈ Icc (0 : ℝ) 1 | t K x = 0 ∧ g x ≠ 0} ≤ θ * (1 / 2) ^ (K + 2) ∧
        volume.real {x ∈ Icc (0 : ℝ) 1 | t K x ≠ 0 ∧ g x = 0} ≤ θ * (1 / 2) ^ (K + 2) := by
  have hη (K : ℕ) : 0 < θ * (1 / 2 : ℝ) ^ (K + 2) := by positivity
  have hη1 (K : ℕ) : θ * (1 / 2 : ℝ) ^ (K + 2) < 1 :=
    (mul_le_of_le_one_right hθ.le (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hθ1
  choose κ c M _ _ hu using fun K => exists_wave (hη K) (hη1 K)
  obtain ⟨s₀, g₀, l₀⟩ := first_stage (Q := Q) hB hB4 ((abs_nonneg _).trans ((hu 0).le 0)) hQ
  choose F t δ hF hL using fun K (s : {s // Good B M Q K s}) =>
    next_stage (η := fun K => θ * (1 / 2) ^ (K + 2)) hB hB4 hη hr0 hu hQ hQ' s.2
  let S : ∀ K, {s // Good B M Q K s} := fun K =>
    Nat.rec ⟨s₀, g₀⟩ (fun K s => ⟨F K s, hF K s⟩) K
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := tower_limit (S := fun K => (S K).1) (t := fun K => t K (S K))
    (δ := fun K => δ K (S K)) hB hB4 hθ hr (fun K => (S K).2) l₀ fun K => hL K (S K)
  exact ⟨g, h1, h2, h3, h4, fun K => (h5 K).1, fun K => t K (S K), fun K =>
    ⟨(hL K (S K)).nice, (hL K (S K)).short, (h5 K).2⟩⟩

end CantorBins
