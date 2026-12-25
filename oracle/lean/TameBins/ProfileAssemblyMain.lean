module

public import TameBins.ProfileAssemblyLimit
public import TameBins.ProfileAssemblyWindow
public import TameBins.ProfileTailsMain
public import TameBins.SparseMain
import Mathlib.Tactic

/-!
# The contents law for index below 3/2, from the functions `ρ`, the laws and the ends

Section 7 of `oracle/notes/contents-proof.md`. Index 1 is the sparse law. For index in `(1, 3/2)`
each leading end has a window with a law of large numbers, and few bins meet all other places.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Assembly
open OracleCount (Bins occupied sizeCount meets)
open TameBins.Sparse TameBins.Sparse.Step

variable {n N : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s r₀ : Fin N → ℝ}
  {r₁ : Fin N → EReal} {a : Fin N → ℝ} {W : ℕ → ℝ} {ε θ : ℝ} {K : ℕ}

/-- All bins and the bins of the regions, for `k = 0` and for each `k ≥ 1`. -/
theorem tally_regions {B : Bins} (hn : 0 < n) (hB : OracleCount.LineFit X B)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j)))
    (hO : 0 < occupied X B) :
    |(occupied X B : ℝ) - ∑ i, (tally n (endIn (s i) (r₀ i) (r₁ i) X B) 0 : ℝ)| ≤
        meets X B (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ + (N : ℝ) * N ∧
      ∀ k, |(sizeCount X B (k + 1) : ℝ) -
          ∑ i, (tally n (endIn (s i) (r₀ i) (r₁ i) X B) (k + 1) : ℝ)| ≤
        meets X B (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ + (N : ℝ) * N := by
  constructor
  · refine le_trans ?_ (region_count hB hs hd n)
    refine le_of_eq_of_le ?_ (Finset.abs_sum_le_sum_abs _ _)
    rw [occupied_sum hn X B hO, Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.range n)]
    simp [tally]
  · intro k
    refine le_trans ?_ (region_count hB hs hd (k + 1))
    simp only [tally, Nat.add_one_ne_zero, ite_false]
    exact Finset.single_le_sum (f := fun k => |(sizeCount X B (k + 1) : ℝ) -
      ∑ i, (endIn (s i) (r₀ i) (r₁ i) X B (k + 1) : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.self_mem_range_succ k)

/-- The errors of the parts add up. -/
theorem sum_error {m w U M : ℝ} {b : Fin N → ℝ} (h : |m - ∑ i, b i| ≤ U + M)
    (hb : ∀ i, |b i - w * a i| ≤ θ * a i) (hU : U ≤ θ * ∑ i, a i) (hM : M ≤ θ * ∑ i, a i) :
    |m - w * ∑ i, a i| ≤ 3 * θ * ∑ i, a i := by
  have h1 : |∑ i, b i - w * ∑ i, a i| ≤ θ * ∑ i, a i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)
  linarith [abs_sub_le m (∑ i, b i) (w * ∑ i, a i)]

/-- **One good sample.** -/
theorem good (hn : 0 < n) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j)))
    (hA : 0 < ∑ i, a i) (hW0 : 0 < W 0) (hW : ∀ k, 0 ≤ W (k + 1) / W 0)
    (hs1 : HasSum (fun k => W (k + 1) / W 0) 1)
    (hK : 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, W (k + 1) / W 0) (hθ : 2 * (3 * θ) ≤ W 0)
    (hθK : K * (4 * (3 * θ) / W 0) ≤ ε / 4) (hN : (N : ℝ) * N ≤ θ * ∑ i, a i)
    (hR : ∀ i, ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P → ∀ k ∈ Finset.range (K + 1),
      |(tally n (endIn (s i) (r₀ i) (r₁ i) X P) k : ℝ) - W k * a i| ≤ θ * a i)
    (hU : ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      (meets X P (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ : ℝ) ≤ θ * ∑ i, a i)
    {c : List ℕ} (hbest : ∀ τ : ℝ, 0 < τ → ∃ B, NearD D f X τ B ∧ occupied X B = c.length ∧
      ∀ k, 1 ≤ k → sizeCount X B k = c.count k) :
    ∑' k, |share c (k + 1) - W (k + 1) / W 0| ≤ ε := by
  obtain ⟨τ₁, t1, w1⟩ := Finite.common_tol Finset.univ fun i _ => hR i
  obtain ⟨τ₂, t2, w2⟩ := hU
  obtain ⟨B, hB, hocc, hsize⟩ := hbest (min τ₁ τ₂) (lt_min t1 t2)
  have w1 := fun i => w1 B (hB.mono (min_le_left _ _)) i (Finset.mem_univ i)
  have w2 := w2 B (hB.mono (min_le_right _ _))
  have hO : 0 < occupied X B := by
    obtain ⟨e, he, h⟩ := hB.1.1.covers ⟨0, hn⟩
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, OracleCount.sampleMass_pos.2 ⟨_, h⟩⟩⟩
  obtain ⟨h1, h2⟩ := tally_regions hn hB.1.1 hs hd hO
  have h3 := shares_law hn hO hA hW0 hW hs1 hK hθ hθK
    (sum_error h1 (fun i => w1 i 0 (by simp)) w2 hN) fun k hk =>
      sum_error (h2 k) (fun i => w1 i (k + 1) (by simpa using hk)) w2 hN
  rw [hocc] at h3
  refine le_of_eq_of_le (tsum_congr fun k => ?_) h3
  rw [hsize (k + 1) (by omega), share]

/-- `1 ≤ index f`, by definition. -/
theorem one_le_index (f : ℝ → ℝ) : 1 ≤ index f := le_self_add

/-- **Index in `(1, 3/2)`.** -/
theorem law_of_window {ρ : ℕ → ℝ → ℝ} (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f)
    (hD : IsDomain f D) (h1 : 1 < index f) (h2 : index f < 3 / 2)
    (hw0 : 0 < weight ρ (index f).toReal 0)
    (hwi : ∀ k, IntegrableOn (fun s => ρ k s * s ^ (-(1 / (index f).toReal))) (Ioi 0))
    (hq0 : ∀ k, 0 ≤ lawOf ρ (index f).toReal (k + 1))
    (hq1 : HasSum (fun k => lawOf ρ (index f).toReal (k + 1)) 1) (hε : 0 < ε) :
    Likely f D fun _ c => ∑' k, |share c (k + 1) - lawOf ρ (index f).toReal (k + 1)| ≤ ε := by
  have hdens := hf.density
  obtain ⟨hp1, -⟩ := Tails.index_real h1 h2
  obtain ⟨N, s, z, a, d, hN, hs, ha, hd, hT⟩ := tails_goal f D hf hl hD h1 h2
  set p := (index f).toReal
  have hp0 : 0 < p := by linarith
  let W (k : ℕ) : ℝ := weight ρ p k / p
  have hW0 : 0 < W 0 := div_pos hw0 hp0
  have hlaw (k : ℕ) : lawOf ρ p k = W k / W 0 := by
    rw [lawOf, ite_eq_right hp1.ne', div_div_div_cancel_right₀ hp0.ne']
  simp only [hlaw] at hq0 hq1 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, W (k + 1) / W 0 :=
    (Tendsto.eventually_const_le (by linarith : 1 - ε / 4 < 1) hq1.tendsto_sum_nat).exists
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  obtain ⟨θ, hθ, hθ1, hθ2, hθ3⟩ : ∃ θ : ℝ, 0 < θ ∧ 2 * (3 * θ) ≤ W 0 ∧
      K * (4 * (3 * θ) / W 0) ≤ ε / 4 ∧ (N + 1) * θ < δ := by
    have e1 : Tendsto (fun θ : ℝ => 2 * (3 * θ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun θ : ℝ => 2 * (3 * θ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have e2 : Tendsto (fun θ : ℝ => K * (4 * (3 * θ) / W 0)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun θ : ℝ =>
        K * (4 * (3 * θ) / W 0)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e3 : Tendsto (fun θ : ℝ => (N + 1) * θ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun θ : ℝ => (N + 1) * θ).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((e1.eventually_le_const hW0).and ((e2.eventually_le_const (by positivity)).and
        (e3.eventually_lt_const hδ)))).exists
  -- first `v`, then `n`
  obtain ⟨v, hv, hdv, hIv⟩ : ∃ v ∈ Ioo (0 : ℝ) (1 / 4), d v ≤ θ * θ ∧ ∀ k ∈ Finset.range (K + 1),
      |(∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) - W k| < θ / 2 := by
    have e4 : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
    refine (e4.and
      ((hd.eventually_le_const (mul_pos hθ hθ)).and
        ((Finset.eventually_all _).2 fun k _ => ?_))).exists
    simpa [Real.dist_eq] using
      (window_weight hp0 (hwi k)).eventually (Metric.ball_mem_nhds _ (half_pos hθ))
  obtain ⟨κ, M, R, R₁, Y, α, β, hκ, hκM, hwin, hdis, hlim, hmeet⟩ := hT v hv
  have hone (i) := hlim i (fun _ => 1) continuousOn_const
  have hcount := fun i => window_count hρ hκ hκM (hwin i) (ha i) (hone i)
    (fun k => hlim i (ρ k) (hρ.cont k)) (K + 1) (half_pos hθ)
  have hA : Tendsto (fun n => ∑ i, a i n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (ha ⟨0, hN⟩)
    filter_upwards [eventually_all.2 fun i => (ha i).eventually_ge_atTop 0] with n hn
    exact Finset.single_le_sum (f := fun i => a i n) (fun i _ => hn i) (Finset.mem_univ _)
  filter_upwards [eventually_gt_atTop 0, hdis, hmeet, eventually_all.2 hcount,
    eventually_all.2 fun i => window_order (hwin i), eventually_all.2 fun i =>
      (ha i).eventually_gt_atTop 0, hA.eventually_gt_atTop 0,
    hA.eventually_ge_atTop ((N : ℝ) * N / θ)] with n hn hdis hmeet hcount hord ha0 hA0 hAN
  have := hdens.prob_samples n
  choose l r hset htal using fun i =>
    between_seg (hord i).1 (hκ.trans_le hκM) (hord i).2.1 (hord i).2.2.1 (hord i).2.2.2
  have hside (i) : {x | s i * x ∈ between (fun x => f (s i * x)) n (R i n) (R₁ i n) (α i n)
      (β i n)} = side (s i) (l i) (r i) := by rw [hset i]; rfl
  simp only [hside] at hdis hmeet
  simp only [htal] at hcount
  -- the exceptional samples
  let P : Fin N → Set (Fin n → ℝ) := fun i => {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
    NearD {x | s i * x ∈ D} (fun x => f (s i * x)) (fun j => s i * X j) τ P →
      ∀ k ∈ Finset.range (K + 1), |(tally n (lastIn (l i) (r i) (fun j => s i * X j) P) k : ℝ) -
        (∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) * a i n| ≤ θ / 2 * a i n}
  let Q : Set (Fin n → ℝ) := {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
    (meets X B (⋃ i, side (s i) (l i) (r i))ᶜ : ℝ) ≤ θ * ∑ i, a i n}
  have hP (i) : samples f n (P i) ≤ ENNReal.ofReal θ := by
    have := (hord i).1.density.prob_samples n
    refine le_of_eq_of_le (samples_side hdens (hs i) n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
      NearD {x | s i * x ∈ D} (fun x => f (s i * x)) X τ P →
        ∀ k ∈ Finset.range (K + 1), |(tally n (lastIn (l i) (r i) X P) k : ℝ) -
          (∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) * a i n| ≤ θ / 2 * a i n}) ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hcount i).trans (half_le_self hθ.le))
  have hQ : samples f n Q ≤ ENNReal.ofReal θ := by
    refine (meet_markov hdens hD hmeet (mul_pos hθ hA0)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (mul_pos hθ hA0), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdv hA0.le
  have hsub : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      ∑' k, |share c (k + 1) - W (k + 1) / W 0| ≤ ε)} ≤ᵐ[samples f n]
      ((⋃ i, P i) ∪ Q : Set (Fin n → ℝ)) := by
    filter_upwards [Finite.ae_links hdens hD n, ae_not_first hdens hD n,
      Finite.ae_not_last hdens D n, ae_mem hdens hD n] with X g1 g2 g3 g4 g5
    by_contra g6
    have g6 : X ∉ ((⋃ i, P i) ∪ Q : Set (Fin n → ℝ)) := g6
    simp only [mem_union, mem_iUnion, not_or, not_exists] at g6
    obtain ⟨k1, k2⟩ := g6
    refine g5 ⟨g1.1, fun c hc => ?_⟩
    refine good hn hs hdis hA0 hW0 hq0 hq1 hK hθ1 hθ2 ((div_le_iff₀' hθ).1 hAN) (fun i => ?_)
      (not_not.1 k2) (g1.2 c hc)
    obtain ⟨τ, hτ, g7⟩ := region_tol hdens.integrable hD.interval g2 (fun j => g3 j (g4 j)) (hs i)
      (Q := fun u => ∀ k ∈ Finset.range (K + 1), |(tally n u k : ℝ) -
        (∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) * a i n| ≤ θ / 2 * a i n)
      (not_not.1 (k1 i))
    refine ⟨τ, hτ, fun B hB k hk => ?_⟩
    have g8 := g7 B hB k hk
    have g9 : |(∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) * a i n - W k * a i n| ≤
        θ / 2 * a i n := by
      rw [← sub_mul, abs_mul, abs_of_pos (ha0 i)]
      exact mul_le_mul_of_nonneg_right (hIv k hk).le (ha0 i).le
    linarith [abs_sub_le (tally n (endIn (s i) (l i) (r i) X B) k : ℝ)
      ((∫ w in 2 * v..1 / v, ρ k (w ^ (-p)) * w ^ (-p)) * a i n) (W k * a i n)]
  have hm := (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hP i)) hQ))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul N.cast_nonneg, ← ENNReal.ofReal_add (by positivity) hθ.le] at hm
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hm).trans_lt (by linarith)

end Assembly

open Assembly in
/-- **The contents law for index below 3/2**, from the functions `ρ` and their laws. -/
theorem low_of (h : ProfileGoal) (h' : LawsGoal) : LowContentsLaw := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨hw, hq, hc⟩ := h' ρ hρ
  refine ⟨lawOf ρ, hq, fun k _ => ite_eq_left rfl, hc, fun f D hf hl hD h2 ε hε => ?_⟩
  rcases (one_le_index f).eq_or_lt with h1 | h1
  · have h3 := sparse_law f D hf hl hD h1.symm ε hε
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h3
    have := hf.density.prob_samples n
    refine measureReal_mono (fun X hX hX' => hX ⟨hX'.1, fun c hc => ?_⟩) (measure_ne_top _ _)
    have h4 := (hX'.2 c hc).2
    simpa only [← h1, ENNReal.toReal_one, lawOf, ite_true] using h4
  · obtain ⟨hp1, hp2⟩ := Tails.index_real h1 h2
    obtain ⟨g1, g2⟩ := hq _ ⟨hp1.le, hp2⟩
    obtain ⟨g3, g4⟩ := hw _ ⟨hp1, hp2⟩
    exact law_of_window hρ hf hl hD h1 h2 g3 g4 g1 g2 hε

end TameBins.Profile
