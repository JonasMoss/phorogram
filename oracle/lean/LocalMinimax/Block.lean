import LocalMinimax.Pair
import CountClt.PiecesClass

/-! # The risk on one block

Fix the alternatives in all other blocks. Then the risks on block i of any estimator, summed over the five
alternatives in block i, are at least about ½ V² l, where V is the rise of F over the block
and l its length. The block must have n (√F(a+l) - √F(a))² l close to 8/5. -/

open Set MeasureTheory Function
open scoped ENNReal NNReal
noncomputable section
namespace OracleCount.LocalMinimax
open GeneralPilot

variable {ι : Type*} [Fintype ι] {δ lo hi lam h x : ℝ} {F : ℝ → ℝ} {B : Blocks ι} {θ : ι → Fin 5}
  {i : ι} {n : ℕ}

theorem Base.total_pos (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) : 0 < total F B δ θ := by
  have h1 : (∫ _ in (0:ℝ)..1, lo) ≤ total F B δ θ :=
    intervalIntegral.integral_mono_on zero_le_one (by simp) ((H.comp h0 θ).intervalIntegrable _ _)
      fun x _ => (H.mem _).1
  simp at h1
  exact H.pos.trans_le h1

theorem Base.alt_cont (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) :
    Continuous (alt F B δ θ) := (H.comp h0 θ).div_const _

theorem Base.alt_pos (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) (x : ℝ) :
    0 < alt F B δ θ x := div_pos (H.pos.trans_le (H.mem _).1) (H.total_pos h0 θ)

theorem Base.alt_mass (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) :
    ∫ x in (0:ℝ)..1, alt F B δ θ x = 1 := by
  unfold alt
  rw [intervalIntegral.integral_div]
  exact div_self (H.total_pos h0 θ).ne'

theorem Base.alt_lip (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) :
    ∃ K : ℝ≥0, LipschitzOnWith K (alt F B δ θ) (Icc 0 1) := by
  obtain ⟨L, hL, h⟩ := move_lip B h0 θ
  have hm := H.total_pos (B := B) h0 θ
  refine ⟨⟨lam*L/total F B δ θ, div_nonneg (mul_nonneg H.lam0 hL) hm.le⟩,
    LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  change |alt F B δ θ x - alt F B δ θ y| ≤ lam*L/total F B δ θ * |x-y|
  rw [alt, alt, ← sub_div, abs_div, abs_of_pos hm, div_mul_eq_mul_div, mul_assoc]
  gcongr
  exact (H.lip _ _).trans (mul_le_mul_of_nonneg_left (h x y) H.lam0)

theorem Base.alt_h1 (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) :
    H1Density (alt F B δ θ) := by
  obtain ⟨K, hK⟩ := H.alt_lip (B := B) h0 θ
  exact CLT.h1_of_lip (fun x _ => H.alt_pos h0 θ x) hK (H.alt_mass h0 θ)

theorem affinity_comm (p q : ℝ → ℝ) : affinity p q = affinity q p :=
  intervalIntegral.integral_congr fun _ _ => mul_comm _ _

/-- The core of the cell c in a block. -/
def core (δ a l : ℝ) (c : Fin 4) : Set ℝ := Ioc (edge δ a l c + l*δ) (edge δ a l (c+1))

theorem core_disj {a l : ℝ} (hl : 0 < l) (h0 : 0 < δ) (h1 : δ < 1) :
    Pairwise (Function.onFun Disjoint (core δ a l)) := by
  have key (c d : Fin 4) (h : c < d) : Disjoint (core δ a l c) (core δ a l d) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h2 : (((c:ℕ)+1 : ℕ):ℝ) ≤ (d:ℕ) := by exact_mod_cast h
    have h3 : edge δ a l (c+1) ≤ edge δ a l d := by
      unfold edge start
      have : 0 ≤ (1-δ)/4 := by linarith
      gcongr
    have := hx.2; have := hy.1
    nlinarith [mul_pos hl h0]
  intro c d hcd
  rcases hcd.lt_or_gt with h | h
  · exact key c d h
  · exact (key d c h).symm

theorem Base.block_risk : ∃ η : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ℝ → ℝ} {lo hi lam δ h : ℝ} {B : Blocks ι} {i : ι} {n : ℕ}, Base F lo hi lam →
    0 < δ → δ ≤ η → 0 ≤ h → (∀ i, B.l i ≤ h) → lam*h ≤ η → hi*h ≤ η → 1 ≤ η*n →
    (StrictMonoOn F (Icc (B.a i) (B.a i + B.l i)) ∨ StrictAntiOn F (Icc (B.a i) (B.a i + B.l i))) →
    n * (rise F B i * B.l i)^2 ≤ η → |n * (rootRise F B i ^ 2 * B.l i) - 8/5| ≤ η →
    ∀ (θ : ι → Fin 5) (est : (Fin n → ℝ) → ℝ → ℝ), Measurable (uncurry est) →
      ENNReal.ofReal (rise F B i ^ 2 * (B.l i * (1/2 - 4*δ))) ≤
        ∑ k, ∫⁻ X, (∫⁻ x in Ioc (B.a i) (B.a i + B.l i),
          ENNReal.ofReal ((est X x - alt F B δ (update θ i k) x)^2))
            ∂sampleLaw (alt F B δ (update θ i k)) n := by
  obtain ⟨η₀, hη₀, near⟩ := bound_near
  let η := min (1/1000) (η₀/1500)
  have hη1 : η ≤ 1/1000 := min_le_left _ _
  have hη2 : 1500*η ≤ η₀ := by have : η ≤ η₀/1500 := min_le_right _ _; linarith
  refine ⟨η, by positivity, hη1, ?_⟩
  intro ι _ _ F lo hi lam δ h B i n H h0 hδ hh hB hlam hhi hn hF hV hR θ est hest
  have hl := B.pos i
  have hδ1 : δ < 1 := by linarith
  have hF' := hF.imp (fun h => h.monotoneOn) (fun h => h.antitoneOn)
  have hV0 : rise F B i ≠ 0 := by
    have p1 : B.a i ∈ Icc (B.a i) (B.a i + B.l i) := ⟨le_rfl, by linarith⟩
    have p2 : B.a i + B.l i ∈ Icc (B.a i) (B.a i + B.l i) := ⟨by linarith, le_rfl⟩
    rcases hF with h | h
    · exact (sub_pos.mpr (h p1 p2 (by linarith))).ne'
    · exact (sub_neg.mpr (h p1 p2 (by linarith))).ne
  set V := rise F B i with hVdef
  let q (k : Fin 5) : ℝ → ℝ := alt F B δ (update θ i k)
  let m (k : Fin 5) : ℝ := total F B δ (update θ i k)
  have hoth (k j : Fin 5) : ∀ r, r ≠ i → update θ i k r = update θ i j r := fun r hr => by simp [hr]
  have hm (k : Fin 5) : |m k - 1| ≤ η := (H.mass_near h0 hδ1 hh hB _).trans hlam
  have hm0 (k : Fin 5) : 999/1000 ≤ m k := by linarith [(abs_le.mp (hm k)).1]
  have hFa := H.mem (B.a i)
  -- the values of the alternatives on the cores
  let tar (c : Fin 4) (k : Fin 5) : ℝ := (F (B.a i) + V * tgt c k) / m k
  have hval (c : Fin 4) (k : Fin 5) {x : ℝ} (hx : x ∈ core δ (B.a i) (B.l i) c) :
      q k x = tar c k := by
    have := (move_core (θ := update θ i k) h0 hδ1 c (Ioc_subset_Icc_self hx)).2
    simp only [q, alt, tar, m, this, update_self]
    congr 1
    unfold tgt; split_ifs <;> simp_all [rise]
  let y := F (B.a i) / m 0
  let u (c : Fin 4) (k : Fin 5) : ℝ := (tar c k - y)/V
  have hu (c : Fin 4) (k : Fin 5) : |u c k - tgt c k| ≤ η₀ := by
    have e : u c k - tgt c k = F (B.a i) * ((m 0 - m k)/V) / (m k * m 0) + tgt c k * ((1 - m k)/m k) := by
      have a1 : m k ≠ 0 := by linarith [hm0 k]
      have a2 : m 0 ≠ 0 := by linarith [hm0 0]
      simp only [u, tar, y]; field_simp; ring
    have b1 : |(m 0 - m k)/V| ≤ h := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hV0), mul_comm]
      exact (H.mass_pair h0 hδ1 (hoth 0 k) hF').trans (mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _))
    have b2 : 9/10 ≤ m k * m 0 := by nlinarith [hm0 k, hm0 0]
    have b3 : |F (B.a i) * ((m 0 - m k)/V) / (m k * m 0)| ≤ 2*η := by
      rw [abs_div, abs_mul, abs_of_nonneg (H.pos.le.trans hFa.1), abs_of_pos (by linarith : 0 < m k * m 0),
        div_le_iff₀ (by linarith)]
      have : F (B.a i) * |(m 0 - m k)/V| ≤ hi*h :=
        mul_le_mul hFa.2 b1 (abs_nonneg _) (H.pos.le.trans (hFa.1.trans hFa.2))
      have hη0 : 0 ≤ η := by linarith
      nlinarith
    have b4 : |tgt c k * ((1 - m k)/m k)| ≤ 2*η := by
      have t1 : |tgt c k| ≤ 1 := by unfold tgt; split_ifs <;> simp
      have t2 : |(1 - m k)/m k| ≤ 2*η := by
        have := hm0 k
        have hη0 : 0 ≤ η := by linarith
        rw [abs_div, abs_of_pos (by linarith : 0 < m k), div_le_iff₀ (by linarith), abs_sub_comm]
        nlinarith [hm k]
      rw [abs_mul]
      nlinarith [abs_nonneg (tgt c k), abs_nonneg ((1 - m k)/m k)]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hη0 : 0 ≤ η := by linarith
    linarith
  let A (k j : Fin 5) : ℝ := affinity (q k) (q j) ^ n
  have hA (k j : Fin 5) : |A k j - limA k j| ≤ η₀ := by
    have := H.pair_near (n := n) h0 hη1 hδ hh hB hlam hn (hoth k j) hF' hV hR
    simp only [update_self] at this
    exact this.trans hη2
  have hAs (k j : Fin 5) : A k j = A j k :=
    congrArg (fun t : ℝ => t ^ n) (affinity_comm (q k) (q j))
  have hsum := near A u hA hu
  have hqm (k : Fin 5) : Measurable (q k) := (H.alt_cont h0 _).measurable
  have hprob (k : Fin 5) : IsProbabilityMeasure (densLaw (q k)) := (H.alt_h1 h0 _).prob
  -- one cell
  have cell (c : Fin 4) : ENNReal.ofReal (V^2 * bound (kap c) A (u c)) *
      ENNReal.ofReal (B.l i * (1/4 - 2*δ)) ≤
      ∑ k, ∫⁻ x in core δ (B.a i) (B.l i) c, ∫⁻ X, ENNReal.ofReal ((est X x - q k x)^2)
        ∂sampleLaw (q k) n := by
    have hvol : ENNReal.ofReal (B.l i * (1/4 - 2*δ)) ≤ volume (core δ (B.a i) (B.l i) c) := by
      rw [core, Real.volume_Ioc, edge_succ]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    have hmx (k : Fin 5) : Measurable fun x => ∫⁻ X, ENNReal.ofReal ((est X x - q k x)^2)
        ∂sampleLaw (q k) n := by
      refine Measurable.lintegral_prod_left' (f := fun z : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal ((est z.1 z.2 - q k z.2)^2)) ?_
      exact ((hest.sub ((hqm k).comp measurable_snd)).pow_const 2).ennreal_ofReal
    rw [← lintegral_finsetSum _ fun k _ => hmx k]
    refine (mul_le_mul_of_nonneg_left hvol zero_le).trans ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono (Finset.measurable_sum _ fun k _ => hmx k) fun x hx => ?_
    have hT : Measurable fun X : Fin n → ℝ => est X x := hest.comp (measurable_id.prodMk measurable_const)
    have key := bayes_bound (n := n) (p := q) (K := fun k j => V * kap c k j) (C := 2*hi) hqm
      (fun k x => (H.alt_pos h0 _ x).le) (fun k x => by
        have h1 := hm0 k
        have h2 := H.mem (move B δ (update θ i k) x)
        have h3 := H.pos
        change F _ / m k ≤ 2*hi
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (h3.le.trans (h2.1.trans h2.2)) (sub_nonneg.mpr h1), h2.1, h2.2]) (fun k j => by rw [kap_anti]; ring) (tar c) hT
    have e1 : tar c = fun k => y + V * u c k := by
      funext k; simp only [u]; field_simp; ring
    have e2 : bound (fun k j => V * kap c k j) (fun k j => affinity (q k) (q j) ^ n) (tar c) =
        V^2 * bound (kap c) A (u c) := by
      rw [e1]; exact bound_scale (kap_anti c) hAs (u c) y V
    rw [e2] at key
    refine key.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [hval c k hx]
  -- all cells
  have hsub (c : Fin 4) : core δ (B.a i) (B.l i) c ⊆ Ioc (B.a i) (B.a i + B.l i) := fun x hx => by
    have h1 := (move_core (θ := θ) h0 hδ1 c (Ioc_subset_Icc_self hx)).1
    refine ⟨?_, h1.2⟩
    refine lt_of_le_of_lt ?_ hx.1
    have := start_nonneg hδ1 c
    unfold edge; nlinarith [mul_nonneg hl.le this, mul_pos hl h0]
  have hpos : 0 ≤ B.l i * (1/4 - 2*δ) := mul_nonneg hl.le (by linarith)
  calc ENNReal.ofReal (V ^ 2 * (B.l i * (1/2 - 4*δ)))
      ≤ ENNReal.ofReal ((∑ c, V^2 * bound (kap c) A (u c)) * (B.l i * (1/4 - 2*δ))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        have : V^2 * 2 ≤ V^2 * ∑ c, bound (kap c) A (u c) :=
          mul_le_mul_of_nonneg_left hsum.le (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right this hpos]
    _ = ENNReal.ofReal (∑ c, V^2 * bound (kap c) A (u c)) * ENNReal.ofReal (B.l i * (1/4 - 2*δ)) :=
        ENNReal.ofReal_mul' hpos
    _ ≤ (∑ c, ENNReal.ofReal (V^2 * bound (kap c) A (u c))) * ENNReal.ofReal (B.l i * (1/4 - 2*δ)) := by
        gcongr
        exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _
    _ ≤ ∑ c, ∑ k, ∫⁻ x in core δ (B.a i) (B.l i) c, ∫⁻ X, ENNReal.ofReal ((est X x - q k x)^2)
          ∂sampleLaw (q k) n := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun c _ => cell c
    _ ≤ _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [lintegral_lintegral_swap (f := fun X x => ENNReal.ofReal ((est X x - q k x)^2))
          (((hest.sub ((hqm k).comp measurable_snd)).pow_const 2).ennreal_ofReal.aemeasurable)]
        have e (g : Fin 4 → ℝ≥0∞) : ∑ c, g c = ∑' c, g c := (tsum_fintype g).symm
        rw [e]
        refine (lintegral_iUnion (s := core δ (B.a i) (B.l i)) (fun c => measurableSet_Ioc)
          (core_disj hl h0 hδ1) _).symm.trans_le ?_
        exact lintegral_mono_set (iUnion_subset hsub)

end OracleCount.LocalMinimax
