module

public import Intrinsic.Rounded
public import SlopeRule.CapSharp
import Mathlib.Tactic

/-! # Short bins under a cap on their number

`access`: at every price t > 0 the partitions on a fine grid with bins of length at most w n contain
one whose loss plus price is close to the least one, if n^{1/3} w n → ∞.
`reach`: so for one length L n^{-1/3} there is, with probability close to one, a partition on the
grid with at most l n^{1/3} bins, all of them that short, and loss close to G(l) n^{-2/3}. No bins
are cut to make them short. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeBudget
open GeneralPilot SharpRisk OracleCount.Budget FrequencyRule Intrinsic.Rounding
variable {f g : ℝ → ℝ} {t ε δ l : ℝ} {q : ℕ} {G : ℕ → ℕ}

/-- The partitions with knots in {0, 1/G, …, 1} and bins of length at most w n. -/
def gridShort (G : ℕ → ℕ) (w : ℕ → ℝ) : Intrinsic.Menu := fun n _ B =>
  (∀ e ∈ B, OnGrid (G n) e.1 ∧ OnGrid (G n) e.2) ∧ ∀ e ∈ B, e.2 - e.1 ≤ w n

/-- The bins of the pool are on the grid and at most twice as long as a block. -/
theorem pool_short {N m G : ℕ} (hN : 0 < N) (hm : 0 < m) (hGm : N*m ≤ G) {e : ℝ × ℝ}
    (he : e ∈ pool G N m) : (OnGrid G e.1 ∧ OnGrid G e.2) ∧ e.2 - e.1 ≤ 2/N := by
  have hG : 0 < G := (Nat.mul_pos hN hm).trans_le hGm
  obtain ⟨J, hJ, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hl, hr⟩ := local_bounds hm hG he
  have hn : (0:ℝ) < N := by positivity
  have hng : (N:ℝ) ≤ G := by exact_mod_cast (Nat.le_mul_of_pos_right N hm).trans hGm
  constructor
  · obtain ⟨i, j, hij, hj, rfl⟩ := mem_local.mp he
    exact ⟨down_grid hG (node_le_one (Finset.mem_range.mp hJ) hm (hij.le.trans hj)),
      down_grid hG (node_le_one (Finset.mem_range.mp hJ) hm hj)⟩
  · have hu := hr.trans (down_le hG (by positivity))
    have hh := (down_gt hG ((J:ℝ)/N)).trans (one_div_le_one_div_of_le hn hng)
    rw [add_div] at hu
    linarith [show (2:ℝ)/N = 1/N + 1/N by ring]

theorem fine (hG0 : ∀ n, 0 < G n)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) (q m : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (blocks q n:ℝ)*m ≤ ε*G n := by
  have h := ((blocks_ratio q).mul hG.inv_tendsto_atTop).mul_const (m:ℝ)
  rw [mul_zero, zero_mul] at h
  filter_upwards [h.eventually_lt_const he, eventually_gt_atTop 0] with n hi hn
  have hg : (0:ℝ) < G n := by exact_mod_cast hG0 n
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  simp only [Pi.inv_apply] at hi
  rw [← div_le_iff₀ hg]
  exact le_of_eq_of_le (by field_simp) hi.le

/-- Moving the knots to the grid costs little. The proof is that of `small_mean`. -/
theorem small_cost (hG0 : ∀ n, 0 < G n)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) (ht : 0 ≤ t) (h : Dens f g)
    (hq : 0 < q) (hd : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/3 ∧ ∀ᶠ n : ℕ in atTop,
      (∫ X, overhead t ε f g (G n) (blocks q n) (q*q) X ∂iidLaw (densLaw f) n) ≤
        δ*(n:ℝ)^(1/3:ℝ) := by
  let L := (∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/q) (q*q)) / q
  have hc : Tendsto (fun ε : ℝ => 3*ε*L + 0) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun ε : ℝ => 3*ε*L + 0) (𝓝 0) (𝓝 (3*0*L+0)) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using ht'.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε1, hε0⟩ := ((hc.eventually_lt_const hd).and
    ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/3))).and self_mem_nhdsWithin)).exists
  have he : 0 < ε := hε0
  refine ⟨ε, he, hε1, ?_⟩
  have hl := ((blockSumP_tendsto ht h hq hq).const_mul (3*ε)).add
    (grid_err hG q (q*q) hq ε (∫ x in (-1:ℝ)..1, g x ^ 2) (2 + ∫ x in (0:ℝ)..1, g x ^ 2))
  filter_upwards [hl.eventually_lt_const hε, eventually_gt_atTop 0] with n hu hn
  refine (overhead_mean ht h hn (blocks_pos hq hn) (Nat.mul_pos hq hq) (hG0 n) he).2.trans ?_
  rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ)^(1/3:ℝ)), add_div, mul_div_assoc (3*ε)]
  exact hu.le

/-- **Every price can be reached with short bins.** -/
theorem access (h : H1Density f) (hG0 : ∀ n, 0 < G n)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => w n * (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    Intrinsic.PriceAccess f (gridShort G w) := by
  refine Intrinsic.Repairs.access (fun t ht q hq η hη δ hd => ?_) h
  have hm := Nat.mul_pos hq hq
  obtain ⟨ε, he, he', hmean⟩ := small_cost hG0 hG ht.le h.dens hq (mul_pos hd hη)
  apply SharpCount.Mostly.of_bad
  filter_upwards [hmean, fine hG0 hG q (q*q) he, fine hG0 hG q (q*q) one_pos,
    eventually_gt_atTop 0, hw.eventually_ge_atTop (2*q)] with n hu hsize hsize1 hn hwn
  have hN := blocks_pos hq hn
  have hT : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have hi := (overhead_mean ht.le h.dens hn hN hm (hG0 n) he).1
  have hb := SharpCount.markov_scale (ae_of_all _ (overhead_nonneg ht.le he _ _ _ _ _)) hi hu hT hη
  rw [mul_div_cancel_right₀ _ hη.ne'] at hb
  have := h.dens.prob
  rw [sampleLaw, ← h.law_ext]
  refine (measureReal_mono ?_).trans hb
  intro X hx
  by_contra hbig
  obtain ⟨B, hB, hs, hc⟩ := compare ht.le h.dens X hN hm (hG0 n) he he' hsize
  rw [histLoss_ext] at hc
  refine hx ⟨B, hB, ⟨fun e h' => (pool_short hN hm ?_ (hs h')).1, fun e h' =>
    (pool_short hN hm ?_ (hs h')).2.trans ?_⟩, hc.trans (add_le_add le_rfl (not_le.mp hbig).le)⟩
  · rw [one_mul] at hsize1; exact_mod_cast hsize1
  · rw [one_mul] at hsize1; exact_mod_cast hsize1
  · have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have h1 : (n:ℝ)^(1/3:ℝ) ≤ blocks q n * q := by
      rw [← div_le_iff₀ hq']; exact Nat.le_ceil _
    have hN' : (0:ℝ) < blocks q n := by exact_mod_cast hN
    refine le_of_mul_le_mul_right ?_ hT
    refine le_trans ?_ hwn
    rw [div_mul_eq_mul_div, div_le_iff₀ hN']
    linarith

/-- A partition of the family with the cap, bins of length at most 2^L n^{-1/3}, and loss close to
the budget curve. -/
def Good (f : ℝ → ℝ) (l ε : ℝ) (G : ℕ → ℕ) (L n : ℕ) (X : Fin n → ℝ) : Prop :=
  ∃ B, PartitionOn (OnGrid (G n)) B ∧ B.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ ∧ Short (2^L / cbrt n) B ∧
    (n:ℝ)^(2/3:ℝ) * histLoss f X B ≤ budgetG f l + ε

theorem Good.mono {L L' n : ℕ} {X : Fin n → ℝ} (h : Good f l ε G L n X) (hL : L ≤ L') :
    Good f l ε G L' n X := by
  obtain ⟨B, h1, h2, h3, h4⟩ := h
  refine ⟨B, h1, h2, h3.mono ?_, h4⟩
  have : 0 ≤ cbrt n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  gcongr
  norm_num

/-- **One length serves all large n**, up to a small probability. -/
theorem reach (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) (hδ : 0 < δ) (hG0 : ∀ n, 0 < G n)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∃ L : ℕ, SharpCount.Mostly f δ fun n X => Good f l ε G L n X := by
  classical
  by_contra! hbad
  let ok (L n : ℕ) : Prop := ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, Good f l ε G L n X
  have hf (L : ℕ) : ∃ᶠ n in atTop, ¬ ok L n := fun h1 => hbad L (h1.mono fun n hn => not_not.mp hn)
  obtain ⟨φ, hφ, hb⟩ := extraction_forall_of_frequently hf
  -- the length grows along the bad sample sizes
  let β (n : ℕ) : ℕ := Nat.findGreatest (fun L => φ L ≤ n) n
  have hβφ (L : ℕ) : β (φ L) = L := by
    refine le_antisymm ?_ (Nat.le_findGreatest (hφ.id_le L) le_rfl)
    by_contra! hlt
    have h1 : φ (β (φ L)) ≤ φ L :=
      Nat.findGreatest_of_ne_zero (P := fun K => φ K ≤ φ L) rfl (by omega)
    exact absurd (hφ hlt) (not_lt.mpr h1)
  have hβ : Tendsto β atTop atTop := by
    refine tendsto_atTop.mpr fun L => ?_
    filter_upwards [eventually_ge_atTop (max L (φ L))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hw : Tendsto (fun n : ℕ => 2^β n / cbrt n * (n:ℝ)^(1/3:ℝ)) atTop atTop := by
    refine ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hβ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := cbrt_ge_one hn
    change _ = 2^β n / cbrt n * cbrt n
    simp only [Function.comp]
    field_simp
  have hgood := (access h hG0 hG hw).capped h hl hε δ hδ
  obtain ⟨L, hL⟩ := (hφ.tendsto_atTop.eventually hgood).exists
  refine hb L ?_
  obtain ⟨E, h1, h2, h3⟩ := hL
  refine ⟨E, h1, h2, fun X hX => ?_⟩
  obtain ⟨B, b1, ⟨b2, b3⟩, b4, b5⟩ := h3 X hX
  beta_reduce at b3
  rw [hβφ] at b3
  exact ⟨B, ⟨b1.proper, b2, b1.sep, b1.covers⟩, b4, ⟨b1, b3⟩, b5⟩

end OracleCount.SlopeBudget
