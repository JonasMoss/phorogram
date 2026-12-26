module

public import CantorBins.StairFull
public import TameBins.FlatTheorem
import Mathlib.Tactic

/-!
# Full best cores on a flat interval

A full best core of a density of the class has nearly the greatest number of bins on each flat
interval (`flat_full`). The first part is the counting argument for good samples (`inside_full`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins
open TameBins.FlatPiece
open FreeCuts (Knot below upto)
open TameBins.Gap (IsBest knots)
open OracleCount.CLT (aff winHi)
open OracleCount (inside mem_inside iidLaw draw)

variable {n K : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {α β c e η ε t : ℝ}

/-- **A full best core has nearly all possible knots in a flat interval.** This is `inside_ge` in
`TameBins/FlatMove.lean`, for the core itself. Only meetings at observations can be missing, at most
two on each line. -/
theorem inside_full (hf : Integrable f) (hn : 0 < n) (hD : IsClosed D) (hS : Setup f n D X α β c)
    (hY : Nice (smp α β X))
    (he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e)
    (hK : 0 < K) (hε : 0 ≤ ε) (hT : FlatPiece.Stable K η ε (smp α β X))
    (hη : 4*e ≤ η * √(num' α β X))
    (h : IsBest f D X s) (hF : Full X s) :
    (ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) : ℝ) - (3*ε*√(num' α β X) + 3*K + 1) ≤
      Rest.inside (Icc α β) s := by
  classical
  have hlt := hS.lt
  have g := sub_pos.2 hlt
  obtain ⟨t₁, t₂, H⟩ := (structure_flat hf hn hD hS he h).2
  set k := num' α β X with hk
  set Y := smp α β X with hYdef
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  let w : ℝ := 1/K
  have hw : 0 < w := by positivity
  have hKw : (K:ℝ)*w = 1 := by simp only [w]; field_simp
  let bad (m : ℕ) : Prop := t₁ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w)) ∨
    t₂ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w))
  let S := (Finset.range K).filter fun m => ¬ bad m
  let B := (Finset.range K).filter bad
  have mono {x y : ℝ} (h : x < y) : aff α β x < aff α β y := by unfold aff; nlinarith
  have monole {x y : ℝ} (h : x ≤ y) : aff α β x ≤ aff α β y := by unfold aff; nlinarith
  have a0 : aff α β 0 = α := by unfold aff; ring
  have a1 : aff α β 1 = β := by unfold aff; ring
  have cellm (m : ℕ) (hm : m < K) : (0:ℝ) ≤ m*w ∧ m*w+w ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    have : ((m:ℝ)+1) ≤ K := by exact_mod_cast hm
    calc (m:ℝ)*w+w = (m+1)*w := by ring
      _ ≤ K*w := by gcongr
      _ = 1 := hKw
  -- at most two bad cells
  have hB : B.card ≤ 2 := by
    have one (x : ℝ) : ((Finset.range K).filter fun m : ℕ =>
        x ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w))).card ≤ 1 := by
      have key {i j : ℕ} (hi : x ∈ Ioo (aff α β (i*w)) (aff α β (i*w+w)))
          (hj : x ∈ Ioo (aff α β (j*w)) (aff α β (j*w+w))) : ¬ i < j := fun hij => by
        have : ((i:ℝ)+1) ≤ j := by exact_mod_cast hij
        have := monole (show (i:ℝ)*w+w ≤ j*w by nlinarith)
        linarith [hi.2, hj.1]
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      exact le_antisymm (not_lt.1 (key hj hi)) (not_lt.1 (key hi hj))
    have : B ⊆ ((Finset.range K).filter fun m : ℕ => t₁ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w))) ∪
        (Finset.range K).filter fun m : ℕ => t₂ ∈ Ioo (aff α β (m*w)) (aff α β (m*w+w)) := by
      intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      rcases h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have := one t₁; have := one t₂
    omega
  -- the lines in the good cells
  have lines : ∀ m ∈ S, ∃ r d : ℝ, |r + d * aff α β (m*w) - lam X α β (aff α β (m*w))| ≤ 4*e ∧
      |r + d * aff α β (m*w+w) - lam X α β (aff α β (m*w+w))| ≤ 4*e ∧
      (0 < d → ∀ z : Knot, aff α β (m*w) < z.1 → z.1 ≤ aff α β (m*w+w) → (z.2:ℝ) = r + d*z.1 →
        0 < z.2 → z.2 < n → On s z) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    obtain ⟨c1, c2⟩ := cellm m (Finset.mem_range.1 h1)
    have h3 := not_or.1 h2
    exact H _ _ (a0.symm.le.trans (monole c1)) (mono (by linarith))
      ((monole c2).trans a1.le) h3.1 h3.2
  choose! r d l1 l2 l3 using lines
  let c' (m : ℕ) : ℝ := r m + d m * α - below X α
  let d' (m : ℕ) : ℝ := d m * (β-α)
  obtain ⟨Z, z1, z2⟩ := cells_meet hY.inj hw S c' d'
  have n2 : S.card ≤ K := (Finset.card_filter_le _ _).trans (by simp)
  -- the meetings at observations
  choose! m hm hd x x1 x2 x3 using fun κ hκ => (z2 κ hκ).2.2
  let G : Finset (Fin k) := (S.filter fun i => 0 < d' i).biUnion
    fun i => (toFinite (onGrid (c' i) (d' i) Y)).toFinset
  have hG : G.card ≤ 2*K := by
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun i hi => ?_)).trans ?_
    · rw [← Set.ncard_eq_toFinset_card]
      exact hY.grid _ _ (Finset.mem_filter.1 hi).2.ne'
    · rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans n2)
  let Zb := Z.filter fun κ => ∃ i, Y i = x κ
  have hZb : Zb.card ≤ 2*K := by
    refine le_trans ?_ hG
    have hb : ∀ κ ∈ Zb, ∃ i, Y i = x κ := fun κ hκ => (Finset.mem_filter.1 hκ).2
    rcases Zb.eq_empty_or_nonempty with h0 | ⟨κ₀, h0⟩
    · simp [h0]
    have : Nonempty (Fin k) := ⟨(hb κ₀ h0).choose⟩
    choose! φ hφ using hb
    refine Finset.card_le_card_of_injOn φ (fun κ hκ => ?_) fun κ hκ κ' hκ' e => ?_
    · have hκZ := (Finset.mem_filter.1 hκ).1
      refine Finset.mem_biUnion.2 ⟨m κ, Finset.mem_filter.2 ⟨hm κ hκZ, hd κ hκZ⟩, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨κ, by rw [hφ κ hκ]; exact x3 κ hκZ⟩
    · rw [← x2 κ (Finset.mem_filter.1 hκ).1, ← x2 κ' (Finset.mem_filter.1 hκ').1, ← hφ κ hκ,
        ← hφ κ' hκ', e]
  -- the other meetings are knots
  have hZ : ∀ κ ∈ Z \ Zb, κ + below X α ∈ counts (Icc α β) s := by
    intro κ hκ
    obtain ⟨hκZ, hκb⟩ := Finset.mem_sdiff.1 hκ
    have hno : ∀ i, Y i ≠ x κ := fun i hi => hκb (Finset.mem_filter.2 ⟨hκZ, i, hi⟩)
    obtain ⟨k0, kk, -⟩ := z2 κ hκZ
    have hmS := hm κ hκZ
    have hdm := hd κ hκZ
    have x1 := x1 κ hκZ
    have x2 := x2 κ hκZ
    have x3 := x3 κ hκZ
    set m := m κ
    set x := x κ
    have hmK := Finset.mem_range.1 (Finset.mem_filter.1 hmS).1
    obtain ⟨c1, c2⟩ := cellm m hmK
    have x0 : 0 < x := c1.trans_lt x1.1
    have xl : x < 1 := by
      by_contra hx1
      have h1 : below Y x = k := by
        rw [below_ncard]
        have : {i | Y i < x} = univ := by
          ext i; simpa using (hY.mem i).2.trans_le (not_lt.1 hx1)
        rw [this, Set.ncard_univ]; simp [hk]
      omega
    have hI : aff α β x ∈ Ioo α β := ⟨a0.symm.trans_lt (mono x0), (mono xl).trans_eq a1⟩
    have hb := below_part hlt X (t := x) ⟨x0.le, xl.le⟩
    have hne := num_eq hlt X
    change below Y x + _ = _ at hb
    change k + _ = _ at hne
    have hnn := (FreeCuts.below_le_upto X β).trans (FreeCuts.upto_le X β)
    have hbel : below X (aff α β x) = κ + below X α := by rw [← hb, x2]
    have hon : On s (aff α β x, κ + below X α) := by
      refine l3 m hmS (pos_of_mul_pos_left hdm g.le) _ (mono x1.1) (monole x1.2) ?_
        (by simp only; omega) (by simp only; omega)
      have : r m + d m * aff α β x - below X α = κ := by rw [← line_aff]; exact x3
      push_cast; linarith
    refine mem_counts.2 ⟨(aff α β x, κ + below X α), ?_, Ioo_subset_Icc_self hI, rfl⟩
    refine hon.resolve_right ?_
    rintro ⟨u, p, q, v, e1, e2, e3, e4, e5⟩
    refine hF u p q v e1 ?_ _ e2 e3 (fun i hi => ?_) (by rw [hbel]; exact e5)
    · by_contra h9
      have h9 : (q.2 : ℝ) - p.2 ≤ 0 := by
        have : (q.2 : ℝ) ≤ p.2 := by exact_mod_cast not_lt.1 h9
        linarith
      exact absurd e4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h9 (sub_nonneg.2 (e2.trans e3).le)))
    · -- an observation there is an observation of `Y`
      simp only at hi
      let A := inside X (Ico α β)
      have h3 : i ∈ A := mem_inside.mpr (by rw [hi]; exact Ioo_subset_Ico_self hI)
      obtain ⟨j, hj⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h3
      refine hno j ?_
      change (X (A.orderEmbOfFin rfl j) - α)/(β-α) = x
      rw [hj, hi]; unfold aff; field_simp; ring
  have n1 : Z.card ≤ Rest.inside (Icc α β) s + 1 + 2*K := by
    have h1 : (Z \ Zb).card ≤ (counts (Icc α β) s).card :=
      Finset.card_le_card_of_injOn (fun κ => κ + below X α) (fun κ hκ => hZ κ hκ)
        fun a _ b _ hab => Nat.add_right_cancel hab
    have h2 := (inside_card (I := Icc α β) ordConnected_Icc (core_iff.1 h.1).2.1).1
    have h3 := Finset.card_le_card_sdiff_add_card (s := Z) (t := Zb)
    omega
  have n3 : ∀ m ∈ S, (ups (line 0 k) Y (cellAt w m) : ℝ) ≤
      ups (line (c' m) (d' m)) Y (cellAt w m) + ε*√k/K := by
    intro m hm
    have hmK := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
    have h1 := (hT m hmK).2 (c' m) (d' m) (by
      refine le_trans (le_of_eq ?_) ((l1 m hm).trans hη)
      rw [line_aff, lam_aff hlt]; congr 1; ring) (by
      refine le_trans (le_of_eq ?_) ((l2 m hm).trans hη)
      rw [line_aff, lam_aff hlt]; congr 1; ring)
    linarith [(abs_le.1 h1).1]
  have n4 : (ups (line 0 k) Y (Ioc 0 1) : ℝ) =
      ∑ m ∈ S, (ups (line 0 k) Y (cellAt w m) : ℝ) +
        ∑ m ∈ B, (ups (line 0 k) Y (cellAt w m) : ℝ) := by
    have h1 := ups_sum (line 0 k) Y hw.le K
    rw [hKw] at h1
    rw [h1, add_comm]; push_cast
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have n5 : ∑ m ∈ B, (ups (line 0 k) Y (cellAt w m) : ℝ) ≤ 2*(ε*√k) := by
    refine (Finset.sum_le_card_nsmul _ _ (ε*√k) fun m hm =>
      (hT m (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)).1).trans ?_
    rw [nsmul_eq_mul]
    have : (B.card:ℝ) ≤ 2 := by exact_mod_cast hB
    gcongr
  have n6 : ∑ m ∈ S, (ups (line 0 k) Y (cellAt w m) : ℝ) ≤ Z.card + K + ε*√k := by
    refine (Finset.sum_le_sum n3).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ m ∈ S, (ups (line (c' m) (d' m)) Y (cellAt w m) : ℝ)) ≤ Z.card + S.card := by
      exact_mod_cast z1
    have h2 : (S.card:ℝ) ≤ K := by exact_mod_cast n2
    have h3 : (S.card:ℝ) * (ε*√k/K) ≤ ε*√k := by
      calc _ ≤ (K:ℝ)*(ε*√k/K) := by gcongr
        _ = _ := by field_simp
    linarith
  have n7 : (Z.card:ℝ) ≤ Rest.inside (Icc α β) s + 1 + 2*K := by exact_mod_cast n1
  rw [n4]; linarith

/-- **On a flat interval a full best core has nearly the greatest number of bins**, for most samples
and for all such cores at once. The proof follows `flat_compare` for good samples. -/
theorem flat_full (hf : Shape f) (hD : IsDomain f D) {K' : ℕ} {J : Fin K' → Set ℝ} (hJ : Flats f J)
    (k : Fin K') {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ I : (Fin n → ℝ) → ℝ,
      Mean (samples f n) I δ ∧ ∀ᵐ X ∂samples f n, I X < 1 → ∀ s, IsBest f D X s → Full X s →
        onFlat winHi f (J k) n (draw n X) ≤
          Rest.inside (Icc (sInf (J k)) (sSup (J k))) s + δ * √n := by
  classical
  have hden := hf.density
  have hprob := hden.prob
  have hint := hden.integrable
  obtain ⟨C₁, hC₁, E1⟩ := err_moment
  obtain ⟨cc, -, hlt, hE, -⟩ := (hJ.flat k).shape hden
  obtain ⟨hp0, hp1⟩ := flat_ends hden (hJ.flat k)
  have hR (n : ℕ) := flat_restricts hden (hJ.flat k) n
  obtain ⟨edα, edβ⟩ := edges hf hD hJ k
  have hset (n : ℕ) := ae_setup hden hD (hJ.flat k) n
  have hhi (n : ℕ) (hn : 0 < n) := flat_hi hden (hJ.flat k) hn
  have hlocα {ε ρ₀ : ℝ} := err_local (ε := ε) (ρ₀ := ρ₀) hden D (sInf (J k))
  have hlocβ {ε ρ₀ : ℝ} := err_local (ε := ε) (ρ₀ := ρ₀) hden D (sSup (J k))
  have hmany {ε : ℝ} := many_near (ε := ε) hden (sInf (J k)) (sSup (J k)) (hp1 ▸ hp0)
  set α := sInf (J k)
  set β := sSup (J k)
  set p := (law f).real (Ico α β)
  have hp : 0 < p := hp1 ▸ hp0
  -- the constants
  let ε₁ : ℝ := δ/5
  have hε₁ : 0 < ε₁ := by positivity
  let ε : ℝ := min ε₁ (δ/6)
  have hε : 0 < ε := by positivity
  obtain ⟨K, η, -, hK, hη, hst⟩ := tube_stable hε 0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hst
  choose F hF1 hF2 hF3 using hN₀
  let Q₀ : ℝ := 1 + C₁/ε₁
  have hQ₀ : 1 ≤ Q₀ := le_add_of_nonneg_right (by positivity)
  let η' : ℝ := η*√(p/2)
  have hη' : 0 < η' := by positivity
  let ω : ℝ := min ε₁ (η'/16)
  have hω : 0 < ω := by positivity
  let ρ₀ : ℝ := min 1 (η'/(16*(Q₀+1)))
  have hρ₀ : 0 < ρ₀ := by positivity
  obtain ⟨ρ₁, r1, r1', L1⟩ := hlocα hω hρ₀
  obtain ⟨ρ₂, r2, r2', L2⟩ := hlocβ hω hρ₀
  obtain ⟨κ₁, k1, M1⟩ := edα.near hint (sq_pos_of_pos r1)
  obtain ⟨κ₂, k2, M2⟩ := edβ.near hint (sq_pos_of_pos r2)
  let κ : ℝ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min k1 k2
  have hsq : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hmany hε₁, hsq.eventually_ge_atTop (2*(3*K+4)/δ),
    hsq.eventually_gt_atTop ((Q₀+1)/κ), hsq.eventually_ge_atTop (16/η'),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(N₀+1)/p)]
    with n hn2 hmany e1 e2 e3 e4
  have hn : 0 < n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.2 hn1
  have hs2 : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn0.le
  have hsamp : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := E1 f D hden n hn2
  obtain ⟨B₁, b1, b1', b1''⟩ := L1 n hn
  obtain ⟨B₂, b2, b2', b2''⟩ := L2 n hn
  let G (j : ℕ) : (Fin j → ℝ) → ℝ := if h : N₀ ≤ j then (F j h).indicator fun _ => 1 else fun _ => 0
  have hG (j : ℕ) : Mean (iidLaw uniformLaw j) (G j) ε := by
    by_cases h : N₀ ≤ j
    · simp only [G, h, dite_true]; exact mean_ind (hF1 j h) (hF2 j h)
    · simp only [G, h, dite_false]
      exact ⟨fun _ => le_rfl, integrable_const _, by simpa using hε.le⟩
  -- the parts of the error
  let G' (X : Fin n → ℝ) : ℝ := G _ (smp α β X)
  have mG : Mean (samples f n) G' ε₁ := by
    obtain ⟨h1, h2⟩ := split_integral measurableSet_Ico (hR n) (V := G) (fun j => (hG j).int)
      fun j => (hG j).le
    exact ⟨fun X => (hG _).nonneg _, h1, h2.trans (min_le_left _ _)⟩
  let A₁ : Set (Fin n → ℝ) := {X | (num α β X : ℝ) < p/2*n}
  let A₂ : Set (Fin n → ℝ) := {X | Q₀ < q X}
  have m1 : Mean (samples f n) (A₁.indicator fun _ => 1) ε₁ := mean_ind
    (measurableSet_lt (measurable_from_top.comp (measurable_num α β)) measurable_const) hmany
  have m2 : Mean (samples f n) (A₂.indicator fun _ => 1) ε₁ := by
    refine mean_ind (measurableSet_lt measurable_const q1) ?_
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => pow_nonneg (q2 X) 32) q3
      (Q₀^32)
    have h2 : (samples f n).real A₂ ≤ (samples f n).real {X | Q₀^32 ≤ q X^32} :=
      measureReal_mono (fun X (hX : Q₀ < q X) =>
        (pow_le_pow_left₀ (by linarith) hX.le 32 : Q₀^32 ≤ q X^32)) (measure_ne_top _ _)
    have h3 : Q₀ ≤ Q₀^32 := le_self_pow₀ hQ₀ (by norm_num)
    have h4 : C₁ ≤ ε₁*Q₀ := by
      simp only [Q₀]; rw [mul_add, mul_div_cancel₀ _ hε₁.ne']; linarith
    have h5 : Q₀ * (samples f n).real A₂ ≤ Q₀ * ε₁ := by
      calc Q₀ * (samples f n).real A₂ ≤ Q₀^32 * (samples f n).real {X | Q₀^32 ≤ q X^32} := by gcongr
        _ ≤ C₁ := h1.trans q4
        _ ≤ Q₀*ε₁ := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have m3 : Mean (samples f n) (B₁.indicator fun _ => 1) ε₁ :=
    mean_ind b1 (b1'.trans (min_le_left _ _))
  have m4 : Mean (samples f n) (B₂.indicator fun _ => 1) ε₁ :=
    mean_ind b2 (b2'.trans (min_le_left _ _))
  let I (X : Fin n → ℝ) : ℝ := G' X + A₁.indicator (fun _ => 1) X + A₂.indicator (fun _ => 1) X +
    B₁.indicator (fun _ => 1) X + B₂.indicator (fun _ => 1) X
  have mI : Mean (samples f n) I (ε₁+ε₁+ε₁+ε₁+ε₁) := (((mG.add m1).add m2).add m3).add m4
  refine ⟨I, ⟨mI.nonneg, mI.int, mI.le.trans (le_of_eq (by simp only [ε₁]; ring))⟩, ?_⟩
  obtain ⟨c₀, hset⟩ := hset n
  have hnice : ∀ᵐ X ∂samples f n, Nice (smp α β X) :=
    split_ae measurableSet_Ico (hR n) (p := fun _ Y => Nice Y) fun j _ => ae_nice j
  have hstab : ∀ᵐ X ∂samples f n, N₀ ≤ num' α β X → G' X < 1 → FlatPiece.Stable K η ε (smp α β X) :=
    split_ae measurableSet_Ico (hR n)
      (p := fun j Y => N₀ ≤ j → G j Y < 1 → FlatPiece.Stable K η ε Y)
      fun j _ => by
        by_cases h : N₀ ≤ j
        · filter_upwards [hF3 j h] with Y hY _ hg
          refine hY fun hYF => ?_
          simp only [G, h, dite_true, indicator_of_mem hYF, lt_irrefl] at hg
        · exact ae_of_all _ fun Y h' => absurd h' h
  filter_upwards [hset, hnice, hstab, q5, b1'', b2'', hhi n hn] with
    X x1 x2 x3 x5 x6 x7 x8 hI1 s hbest hF
  have hIcc : Icc α β ⊆ D := x1.sub
  have hαD : α ∈ D := hIcc ⟨le_rfl, hlt.le⟩
  have hβD : β ∈ D := hIcc ⟨hlt.le, le_rfl⟩
  have hflat : (onFlat winHi f (J k) n (draw n X) : ℝ) = meetNo (smp α β X) := by rw [x8]; rfl
  rw [hflat]
  set S := √n * q X + 1
  have hS0 : 0 ≤ S := by have := q2 X; positivity
  have hI0 := mI.nonneg X
  have i1 : 0 ≤ A₁.indicator (fun _ => (1:ℝ)) X := m1.nonneg X
  have i2 : 0 ≤ A₂.indicator (fun _ => (1:ℝ)) X := m2.nonneg X
  have i3 : 0 ≤ B₁.indicator (fun _ => (1:ℝ)) X := m3.nonneg X
  have i4 : 0 ≤ B₂.indicator (fun _ => (1:ℝ)) X := m4.nonneg X
  have i5 := mG.nonneg X
  -- a good sample
  simp only [I] at hI1
  have out {A : Set (Fin n → ℝ)} (h : A.indicator (fun _ => (1:ℝ)) X < 1) : X ∉ A := fun hA => by
    rw [indicator_of_mem hA] at h; exact lt_irrefl _ h
  have g1 : p/2*n ≤ num' α β X := not_lt.1 (out (A := A₁) (by linarith))
  have g2 : q X ≤ Q₀ := not_lt.1 (out (A := A₂) (by linarith))
  have g3 := x6 (out (by linarith))
  have g4 := x7 (out (by linarith))
  have g5 : (N₀:ℝ) + 1 ≤ num' α β X := by
    rw [div_le_iff₀ hp] at e4; linarith
  have g6 : N₀ ≤ num' α β X := by exact_mod_cast (by linarith : (N₀:ℝ) ≤ num' α β X)
  have g7 : 0 < num' α β X := by
    have : (0:ℝ) < num' α β X := by
      have : (0:ℝ) ≤ N₀ := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hT := x3 g6 (by linarith)
  have hSQ : S ≤ √n * (Q₀+1) := by
    have := mul_le_mul_of_nonneg_left g2 hs.le
    simp only [S]; linarith
  have hSκ : S < κ*n := by
    rw [div_lt_iff₀ hκ] at e2
    calc S ≤ √n*(Q₀+1) := hSQ
      _ < √n*(√n*κ) := by gcongr
      _ = κ*n := by rw [← mul_assoc, hs2, mul_comm]
  let e : ℝ := ω*√n + 1 + ρ₀*S
  have hω0 : 0 ≤ ω*√n + 1 := by positivity
  have he : ∀ s, IsBest f D X s → Padded D s → Small f X s α e ∧ Small f X s β e := by
    intro s h hP
    have t1 := small_near g3 x5 hS0 hω0 r1 (r1'.trans (min_le_left _ _)) hαD h
      (M1 n X S s hn hS0 x5 (hSκ.trans_le (by gcongr; exact min_le_left _ _)) h hP)
    have t2 := small_near g4 x5 hS0 hω0 r2 (r2'.trans (min_le_left _ _)) hβD h
      (M2 n X S s hn hS0 x5 (hSκ.trans_le (by gcongr; exact min_le_right _ _)) h hP)
    have z1 : ω*√n + 1 + ρ₁*S ≤ e := by simp only [e]; gcongr
    have z2 : ω*√n + 1 + ρ₂*S ≤ e := by simp only [e]; gcongr
    exact ⟨⟨t1.1.trans z1, fun u v h1 h2 h3 => (t1.2 u v h1 h2 h3).trans z1⟩,
      ⟨t2.1.trans z2, fun u v h1 h2 h3 => (t2.2 u v h1 h2 h3).trans z2⟩⟩
  have hkn : num' α β X ≤ n := num_le α β X
  have hskn : √(num' α β X : ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast hkn)
  have heη : 4*e ≤ η*√(num' α β X) := by
    have y1 : ω*√n ≤ η'/16*√n := by gcongr; exact min_le_right _ _
    have y2 : ρ₀*S ≤ η'/16*√n := by
      calc ρ₀*S ≤ η'/(16*(Q₀+1)) * (√n*(Q₀+1)) := by gcongr; exact min_le_right _ _
        _ = η'/16*√n := by field_simp
    have y3 : 1 ≤ η'/16*√n := by
      rw [div_le_iff₀ hη'] at e3; linarith
    have y4 : η'*√n ≤ η*√(num' α β X) := by
      simp only [η']
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      gcongr
    simp only [e]
    have : 0 ≤ η'*√n := by positivity
    linarith
  have hKn : 3*(K:ℝ)+4 ≤ δ/2*√n := by
    rw [div_le_iff₀ hδ] at e1; linarith
  have hεn : 3*ε*√(num' α β X) ≤ δ/2*√n := by
    have : ε ≤ δ/6 := min_le_right _ _
    calc 3*ε*√(num' α β X) ≤ 3*(δ/6)*√n := by gcongr
      _ = _ := by ring
  have h1 := inside_full hint hn hD.closed x1 x2 he hK hε.le hT heη hbest hF
  have h3 : (meetNo (smp α β X) : ℝ) ≤ ups (line 0 (num' α β X)) (smp α β X) (Ioc 0 1) + 3 := by
    exact_mod_cast meet_le x2
  linarith

end CantorBins.Stair
