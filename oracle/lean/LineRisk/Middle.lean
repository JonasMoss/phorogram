module

public import LineRisk.Chain
public import LineRisk.MidLimit
public import SharpRisk.KnotRisk

/-! # The middle part of the upper bound

The nodes of the mesh on [1/4,3/4] are moved to the line, and there down to the nearest knot in S.
One variable bounds the loss of the resulting chain for all sets S that are fine in the middle. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f φ γ ρ : ℝ → ℝ} {o W d ε : ℝ} {n N m : ℕ} {S : Set ℝ}

/-- The first block inside [1/4,3/4] and the first block after it. -/
def midL (N : ℕ) : ℕ := ⌈(N:ℝ)/4⌉₊
def midR (N : ℕ) : ℕ := ⌊3*(N:ℝ)/4⌋₊

theorem mid_eq (hN : 0 < N) : mid N = Finset.Ico (midL N) (midR N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  ext J
  rw [mem_mid, MidBlock, Finset.mem_Ico, midL, midR, Nat.ceil_le, Nat.lt_iff_add_one_le (n := ⌊_⌋₊),
    Nat.le_floor_iff (by positivity), le_div_iff₀ hN', div_le_iff₀ hN']
  push_cast
  constructor
  · rintro ⟨-, h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith, by linarith⟩
    have : (J:ℝ) < N := by linarith
    exact_mod_cast this

theorem midL_le (hN : 4 ≤ N) : midL N ≤ midR N := by
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
  rw [midR, Nat.le_floor_iff (by positivity)]
  have := (Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)/4 by positivity)).le
  rw [midL]; linarith

theorem midL_mem (hN : 0 < N) : (midL N:ℝ)/N ∈ Icc (1/4:ℝ) (1/4+1/N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := Nat.le_ceil ((N:ℝ)/4)
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)/4 by positivity)).le
  rw [← midL] at h1 h2
  rw [mem_Icc, le_div_iff₀ hN', div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
  constructor <;> linarith

theorem midR_mem (hN : 0 < N) : (midR N:ℝ)/N ∈ Icc (3/4-1/N:ℝ) (3/4) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := Nat.floor_le (show 0 ≤ 3*(N:ℝ)/4 by positivity)
  have h2 := (Nat.lt_floor_add_one (3*(N:ℝ)/4)).le
  rw [← midR] at h1 h2
  rw [mem_Icc, le_div_iff₀ hN', div_le_iff₀ hN', sub_mul, one_div_mul_cancel hN'.ne']
  constructor <;> linarith

/-- ρ takes each point of the window to a knot in S at distance at most d below. -/
def Down (S : Set ℝ) (ρ : ℝ → ℝ) (d o W : ℝ) : Prop :=
  ∀ y ∈ Icc (1/4:ℝ) (3/4), ρ (o+W*y) ∈ S ∧ ρ (o+W*y) ≤ o+W*y ∧ o+W*y - ρ (o+W*y) ≤ d

open scoped Classical in
/-- The map ρ in the coordinates of [0,1]. Outside [1/4,3/4] it does nothing. -/
def unitDown (ρ : ℝ → ℝ) (o W : ℝ) (y : ℝ) : ℝ :=
  if y ∈ Icc (1/4:ℝ) (3/4) then (ρ (o+W*y) - o)/W else y

theorem unitDown_eq (hW : 0 < W) {y : ℝ} (hy : y ∈ Icc (1/4:ℝ) (3/4)) :
    o + W*unitDown ρ o W y = ρ (o+W*y) := by
  rw [unitDown, ite_eq_left hy]; field_simp; ring

theorem unitDown_mem (hW : 0 < W) (h : Down S ρ d o W) (hd : 0 ≤ d) (hd1 : d/W ≤ 1/8) :
    ∀ z ∈ Icc (0:ℝ) 1, unitDown ρ o W z ∈ (univ : Set ℝ) ∧ 0 ≤ unitDown ρ o W z ∧
      unitDown ρ o W z ≤ z ∧ z - unitDown ρ o W z ≤ d/W := by
  intro z hz
  by_cases h1 : z ∈ Icc (1/4:ℝ) (3/4)
  · obtain ⟨-, h2, h3⟩ := h z h1
    have h4 := unitDown_eq (ρ := ρ) (o := o) hW h1
    have h5 : unitDown ρ o W z ≤ z := by
      have : W*unitDown ρ o W z ≤ W*z := by linarith
      exact le_of_mul_le_mul_left this hW
    have h6 : z - unitDown ρ o W z ≤ d/W := by
      rw [le_div_iff₀ hW]; linarith
    exact ⟨mem_univ _, by linarith [h1.1], h5, h6⟩
  · rw [unitDown, ite_eq_right h1]
    exact ⟨mem_univ _, hz.1, le_rfl, by rw [sub_self]; positivity⟩

theorem mid_node (hm : 0 < m) {J i : ℕ} (hJ : J ∈ mid N) (hi : i ≤ m) :
    node N m J i ∈ Icc (1/4:ℝ) (3/4) := by
  have h := (mem_mid.mp hJ).2
  exact ⟨h.1.trans (node_ge_first N m J i), (node_le_last hm hi N J).trans h.2⟩

/-- The chain in the middle, with its loss on the line. -/
theorem mid_chain (hW : 0 < W) (h : Down S ρ d o W) (hN : 4 ≤ N) (hm : 0 < m)
    (hd : d/W < 1/((N:ℝ)*m)) (X : Fin n → ℝ) :
    ρ (o+W*((midL N:ℝ)/N)) ≤ ρ (o+W*((midR N:ℝ)/N)) ∧
    ∃ C, Patch (· ∈ S) (ρ (o+W*((midL N:ℝ)/N))) (ρ (o+W*((midR N:ℝ)/N))) C ∧
      n * lossOf f X C = ∑ J ∈ mid N, opt (fun i j => n * binLossOf f X
        (ρ (o+W*node N m J i)) (ρ (o+W*node N m J j))) m := by
  have hN0 : 0 < N := by omega
  have hNm : (0:ℝ) < (N:ℝ)*m := by exact_mod_cast Nat.mul_pos hN0 hm
  have hs (J : ℕ) (hJ : J ∈ mid N) (i j : ℕ) (hij : i < j) (hj : j ≤ m) :
      ρ (o+W*node N m J i) < ρ (o+W*node N m J j) := by
    have h1 := (h _ (mid_node hm hJ (hij.le.trans hj))).2.1
    have h2 := (h _ (mid_node hm hJ hj)).2.2
    have h3 : (1:ℝ) ≤ (j:ℝ)-i := by
      have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      linarith
    have h4 : 1/((N:ℝ)*m) ≤ node N m J j - node N m J i := by
      rw [node_sub]; exact div_le_div_of_nonneg_right h3 hNm.le
    have h5 := (div_lt_iff₀ hW).mp (hd.trans_le h4)
    linarith
  have hch (J : ℕ) (h0 : midL N ≤ J) (h1 : J < midR N) : J ∈ mid N := by
    rw [mid_eq hN0]; exact Finset.mem_Ico.mpr ⟨h0, h1⟩
  have hend (J : ℕ) : ρ (o+W*node N m J m) = ρ (o+W*(((J+1:ℕ):ℝ)/N)) := by
    rw [node_end N J hm]; push_cast; rfl
  have h1 := join_patch (S := S) f X (s := fun J => ρ (o+W*((J:ℝ)/N)))
    (c := fun J => opt (fun i j => n * binLossOf f X
        (ρ (o+W*node N m J i)) (ρ (o+W*node N m J j))) m) (midL_le hN)
    (fun J h0 h1 => by
      have := (hs J (hch J h0 h1) 0 m hm le_rfl).le
      rwa [node_first, hend] at this)
    fun J h0 h1 => by
      have := chain_patch (S := S) f X (s := fun i => ρ (o+W*node N m J i)) (hs J (hch J h0 h1))
        (fun i hi => (h _ (mid_node hm (hch J h0 h1) hi)).1) m le_rfl
      simp only [node_first, hend] at this
      exact this
  rwa [← mid_eq hN0] at h1

/-- The chain on the line has the cost of the moved chain of the copy. -/
theorem mid_cost {X Y : Fin n → ℝ} (hc : Copy f φ X Y o W (1/8) (7/8)) (h : Down S ρ d o W)
    (hd : 0 ≤ d) (hd1 : d/W ≤ 1/8) (hN : 0 < N) (hm : 0 < m) (hdm : d/W < 1/((N:ℝ)*m)) {J : ℕ}
    (hJ : J ∈ mid N) : W * opt (fun i j => n * binLossOf f X
        (ρ (o+W*node N m J i)) (ρ (o+W*node N m J j))) m =
      opt (moveCost φ Y (unitDown ρ o W) N m J) m := by
  have hρ := unitDown_mem hc.hW h hd hd1
  rw [← opt_smul _ hc.hW.le]
  refine opt_congr fun i j hij hj => ?_
  have hi := mid_node hm hJ (hij.le.trans hj)
  have hj' := mid_node hm hJ hj
  have h1 := hρ (node N m J i) ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have h2 := hρ (node N m J j) ⟨by linarith [hj'.1], by linarith [hj'.2]⟩
  rw [moveCost, hc.bin (by linarith [h1.2.2.2, hi.1])
    (move_node hρ hN hm hdm (mem_mid.mp hJ).1 hij hj) (by linarith [h2.2.2.1, hj'.2]),
    unitDown_eq hc.hW hi, unitDown_eq hc.hW hj']
  ring

/-- **The middle.** One variable bounds the chains of all sets S that are fine in the middle. -/
theorem middle_upper : ∃ A : ℝ, 0 < A ∧ ∀ {f φ γ : ℝ → ℝ} {o W : ℝ}, LineH1 f → Dens φ γ →
    0 < W → (∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) → ∀ (n N m : ℕ) (d ε : ℝ),
    2 ≤ n → 4 ≤ N → 0 < m → 0 ≤ d → d/W ≤ 1/8 → (2 + ∫ x in (0:ℝ)..1, γ x ^ 2) * (d/W) ≤ 1/2 →
    0 < ε → ε ≤ 1/3 → d/W ≤ ε*(1/((N:ℝ)*m)) →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw f)) ∧
      W * (n * ∫ X, U X ∂sampleLaw n (tailLaw f)) ≤
        (1+3*ε) * (∑ J ∈ mid N, ∫ X, blockOpt φ X N m J ∂iidLaw (densLaw φ) n) +
        m * (4*n*(d/W)/N * (∫ x in (-1:ℝ)..1, γ x ^ 2) + 8*(N:ℝ)^2*m*(m+1)/ε *
          (A * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2) * (d/W) + 1/n))) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ (S : Set ℝ) (ρ : ℝ → ℝ), Down S ρ d o W →
        ρ (o+W*((midL N:ℝ)/N)) ≤ ρ (o+W*((midR N:ℝ)/N)) ∧
        ∃ C, Patch (· ∈ S) (ρ (o+W*((midL N:ℝ)/N))) (ρ (o+W*((midR N:ℝ)/N))) C ∧
          lossOf f X C ≤ U X := by
  obtain ⟨A, hA, herr⟩ := knot_err
  refine ⟨A, hA, fun {f φ γ o W} h hD hW hφ n N m d ε hn hN4 hm hd hd8 hd2 hε hε1 hdm => ?_⟩
  have := hD.prob
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  have hn0 : 0 < n := by omega
  have hN : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd0 : 0 ≤ d/W := by positivity
  have hdm' : d/W < 1/((N:ℝ)*m) := by
    have h0 : 0 < 1/((N:ℝ)*m) := by positivity
    nlinarith
  choose! V hVi hVe hV using herr φ γ hD n hn (d/W) hd0 hd2
  set e := A * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2) * (d/W) + 1/n) / n
  let I (J : ℕ) : ℝ := ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, γ x ^ 2
  have hI (J : ℕ) : 0 ≤ I J :=
    intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith) fun _ => sq_nonneg _
  have hz (J : ℕ) (hJ : J ∈ mid N) (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      node N m J i ∈ Icc (0:ℝ) 1 := ⟨node_nonneg N m J i,
    node_le_one (mem_mid.mp hJ).1 hm (Finset.mem_range_succ_iff.mp hi)⟩
  have hSi (J : ℕ) (hJ : J ∈ mid N) : Integrable
      (fun X => ∑ i ∈ Finset.range (m+1), V (node N m J i) X) (iidLaw (densLaw φ) n) :=
    integrable_finsetSum _ fun i hi => hVi _ (hz J hJ i hi)
  have hSe (J : ℕ) (hJ : J ∈ mid N) :
      (∫ X, ∑ i ∈ Finset.range (m+1), V (node N m J i) X ∂iidLaw (densLaw φ) n) ≤ (m+1)*e := by
    rw [integral_finsetSum _ fun i hi => hVi _ (hz J hJ i hi)]
    refine (Finset.sum_le_card_nsmul _ _ e fun i hi => hVe _ (hz J hJ i hi)).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hb (J : ℕ) (hJ : J ∈ mid N) :
      Integrable (fun X => blockOpt φ X N m J) (iidLaw (densLaw φ) n) :=
    integrable_blockOpt hD hn0 hm (mem_mid.mp hJ).1
  let G (J : ℕ) (X : Fin n → ℝ) : ℝ := (1+3*ε) * blockOpt φ X N m J +
    m * (2*n*(d/W)/N * I J + 8*n*N*m/ε * ∑ i ∈ Finset.range (m+1), V (node N m J i) X)
  have hi2 (J : ℕ) (hJ : J ∈ mid N) : Integrable (fun X => 2*n*(d/W)/N * I J +
      8*n*N*m/ε * ∑ i ∈ Finset.range (m+1), V (node N m J i) X) (iidLaw (densLaw φ) n) :=
    (integrable_const _).add ((hSi J hJ).const_mul _)
  have hGi (J : ℕ) (hJ : J ∈ mid N) : Integrable (G J) (iidLaw (densLaw φ) n) :=
    ((hb J hJ).const_mul _).add ((hi2 J hJ).const_mul _)
  have hGe (J : ℕ) (hJ : J ∈ mid N) : (∫ X, G J X ∂iidLaw (densLaw φ) n) ≤
      (1+3*ε) * (∫ X, blockOpt φ X N m J ∂iidLaw (densLaw φ) n) +
        m * (2*n*(d/W)/N * I J + 8*n*N*m/ε * ((m+1)*e)) := by
    simp only [G]
    rw [integral_add ((hb J hJ).const_mul _) ((hi2 J hJ).const_mul _), integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) ((hSi J hJ).const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have := hSe J hJ
    gcongr
  obtain ⟨Q, _, Φ, hΦ, hcopy⟩ := exists_couple h hD hW hφ n
  obtain ⟨H, hHi, hHe, hH⟩ := couple_avg hΦ
    ((integrable_finsetSum (mid N) hGi).div_const (W*n))
  refine ⟨H, hHi, ?_, ?_⟩
  · rw [hHe, integral_div, ← mul_assoc, mul_div_cancel₀ _ (by positivity),
      integral_finsetSum _ hGi]
    refine (Finset.sum_le_sum hGe).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h1 : 2*n*(d/W)/N * ∑ J ∈ mid N, I J ≤
        4*n*(d/W)/N * ∫ x in (-1:ℝ)..1, γ x ^ 2 := by
      calc _ ≤ 2*n*(d/W)/N * (2 * ∫ x in (-1:ℝ)..1, γ x ^ 2) :=
            mul_le_mul_of_nonneg_left ((mid_sum_le hI).trans (window_sum hD hN)) (by positivity)
        _ = _ := by ring
    have hγ0 : 0 ≤ ∫ x in (0:ℝ)..1, γ x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    have he : 0 ≤ e := by positivity
    have h2 : ((mid N).card:ℝ) * (8*n*N*m/ε * ((m+1)*e)) ≤ 8*(N:ℝ)^2*m*(m+1)/ε *
        (A * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2) * (d/W) + 1/n)) := by
      have h3 : ((mid N).card:ℝ) ≤ N := by exact_mod_cast mid_card N
      calc _ ≤ (N:ℝ) * (8*n*N*m/ε * ((m+1)*e)) := by gcongr
        _ = _ := by simp only [e]; field_simp
    gcongr
  · have hall : ∀ᵐ X ∂iidLaw (densLaw φ) n, ∀ J ∈ mid N, ∀ i ∈ Finset.range (m+1),
        ∀ s, 0 ≤ s → s ≤ node N m J i → node N m J i - s ≤ d/W →
          massErr φ X s (node N m J i) ^ 2 ≤ V (node N m J i) X :=
      (Finset.eventually_all _).mpr fun J hJ => (Finset.eventually_all _).mpr fun i hi =>
        hV _ (hz J hJ i hi)
    filter_upwards [hH, couple_ae hΦ hall] with X hX hXV S ρ hρ
    obtain ⟨h1, C, hC, hl⟩ := mid_chain (f := f) hW hρ hN4 hm hdm' X
    refine ⟨h1, C, hC, hX _ ?_⟩
    filter_upwards [hXV, hcopy] with v hv hcv
    rw [le_div_iff₀ (by positivity)]
    calc lossOf f X C * (W*n) = W * (n * lossOf f X C) := by ring
      _ = ∑ J ∈ mid N, opt (moveCost φ (Φ (X, v)) (unitDown ρ o W) N m J) m := by
        rw [hl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun J hJ => mid_cost (hcv X) hρ hd hd8 hN hm hdm' hJ
      _ ≤ _ := Finset.sum_le_sum fun J hJ => by
        have hρ' := unitDown_mem hW hρ hd hd8
        refine move_block hD _ hρ' hN hm hd0 hε hε1 hdm (mem_mid.mp hJ).1 fun i hi => ?_
        have hi' := Finset.mem_range_succ_iff.mpr hi
        obtain ⟨-, h2, h3, h4⟩ := hρ' _ (hz J hJ i hi')
        exact hv J hJ i hi' _ h2 h3 h4

end OracleCount.LineRisk
