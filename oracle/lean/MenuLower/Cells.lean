module

public import SharpRisk.LowerBound
public import GridGeneral.PlacedRisk
public import MenuLower.Compare

/-! # The allowed cells of a menu

A cell of a block is allowed if the menu M has a point in it. All blocks together have at most |M|
allowed cells. The block comparison is summed over the blocks, for every finite menu at once, with
errors that do not depend on the menu. The proofs of the last two theorems follow
SharpRisk/LowerParts and SharpRisk/LowerBound. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open GeneralPilot SharpRisk GridGeneral

/-- The base points of a block after its left end. -/
def baseCells (T k : ℕ) : Finset ℕ := {k, T*k-k, T*k}

/-- The cells of block J that contain a point of M, when [0,1] has N blocks of m cells. -/
def menuCells (M : Finset ℝ) (N m J : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => J*m+i ∈ M.image fun s => ⌊s*((N:ℝ)*m)⌋₊

variable {f g : ℝ → ℝ} {n N m J i : ℕ} {M : Finset ℝ} {A : Finset ℕ}

theorem mem_menuCells (hN : 0 < N) (hm : 0 < m) (hi : i < m) {x : ℝ} (hx : x ∈ M)
    (h : x ∈ Ico (node N m J i) (node N m J (i+1))) : i ∈ menuCells M N m J := by
  have hp : (0:ℝ) < (N:ℝ)*m := by exact_mod_cast Nat.mul_pos hN hm
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e (i : ℕ) : node N m J i = ((J*m+i:ℕ):ℝ)/((N:ℝ)*m) := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    unfold node; push_cast; field_simp
  rw [e, e, mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp] at h
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, Finset.mem_image.2 ⟨x, hx, ?_⟩⟩
  rw [Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)]
  exact ⟨h.1, h.2.trans_eq (by push_cast; ring)⟩

/-- All blocks together have at most |M| allowed cells. -/
theorem menuCells_card (M : Finset ℝ) (N m : ℕ) :
    ∑ J ∈ Finset.range N, (menuCells M N m J).card ≤ M.card := by
  rw [← Finset.card_sigma]
  refine le_trans ?_ (Finset.card_image_le (s := M) (f := fun s => ⌊s*((N:ℝ)*m)⌋₊))
  refine Finset.card_le_card_of_injOn (fun p => p.1*m+p.2) (fun p hp => ?_) fun p hp q hq h => ?_
  · exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
  · have h1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).1
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).1
    have hm : 0 < m := by omega
    dsimp only at h
    have e1 := congrArg (· / m) h
    have e2 := congrArg (· % m) h
    simp only [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, add_zero] at e1 e2
    exact Sigma.ext e1 (heq_of_eq e2)

/-! ### Partitions with knots in a menu -/

theorem unit_menu (M : Finset ℝ) : PartitionOn (· ∈ (M ∪ {0,1} : Set ℝ)) {((0:ℝ),(1:ℝ))} :=
  FineKnots.unit (d := 1) ⟨by simp, by simp, fun z h1 h2 => ⟨0, by simp, by linarith, by linarith⟩⟩

theorem menu_knot {B : Bins} (hB : PartitionOn (· ∈ (M ∪ {0,1} : Set ℝ)) B) {T k : ℕ} :
    ∀ J < N, ∀ x, SharpRisk.IsKnot B x → 0 < x → x < 1 → ∀ i < T*k,
      x ∈ Ico (node N (T*k) J i) (node N (T*k) J (i+1)) →
        i ∈ baseCells T k ∪ menuCells M N (T*k) J := by
  intro J hJ x hx h0 h1 i hi h
  have hm : x ∈ (M ∪ {0,1} : Set ℝ) := by
    obtain ⟨e, he, rfl | rfl⟩ := hx
    exacts [(hB.knots e he).1, (hB.knots e he).2]
  have hM : x ∈ M := by
    rcases hm with hm | hm | hm
    exacts [hm, absurd hm h0.ne', absurd hm h1.ne]
  exact Finset.mem_union_right _
    (mem_menuCells ((Nat.zero_le J).trans_lt hJ) (by omega) hi hM h)

/-- A finite menu is a mesh. -/
theorem menu_mesh (hM : (M : Set ℝ) ⊆ Icc 0 1) :
    ∃ p G, Mesh p G ∧ meshSet p G = (M ∪ {0,1} : Set ℝ) := by
  classical
  let S : Finset ℝ := M ∪ {0,1}
  have hS : ∀ x ∈ S, x ∈ Icc (0:ℝ) 1 := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | rfl | rfl
    · exact hM h
    · simp
    · simp
  have h0 : (0:ℝ) ∈ S := by simp [S]
  have h1 : (1:ℝ) ∈ S := by simp [S]
  have hc : 0 < S.card := Finset.card_pos.2 ⟨0, h0⟩
  let F := S.orderEmbOfFin rfl
  let p (i : ℕ) : ℝ := if h : i < S.card then F ⟨i, h⟩ else 1
  have hp (i : ℕ) (h : i < S.card) : p i = F ⟨i, h⟩ := by simp only [p, h, dite_true]
  have hr (x : ℝ) (hx : x ∈ S) : ∃ i, ∃ h : i < S.card, F ⟨i, h⟩ = x := by
    have : x ∈ range F := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, i.2, rfl⟩
  have hF (i) : F i ∈ S := Finset.orderEmbOfFin_mem S rfl i
  refine ⟨p, S.card - 1, ⟨fun i j hij hj => ?_, ?_, ?_⟩, ?_⟩
  · rw [hp i (by omega), hp j (by omega)]
    exact F.strictMono hij
  · obtain ⟨i, hi, h⟩ := hr 0 h0
    rw [hp 0 hc]
    refine le_antisymm ?_ (hS _ (hF _)).1
    rw [← h]; exact F.monotone (Nat.zero_le i)
  · obtain ⟨i, hi, h⟩ := hr 1 h1
    rw [hp _ (by omega)]
    refine le_antisymm (hS _ (hF _)).2 ?_
    rw [← h]; exact F.monotone (show i ≤ S.card - 1 by omega)
  · have e : (M ∪ {0,1} : Set ℝ) = (S : Set ℝ) := by simp [S]
    rw [e]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hp i (by omega)]; exact hF _
    · intro hx
      obtain ⟨i, hi, h⟩ := hr x hx
      exact ⟨i, by omega, by rw [hp i hi, h]⟩

/-- The least loss over a finite menu is integrable. -/
theorem knot_int (hD : Dens f g) (hn : 0 < n) (hM : (M : Set ℝ) ⊆ Icc 0 1) :
    Integrable (fun X => knotLoss f X (M ∪ {0,1})) (iidLaw (densLaw f) n) := by
  obtain ⟨p, G, h, e⟩ := menu_mesh hM
  rw [← e]; exact meshLoss_integrable hD hn h

/-! ### Block values -/

theorem barBlock_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (N J : ℕ) (hm : 0 < m) (A : Finset ℕ) :
    0 ≤ barBlock f X N m J A :=
  bar_nonneg hm (fun _ _ h => blockCost_nonneg f X N m J h.le) m

theorem barBlock_le (X : Fin n → ℝ) (N J : ℕ) (hm : 0 < m) (hA : m ∈ A) :
    barBlock f X N m J A ≤ n * binLossOf f X ((J:ℝ)/N) (((J:ℝ)+1)/N) := by
  have h := bar_le_one (c := blockCost f X N m J) hm hA
  rwa [blockCost, node_first, node_end _ _ hm] at h

theorem barBlock_int (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) (hA : m ∈ A) :
    Integrable (fun X => barBlock f X N m J A) (iidLaw (densLaw f) n) := by
  have hN := (Nat.zero_le J).trans_lt hJ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hc (i j : ℕ) (hij : i < j) : Measurable fun X : Fin n → ℝ => blockCost f X N m J i j := by
    simp only [blockCost, binLossOf_bias hD.cont _ (node_strict hN hm J hij)]
    exact ((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul _
  refine ((integrable_binLossOf hD hn (l := (J:ℝ)/N) (r := ((J:ℝ)+1)/N) (by positivity)
    (by gcongr; linarith) (block_end_le hJ)).const_mul (n:ℝ)).mono'
    (measurable_opt_of fun i j hij _ => ?_).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  · unfold barCost
    exact (hc i j hij).add (by split_ifs <;> [exact measurable_const; exact hc 0 m hm])
  · rw [Real.norm_of_nonneg (barBlock_nonneg f X N J hm A)]
    exact barBlock_le X N J hm hA

/-! ### The sum over the blocks -/

/-- The block comparison summed over all blocks. The partition is arbitrary. -/
theorem bar_compare_sum (hD : Dens f g) {ς δ : ℝ} (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {N T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) {B : Bins} (hB : FreePartition B)
    {A : ℕ → Finset ℕ} (hA : ∀ J, baseCells T k ⊆ A J)
    (hKA : ∀ J < N, ∀ x, SharpRisk.IsKnot B x → 0 < x → x < 1 → ∀ i < T*k,
      x ∈ Ico (node N (T*k) J i) (node N (T*k) J (i+1)) → i ∈ A J) :
    ∑ J ∈ Finset.range N, barBlock f X N (T*k) J (A J) ≤
      (1+3*ε) * (n * histLoss f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ Finset.range N) =>
    bar_block_compare hD hn hX hB hT hk (Finset.mem_range.mp hJ) (hb J (Finset.mem_range.mp hJ))
      (hA J (by simp [baseCells])) (hA J (by simp [baseCells])) (hA J (by simp [baseCells]))
      (hKA J (Finset.mem_range.mp hJ))
      hε hε1 hη hkη
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _
  linarith

/-- The comparison in expectation, with the error in terms of N, n and the parameters. -/
theorem bar_compare_mean : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Icc 0 1 →
      ∑ J ∈ Finset.range (blocks T n), ∫ X, barBlock f X (blocks T n) (T*k) J
          (baseCells T k ∪ menuCells S (blocks T n) (T*k) J) ∂iidLaw (densLaw f) n ≤
        (1+3*ε) * (n * ∫ X, knotLoss f X (S ∪ {0,1}) ∂iidLaw (densLaw f) n) +
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun f g hD ς hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T k ε η hT hTδ hk hε hε1 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  filter_upwards [he f g hD T k hT hk, eventually_gt_atTop 0] with n h1 hn S hS
  have hN := blocks_pos hT0 hn
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set P := iidLaw (densLaw f) n
  let A (J : ℕ) : Finset ℕ := baseCells T k ∪ menuCells S N (T*k) J
  have hV : ∀ J ∈ Finset.range N,
      Integrable (fun X => barBlock f X N (T*k) J (A J)) P := fun J hJ =>
    barBlock_int hD hn hm (Finset.mem_range.mp hJ) (by simp [A, baseCells])
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds f X N T k J (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς)
  have hpt : ∀ᵐ X ∂P, ∑ J ∈ Finset.range N, barBlock f X N (T*k) J (A J) ≤
      (1+3*ε) * (n * knotLoss f X (S ∪ {0,1})) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) +
        (∑ J ∈ Finset.range N, R J X) + c := by
    filter_upwards [hb', hD.reg n] with X hX hr
    have hne : Nonempty {C : Bins // PartitionOn (· ∈ (S ∪ {0,1} : Set ℝ)) C} :=
      ⟨⟨_, unit_menu S⟩⟩
    have hp : 0 < (1+3*ε) * (n:ℝ) := by positivity
    have h2 : (∑ J ∈ Finset.range N, barBlock f X N (T*k) J (A J) -
        (8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) + (∑ J ∈ Finset.range N, R J X) + c)) /
          ((1+3*ε) * n) ≤ knotLoss f X (S ∪ {0,1}) := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := bar_compare_sum hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ hk hX hε hε1 hη hkη
        B.property.free
        (fun J => Finset.subset_union_left) (menu_knot B.property)
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have hA := ((knot_int hD hn hS).const_mul (n:ℝ)).const_mul (1+3*ε)
  have hB := hωi'.const_mul (8*T/(ε*η^2))
  have h2 := integral_mono_ae (integrable_finsetSum _ hV)
    (((hA.add hB).add hRi').add (integrable_const c)) hpt
  rw [integral_finsetSum _ hV, integral_add' ((hA.add hB).add hRi') (integrable_const c),
    integral_add' (hA.add hB) hRi', integral_add' hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hω2
  simp only [c] at h2
  linarith

end OracleCount.MenuLower
