import MenuOrder.Many
import MenuOrder.Main

/-! # How much the regular grid loses

`grid_upper`: for a density in H¹[0,1], every sample size n and every G ≥ n^(1/3), the best histogram on
the grid with G cells loses at most C min((nG)^(-1/2), 1/G) more than the best histogram with free
knots, in mean. With `menu_excess` this is the exact order (`grid_order`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GridH1
open GeneralPilot (sampleLaw oracleLoss oracleLoss_ext)

variable {f f' : ℝ → ℝ} {n : ℕ}

theorem dens_upper (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n - ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
        C * min (1/√(n*G)) (1/G) := by
  obtain ⟨C₁, hC₁, hm⟩ := many_cells
  have ht := top_ge f'
  set K := 1218 * top f' with hK
  have hK1 : 1 ≤ K := by linarith
  set σ := √(2*K) with hσ
  have hw : 2*K ≤ wid σ := by
    unfold wid; rw [hσ, Real.sq_sqrt (by positivity)]; linarith
  set C₂ := 3 * cst f' σ + 1024 * top f' with hC₂
  have hC₂0 : 0 < C₂ := by
    have := wid_ge σ; have := cmo_pos f' σ 2; have := cmo_pos f' σ 3; have := cbd_pos f' σ
    have := clv_pos f' σ (show 0 ≤ 400 * (wid σ * top f') by positivity)
    rw [hC₂]; unfold cst; positivity
  set C₃ := C₁ * thk f'^2 with hC₃
  have hκ := thk_ge f'
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₂*K + C₃, by positivity, fun n hn G hG => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hT : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn' (by norm_num)
  have hT3 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hs : 0 < √((n:ℝ)*G) := Real.sqrt_pos.2 (by positivity)
  -- both terms of the minimum
  have small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/G) (h' : (n:ℝ) ≤ G ∨ x ≤ 1/n) : x ≤ min (1/√(n*G)) (1/G) := by
    refine le_min ?_ h
    rcases le_total (n:ℝ) G with h2 | h2
    · refine h.trans (one_div_le_one_div_of_le hs (Real.sqrt_le_iff.2 ⟨hG'.le, by nlinarith⟩))
    · have h3 : √((n:ℝ)*G) ≤ n := Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
      have h4 : (1:ℝ)/n ≤ 1/√(n*G) := one_div_le_one_div_of_le hs h3
      rcases h' with h' | h'
      · have : (n:ℝ) = G := le_antisymm h' h2
        rw [this] at h4 ⊢; exact h.trans h4
      · exact h'.trans h4
  rcases le_total (K*n) (G:ℝ) with hc | hc
  · have h2 := hm f f' n G hD h1 hn hc
    have h3 := small (x := 1/G) (by positivity) le_rfl (Or.inl (by nlinarith))
    have h4 := mul_le_mul_of_nonneg_left h3 hC₃0.le
    have h5 : 0 ≤ min (1/√((n:ℝ)*G)) (1/G) := by positivity
    have h6 : 0 ≤ C₂*K * min (1/√((n:ℝ)*G)) (1/G) := by positivity
    rw [mul_one_div] at h4
    linarith
  · -- up to a multiple of n first
    have hx : 1 ≤ K*n/G := by rw [le_div_iff₀ hG']; linarith
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hx (show (1:ℝ) < 2 by norm_num)
    rw [le_div_iff₀ hG'] at hj1
    rw [div_lt_iff₀ hG'] at hj2
    have hN1 : K*n ≤ ((2^(j+1)*G:ℕ):ℝ) := by push_cast; exact hj2.le
    have hN2 : ((2^(j+1)*G:ℕ):ℝ) ≤ wid σ * n := by
      have := mul_le_mul_of_nonneg_right hw hn0.le
      push_cast; rw [pow_succ]; linarith
    have h2 := few_cells hD h1 hT hT3 hG (j+1) hN2
    have h3 := hm f f' n (2^(j+1)*G) hD h1 hn hN1
    have e : nu n G = n * (1/√(n*G)) := by
      unfold nu
      rw [mul_one_div, eq_div_iff hs.ne', ← Real.sqrt_mul (by positivity)]
      rw [show (n:ℝ)/G*(n*G) = n^2 by field_simp, Real.sqrt_sq hn0.le]
    rw [e, ← mul_sub, mul_left_comm] at h2
    have h4 := le_of_mul_le_mul_left h2 hn0
    have h5 : 1/√((n:ℝ)*G) ≤ K * min (1/√(n*G)) (1/G) := by
      rw [mul_min_of_nonneg _ _ (by linarith)]
      refine le_min (le_mul_of_one_le_left (by positivity) hK1) ?_
      rw [mul_one_div, div_le_div_iff₀ hs hG', one_mul]
      have : (G:ℝ) = √(G*G) := (Real.sqrt_mul_self hG'.le).symm
      calc (G:ℝ) = √(G*G) := this
        _ ≤ √(K^2*(n*G)) := Real.sqrt_le_sqrt (by
            have h6 : K*n ≤ K^2*n := by nlinarith
            nlinarith)
        _ = K*√(n*G) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    have h6 : 1/((2^(j+1)*G:ℕ):ℝ) ≤ min (1/√(n*G)) (1/G) := by
      refine small (by positivity) ?_ (Or.inr ?_)
      · refine one_div_le_one_div_of_le hG' ?_
        exact_mod_cast Nat.le_mul_of_pos_left G (by positivity)
      · exact one_div_le_one_div_of_le hn0 (le_trans (by nlinarith) hN1)
    have h7 := mul_le_mul_of_nonneg_left h5 hC₂0.le
    have h8 := mul_le_mul_of_nonneg_left h6 hC₃0.le
    rw [mul_one_div] at h8
    linarith

/-- **The regular grid, for all n and all G ≥ n^(1/3).** `gridLoss f X G` is the least integrated squared
error of the histograms of X with knots in {0, 1/G, …, 1}, and `oracleLoss f X` that of all histograms. -/
theorem grid_upper (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∫ X, gridLoss f X G ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ≤
        C * min (1/√(n*G)) (1/G) := by
  have h1 := dens_upper h.dens fun x hx =>
    indicator_of_notMem (fun h2 : x ∈ Ioc (0:ℝ) 1 => not_lt.2 h2.2 hx) _
  simpa only [h.law_ext, gridLoss_ext, oracleLoss_ext] using h1

/-- The grid as a menu. -/
theorem gridLoss_eq_knot (f : ℝ → ℝ) (n : ℕ) {G : ℕ} (hG : 0 < G) :
    ∃ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 ∧ M.card ≤ G ∧
      ∀ X : Fin n → ℝ, gridLoss f X G = knotLoss f X (M ∪ {0,1}) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine ⟨(Finset.Ico 1 G).image fun j : ℕ => (j:ℝ)/G, ?_, ?_, fun X => ?_⟩
  · intro x hx
    simp only [Finset.coe_image, mem_image, Finset.coe_Ico, mem_Ico] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hG']; exact_mod_cast hj.2.le
  · refine Finset.card_image_le.trans ?_
    rw [Nat.card_Ico]; omega
  · have e : ∀ x : ℝ, OnGrid G x ↔
        x ∈ (((Finset.Ico 1 G).image fun j : ℕ => (j:ℝ)/G : Finset ℝ) : Set ℝ) ∪ {0,1} := by
      intro x
      simp only [Finset.coe_image, mem_union, mem_image, Finset.coe_Ico, mem_Ico, mem_insert_iff,
        mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact Or.inr (Or.inl (by simp))
        · rcases hj.eq_or_lt with rfl | h1
          · exact Or.inr (Or.inr (div_self hG'.ne'))
          · exact Or.inl ⟨j, ⟨h0, h1⟩, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
        · exact ⟨j, hj.2.le, rfl⟩
        · exact ⟨0, hG.le, by simp⟩
        · exact ⟨G, le_rfl, (div_self hG'.ne').symm⟩
    have key {p q : ℝ → Prop} (h : ∀ x, p x ↔ q x) {B : Bins} (hB : PartitionOn p B) : PartitionOn q B :=
      ⟨hB.proper, fun e he => ⟨(h _).1 (hB.knots e he).1, (h _).1 (hB.knots e he).2⟩, hB.sep, hB.covers⟩
    have n1 : Nonempty ↥(gridPartitions G) := ⟨⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩⟩
    have n2 : Nonempty {C : Bins // PartitionOn (· ∈
        (((Finset.Ico 1 G).image fun j : ℕ => (j:ℝ)/G : Finset ℝ) : Set ℝ) ∪ {0,1}) C} :=
      ⟨⟨_, key e (unit_partition hG)⟩⟩
    exact le_antisymm (le_ciInf fun C => gridLoss_le f X (key (fun x => (e x).symm) C.2))
      (le_ciInf fun C => knotLoss_le f X (key e (mem_gridPartitions.mp C.2)))

/-- **The exact order for the regular grid.** -/
theorem grid_order (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      c * min (1/√(n*G)) (1/G) ≤
        ∫ X, gridLoss f X G ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ∧
      ∫ X, gridLoss f X G ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ≤
        C * min (1/√(n*G)) (1/G) := by
  obtain ⟨c, hc, h1⟩ := menu_excess h hne
  obtain ⟨C, hC, h2⟩ := grid_upper h
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1 G hG
  refine ⟨?_, h2 n hn1 G hG⟩
  have hG0 : 0 < G := by
    have h3 : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    exact_mod_cast h3.trans_le hG
  obtain ⟨M, hM, hcard, he⟩ := gridLoss_eq_knot f n hG0
  simp only [he]
  exact hn G hG M hM hcard

/-- The hypotheses hold for the density 1/2 + x. -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      c * min (1/√(n*G)) (1/G) ≤
        ∫ X, gridLoss density X G ∂sampleLaw density n - ∫ X, oracleLoss density X ∂sampleLaw density n ∧
      ∫ X, gridLoss density X G ∂sampleLaw density n - ∫ X, oracleLoss density X ∂sampleLaw density n ≤
        C * min (1/√(n*G)) (1/G) :=
  grid_order density_h1 fun h => by
    have := h 0 (by norm_num)
    norm_num [density] at this

end OracleCount.MenuOrder
