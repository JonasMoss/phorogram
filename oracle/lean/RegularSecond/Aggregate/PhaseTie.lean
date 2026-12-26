module

public import RegularSecond.Aggregate.PhaseUnion
public import RegularSecond.LineGap.Main

/-! # Separation of the two best integer count and phase pairs -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineGap Anchored

variable {f f' : ℝ → ℝ}

theorem phase_separated {m k : ℕ} {p q : Fin 8} (hm : 0 < m) (hne : (m,p) ≠ (k,q)) :
    1 / 8 ≤ gridDist (1 / m, edge m p) (1 / k, edge k q) := by
  by_cases hmk : m = k
  · subst k
    have hpq : p ≠ q := fun h => hne (by rw [h])
    refine le_trans ?_ (le_max_right _ _)
    have e (p : Fin 8) : edge m p / (1 / m) = p.val / (8 : ℝ) := by
      unfold edge
      field_simp
    simp only [e]
    generalize round (_ : ℝ) = z
    have h : (p.val : ℤ) - q.val - 8 * z ≠ 0 := by omega
    have hh : (1:ℝ) ≤ |(p.val : ℝ) - q.val - 8 * z| := by exact_mod_cast Int.one_le_abs h
    rw [show (p.val : ℝ) - q.val - 8 * z = (p.val / 8 - q.val / 8 - z) * 8 by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at hh
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).2 hh
  · refine le_trans ?_ (le_max_left _ _)
    simp only [one_div_one_div]
    have : (1:ℝ) ≤ |(m:ℝ) - k| := by
      have h1 : (1:ℤ) ≤ |(m:ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hmk))
      exact_mod_cast h1
    linarith

private theorem eight_fits {G : ℝ × ℝ} (hG : G ∈ eightGrids) :
    OracleCount.RegularSecond.Fits univ G.1 G.2 := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hG
  exact ⟨phase_subset (fun m => edge m p) hp, .inl rfl⟩

private theorem eight_nat {m : ℕ} (hm : 0 < m) : ((1 / (m:ℝ), 0) : ℝ × ℝ) ∈ eightGrids := by
  simpa [edge] using eight_covers m hm 0

theorem gap_eight (hf : LineH1 univ f f') :
    ∃ T : ℝ, 0 < T ∧ ∀ η ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ∃ m k : ℕ, ∃ p q : Fin 8, 0 < m ∧ 0 < k ∧ (m,p) ≠ (k,q) ∧
        loss f (1 / m) (edge m p) X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n ∧
        loss f (1 / k) (edge k q) X ≤ bestLoss eightGrids f X + η * LineGap.gapScale f' n}
        ≤ ENNReal.ofReal (T * η) := by
  have hc : eightGrids.Countable := by
    refine countable_iUnion fun p => ?_
    refine (countable_range fun m : ℕ => ((1 / (m:ℝ), edge m p) : ℝ × ℝ)).mono ?_
    rintro _ ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  obtain ⟨C,hC⟩ := gap_line_of domain hf eight_fits eight_nat hc subset_rfl fun n =>
    .of_forall fun X G hG δ hδ => ⟨G,hG,by linarith,by simpa [dist2, nd] using hδ.le⟩
  refine ⟨8 * |C| + 1, by positivity, fun η hη => ?_⟩
  filter_upwards [hC η hη (1 / 8) ⟨by norm_num, by norm_num⟩] with n h
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro X ⟨m,k,p,q,hm,hk,hne,h1,h2⟩
    exact ⟨_, eight_covers m hm p, _, eight_covers k hk q, phase_separated hm hne, h1,h2⟩
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hη.1.le, hη.1]

private theorem finite_low {ι : Type} (F : Finset ι) (L : ι → ℝ) (b r : ℝ) (hr : 0 < r)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ r → ∃ z ∈ F, L z < b + δ) :
    ∃ z ∈ F, L z ≤ b := by
  obtain ⟨z,hz,_⟩ := h _ hr le_rfl
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image F L ⟨z,hz⟩
  refine ⟨y,hy,?_⟩
  by_contra! hlt
  obtain ⟨w,hw,hl⟩ := h _ (lt_min (sub_pos.mpr hlt) hr) (min_le_right _ _)
  linarith [hmin w hw, min_le_left (L y - b) r]

theorem bestLoss_eight_le {n m : ℕ} (X : Fin n → ℝ) (hm : 0 < m) (p : Fin 8) :
    bestLoss eightGrids f X ≤ loss f (1 / m) (edge m p) X := by
  have h := bestLoss_le f X (eight_covers m hm p)
  dsimp only at h
  exact h

private theorem attain_near {n : ℕ} (X : Fin n → ℝ) {r : ℝ} (hpos : 0 < r)
    (hmem : ∀ m : ℕ, 0 < m → ∀ p : Fin 8,
      loss f (1 / m) (edge m p) X ≤ bestLoss eightGrids f X + r →
      (m,p) ∈ (Noise.menuF n) ×ˢ (Finset.univ : Finset (Fin 8))) :
    ∃ m ∈ menu n, ∃ p : Fin 8, loss f (1 / m) (edge m p) X = bestLoss eightGrids f X := by
  classical
  let L (z : ℕ × Fin 8) := loss f (1 / z.1) (edge z.1 z.2) X
  let F := (Noise.menuF n) ×ˢ (Finset.univ : Finset (Fin 8))
  have : Nonempty eightGrids := ⟨⟨_,eight_nat one_pos⟩⟩
  obtain ⟨⟨m,p⟩,hmp,hmin⟩ := finite_low F L (bestLoss eightGrids f X) r hpos (by
    intro δ hd hle
    obtain ⟨⟨G,hG⟩,hl⟩ := exists_lt_of_ciInf_lt
      (f := fun G : eightGrids => loss f G.val.1 G.val.2 X)
      (show bestLoss eightGrids f X < bestLoss eightGrids f X + δ from lt_add_of_pos_right _ hd)
    obtain ⟨p,hp⟩ := mem_iUnion.mp hG
    obtain ⟨m,hm,rfl⟩ := hp
    dsimp only at hl
    exact ⟨(m,p),hmem m hm p (hl.le.trans (add_le_add le_rfl hle)),hl⟩)
  dsimp only [L] at hmin
  have hj : m ∈ Noise.menuF n := (Finset.mem_product.mp hmp).1
  obtain ⟨hm,hmenu⟩ := Noise.mem_menuF.mp hj
  exact ⟨m,hmenu,p,le_antisymm hmin (bestLoss_eight_le X hm.1 p)⟩

/-- With high probability the global eight-phase infimum is attained on the menu. -/
theorem near_eight (hf : LineH1 univ f f') :
    Likely f fun n X => ∃ m ∈ menu n, ∃ p : Fin 8,
      loss f (1 / m) (edge m p) X = bestLoss eightGrids f X := by
  classical
  obtain ⟨c,hc,hfar⟩ := far_grids_of domain hf eight_fits eight_nat
    (by norm_num : (0:ℝ) < 1 / 2)
  have ha : 0 < slopeEnergy (LineSpline.pr f') := by
    rw [LineSpline.pr_energy]
    exact hf.slope_pos domain
  unfold Likely
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  obtain ⟨t,ht,htτ⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ τ := by
    rcases eq_or_ne τ ∞ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨τ.toReal, ENNReal.toReal_pos hτ.ne' h, ENNReal.ofReal_toReal_le⟩
  filter_upwards [hfar t ht, near_menu ha, Noise.menu_facts,
    (LineH1.count_tendsto domain hf).eventually_gt_atTop 0, eventually_gt_atTop 0]
    with n h1 h2 h3 h4 hn
  refine (measure_mono ?_).trans (h1.trans htτ)
  intro X hX
  by_contra hno
  let L (z : ℕ × Fin 8) := loss f (1 / z.1) (edge z.1 z.2) X
  let F := (Noise.menuF n) ×ˢ (Finset.univ : Finset (Fin 8))
  have hmem (m : ℕ) (hm : 0 < m) (p : Fin 8)
      (hl : L (m,p) ≤ bestLoss eightGrids f X + c * (lineCount f' n / n)) : (m,p) ∈ F := by
    have hnear : |(m:ℝ) - lineCount f' n| ≤ 1 / 2 * lineCount f' n := by
      by_contra! h
      exact hno ⟨_,eight_covers m hm p,by simpa only [one_div_one_div] using h,hl⟩
    have hmenu := h2 m (by
      unfold CloseTo
      rw [LineSpline.pr_count]
      linarith only [hnear])
    exact Finset.mem_product.mpr ⟨Noise.mem_menuF.mpr ⟨h3.2 m hmenu,hmenu⟩,Finset.mem_univ _⟩
  have hpos : 0 < c * (lineCount f' n / n) := by positivity
  exact hX (attain_near X hpos hmem)

end OracleCount.RegularSecond.Aggregate.Phases
