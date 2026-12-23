module

public import GridH1.Energy
public import GridH1.LevelBound
public import GridCounts.CellMax

/-! # The empirical process inside a grid cell

One integrable bound per grid cell for the fluctuation of the counts minus n F inside the cell. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lam hi : ℝ} {n G : ℕ}

/-- No observation is a grid point. -/
theorem off_grid (h : PosDens f g lam) (n G : ℕ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ e : ℕ, ∀ i, X i ≠ (e:ℝ)/G := by
  have := h.prob
  refine ae_all_iff.mpr fun e => ?_
  have h1 : ∀ᵐ t ∂(densLaw f).map (prim f), t ≠ prim f ((e:ℝ)/G) := by
    rw [h.map]
    apply ae_restrict_of_ae
    simp [ae_iff]
  have h2 := ae_of_ae_map (prim_cont h.cont).measurable.aemeasurable h1
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => densLaw f)
    i).quasiMeasurePreserving.ae h2] with X hX he
  exact hX (congrArg (prim f) he)

/-- The mass of a grid cell. -/
theorem cell_mass (h : PosDens f g lam) (s : Spot f lam hi 0 1) {e : ℕ} (he : e < G) :
    lam/G ≤ gridTime f G (e+1) - gridTime f G e ∧
      gridTime f G (e+1) - gridTime f G e ≤ hi/G := by
  have hG : (0:ℝ) < G := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have h1 := s.time (T := 1) h.cont zero_le_one (x := (e:ℝ)/G) (y := ((e+1:ℕ):ℝ)/G) (by positivity)
    (grid_le G (Nat.le_succ e)) ((div_le_one hG).mpr (by exact_mod_cast he))
  have e1 : ((e+1:ℕ):ℝ)/G - (e:ℝ)/G = 1/G := by push_cast; field_simp; ring
  rw [e1] at h1
  simp only [one_mul, mul_one_div] at h1
  exact h1

/-- The fluctuation inside one cell. -/
def CellSup (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (hi : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ e < G, ∀ x ∈ Ioc ((e:ℝ)/G) (((e+1:ℕ):ℝ)/G),
    ((n:ℝ)*leftCDF X x - n*prim f x - (gridCum X G e - n*gridTime f G e))^2 ≤ K e*(hi*((n:ℝ)/G))

theorem cell_sup : ∃ M : ℝ, 0 ≤ M ∧ ∀ {f g : ℝ → ℝ} {lam hi : ℝ}, PosDens f g lam →
    Spot f lam hi 0 1 → ∀ n G : ℕ, 0 < n → 0 < G → 2*hi ≤ G → (G:ℝ) ≤ lam*n →
    ∃ K : ℕ → (Fin n → ℝ) → ℝ, (∀ e, Integrable (K e) (iidLaw (densLaw f) n)) ∧
      (∀ e X, 0 ≤ K e X) ∧ (∀ e, ∫ X, K e X ∂iidLaw (densLaw f) n ≤ M) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, CellSup f X G hi (K · X) := by
  obtain ⟨M, hM, hmax⟩ := fixed_sample_max
  refine ⟨M, hM, ?_⟩
  intro f g lam hi h s n G hn0 hG0 hG hn
  have := h.prob
  have hG' : (0:ℝ) < G := by exact_mod_cast hG0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hlam := h.pos
  let b (e : ℕ) := gridTime f G (e+1) - gridTime f G e
  have hb (e) (he : e < G) : 0 < b e ∧ 1 ≤ (n:ℝ)*b e := by
    have h1 := (cell_mass h s he).1
    refine ⟨lt_of_lt_of_le (by positivity) h1, ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hn'.le)
    rw [← mul_div_assoc, le_div_iff₀ hG']; linarith
  have hp := toLin_preserving h.toDens n
  have key (e : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, Integrable K (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ K X) ∧
      ∫ X, K X ∂iidLaw (densLaw f) n ≤ M ∧ ∀ᵐ X ∂iidLaw (densLaw f) n, e < G →
        ∀ t ∈ Icc (0:ℝ) 1, (preState (1/√((n:ℝ)*b e))
          (windowJumps (gridTime f G e) (b e) (times f X)) t)^2 ≤ K X := by
    by_cases he : e < G
    · obtain ⟨hb0, hnb⟩ := hb e he
      have hhalf : b e ≤ 1/2 := (cell_mass h s he).2.trans (by
        rw [div_le_div_iff₀ hG' (by norm_num)]; linarith)
      obtain ⟨K, _, h2, h3, h4, h5⟩ := hmax n hn0 _ (b e) (1/√((n:ℝ)*b e))
        (gridTime_mem h.toDens hG0 he.le).1 hb0
        (by unfold b; rw [add_sub_cancel]; exact (gridTime_mem h.toDens hG0 he).2) hhalf
        (by positivity) ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb))
        (by rw [div_pow, sq_sqrt (by positivity)]; field_simp)
      refine ⟨K ∘ toLin f, hp.integrable_comp_of_integrable h3, fun X => h2 _, ?_, ?_⟩
      · refine le_of_eq_of_le ?_ h4
        conv_rhs => rw [← hp.map_eq]
        rw [integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ h3.aestronglyMeasurable)]
        rfl
      · filter_upwards [hp.quasiMeasurePreserving.ae h5, h.reg n] with X hX hR _
        rwa [toLin_times hR] at hX
    · exact ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, by simpa using hM,
        ae_of_all _ fun _ h => absurd h he⟩
  choose K h1 h2 h3 h4 using key
  refine ⟨K, h1, h2, h3, ?_⟩
  filter_upwards [ae_all_iff.mpr h4, off_grid h n G, h.reg n] with X hX hav hR e he x hxe
  obtain ⟨hb0, hnb⟩ := hb e he
  have hw : prim f x ∈ Ioc (gridTime f G e) (gridTime f G e+b e) := by
    refine ⟨h.strict hxe.1, ?_⟩
    unfold b
    rw [add_sub_cancel]
    exact h.mono hxe.2
  have hpre := window_preState (w := times f X) hR.inj hb0 hnb hw
  have hbase : (∑ i, if prim f (X i) ≤ gridTime f G e then (1:ℝ) else 0) = gridCum X G e := by
    unfold gridCum
    rw [Finset.sum_boole]
    congr 2
    refine Finset.filter_congr fun i _ => ?_
    unfold gridTime
    rw [h.strict.le_iff_le]
    exact ⟨fun h => h.lt_of_ne (hav e i), fun h => h.le⟩
  change preState (1/√((n:ℝ)*b e)) (windowJumps (gridTime f G e) (b e) (times f X))
      ((prim f x-gridTime f G e)/b e) =
    (before (times f X) (prim f x) - (n:ℝ)*prim f x -
      ((∑ i, if prim f (X i) ≤ gridTime f G e then (1:ℝ) else 0) -
        (n:ℝ)*gridTime f G e))/√((n:ℝ)*b e) at hpre
  rw [hbase, before_times h X hn0] at hpre
  have h5 := hX e he ((prim f x-gridTime f G e)/b e)
    ⟨div_nonneg (by linarith [hw.1]) hb0.le, (div_le_one hb0).mpr (by linarith [hw.2])⟩
  rw [hpre, div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at h5
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (h2 e X))
  calc (n:ℝ)*b e ≤ n*(hi/G) := mul_le_mul_of_nonneg_left (cell_mass h s he).2 hn'.le
    _ = _ := by ring

end OracleCount.GridH1
