module

public import PhiFinite.ConstDensity
public import PhiFinite.TiesCost
import Mathlib.Tactic

/-! # The constant without a penalty

`kinkLim` is defined with a small penalty e on the chains. Here it is found from the plain problem,
the least cost on a fine mesh with no penalty. `plain_cells`: take any partition that is nearly
optimal in the mean, and the means of its slope over cells of a small length r. The variation of
these means is `kinkLim` per unit length, in the limit in the order length, mesh, r. This holds for
the plain optimal chain (`plainChain_near`). `plain_kinks_ge`: so its kinks have at least the
density `kinkLim`. An upper bound for them is not proved, since `short_kinks_rare` needs e > 0. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cst tot best stepOf cellSlope)

/-- π chooses a partition of the m cells of length δ from the path. Its mean cost, without any
penalty, is at most the least mean cost plus x per unit length. -/
structure PlainNear (δ x : ℝ) (m : ℕ) (π : (ℕ → ℝ) → Finset ℕ) : Prop where
  part : ∀ g, Part (π g) m
  meas : ∀ P, MeasurableSet {g | π g = P}
  int : Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw
  near : ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw ≤
    ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw + x * (δ*m)

/-- The optimal partition of the plain problem. -/
def plainChain (δ : ℝ) (m : ℕ) (g : ℕ → ℝ) : Finset ℕ := pts (stepOf (cst δ (path δ g))) m

theorem plainChain_part (δ : ℝ) (m : ℕ) (g : ℕ → ℝ) : Part (plainChain δ m g) m :=
  ⟨zero_mem_pts _ _, pts_self _ _, fun _ hk => pts_le hk⟩

/-- It has the least cost on every path. -/
theorem plainChain_cost (δ : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    tot (cst δ (path δ g)) (plainChain δ m g) 0 m = best (cst δ (path δ g)) 0 m := by
  obtain ⟨h1, h2, h3⟩ := plainChain_part δ m g
  rw [← nextSum_tot _ _ h1 m h2 h3, plainChain, nextSum_pts, SharpCount.Mesh.best_zero]

theorem plainChain_near {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (m : ℕ) :
    PlainNear δ x m (plainChain δ m) := by
  refine ⟨plainChain_part δ m, pts_measurable (fun i j => ?_) m, ?_, ?_⟩
  · unfold stepOf
    exact Finset.measurable_sum _ fun y _ =>
      ((SharpCount.Mesh.cst_continuous δ i j y).comp (SharpCount.Mesh.path_cont δ)).measurable
  · simp only [plainChain_cost]; exact best_integrable hδ m
  · simp only [plainChain_cost]
    have : 0 ≤ x * (δ*m) := by positivity
    linarith

/-- One path: the variation on cells of π and all kinks of π'. -/
theorem cells_near {d : ℝ} (hd : 0 < d) (g : ℕ → ℝ) {π π' : Finset ℕ} {m H : ℕ} {ρ : ℝ}
    (hH : 0 < H) (h' : Part π' m) (hρ : 3 * (H * d) ≤ ρ) :
    |cellVar d (path d g) π H (m/H) - kinkSum d g π' (fun _ _ _ => True)| ≤
      2 * cellDiff d (path d g) π π' H (m/H) + shortKink d ρ g π' := by
  have a := cells_le_kink hd g hH h' (Nat.div_mul_le_self m H)
  have b := kink_le_cells hd g hH h' (Nat.lt_div_mul_add hH)
  have s : shortKink d (3 * (H * d)) g π' ≤ shortKink d ρ g π' :=
    kinkSum_mono fun _ _ _ h => h.imp (fun h => h.trans_le hρ) fun h => h.trans_le hρ
  have n : 0 ≤ shortKink d ρ g π' := kinks_nonneg _ _ _ _
  have c := abs_le.1 (cellVar_near d hd (path d g) π π' H (m/H))
  rw [abs_le]
  constructor <;> linarith [c.1, c.2]

theorem cellVar_measurable {δ : ℝ} {π : (ℕ → ℝ) → Finset ℕ}
    (h : ∀ P, MeasurableSet {g | π g = P}) (H J : ℕ) :
    Measurable fun g => cellVar δ (path δ g) (π g) H J := by
  refine Finset.measurable_sum _ fun k _ => ?_
  have a (y : ℕ) := partition_measurable h (f := fun P g => cellSlope δ (path δ g) P y H)
    fun P => cellSlope_measurable δ P _ _
  exact ((a _).sub (a _)).norm.div_const _

/-- **β without a penalty.** On cells of a small length r₁ the mean slopes of every nearly optimal
partition vary by `kinkLim` per unit length. -/
theorem plain_cells : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r₀ →
    ∃ x δ₀ : ℝ, 0 < x ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ (m H : ℕ)
      (π : (ℕ → ℝ) → Finset ℕ), r₁/2 ≤ H*δ → H*δ ≤ r₁ → Even m → L ≤ δ*m → PlainNear δ x m π →
        Integrable (fun g => cellVar δ (path δ g) (π g) H (m/H)) gaussLaw ∧
        |(∫ g, cellVar δ (path δ g) (π g) H (m/H) ∂gaussLaw) / (δ*m) - kinkLim| ≤ ε := by
  intro ε hε
  obtain ⟨e, he, he1, B⟩ := kinkLim_near (ε/4) (by positivity)
  obtain ⟨δ₁, hδ₁, B⟩ := B e he le_rfl
  obtain ⟨ρ₀, δ₂, hρ₀, hδ₂, K⟩ := short_kinks_rare e (ε/4) he he1 (by positivity)
  refine ⟨min 1 (ρ₀/3), by positivity, fun r₁ hr hr' => ?_⟩
  have hr1 := hr'.trans (min_le_left _ _)
  have hr3 := hr'.trans (min_le_right _ _)
  have hC := sharpC_nonneg
  obtain ⟨x, δ₃, L₁, hx, hδ₃, A⟩ := slopes_agree (ε/8) r₁ (sharpC + 1) (by positivity) hr hr1
    (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = min x (1/2) := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ lt_min hx (by norm_num)
  have hyx : y ≤ x := hy ▸ min_le_left _ _
  have hy1 : y ≤ 1/2 := hy ▸ min_le_right _ _
  obtain ⟨δ₄, hδ₄, C⟩ := chain_mean e y he he1 hy0
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, δ₄] (by simp [hδ₁, hδ₂, hδ₃, hδ₄])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m1, m2, m3, m4⟩ := hδl
  refine ⟨y, δ₀, hy0, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨L₂, B⟩ := B δ hδ (hδ'.trans m1)
  obtain ⟨L₃, C⟩ := C δ hδ (hδ'.trans m4)
  refine ⟨max (max 1 L₁) (max L₂ L₃), fun m H π hH1 hH2 hm hL hπ => ?_⟩
  have l0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hl0 : 0 < δ*m := by linarith
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · norm_num at l0
    · exact h
  have hH0 : 0 < H := by
    rcases Nat.eq_zero_or_pos H with rfl | h
    · norm_num at hH1; linarith
    · exact h
  have hS : ∀ k ∈ (∅ : Set ℕ), Odd k := fun k hk => absurd hk (Set.notMem_empty k)
  -- the chain with penalty e, as a partition of the same mesh
  have hδe : ((1:ℕ):ℝ)*δ = δ := by rw [Nat.cast_one, one_mul]
  obtain ⟨i1, c1⟩ := fine_cost (S := ∅) hδ he one_pos hm0
  rw [hδe, one_mul] at c1
  rw [one_mul] at i1
  have part (g : ℕ → ℝ) : Part (fine δ e 1 ∅ m g) m := by
    have := spread_part one_pos (chain_part ((1:ℕ)*δ) e ∅ hm0 (groupSum 1 g))
    rwa [one_mul] at this
  have c2 := C m ∅ hm l3 hS
  have lo := best_mean_ge hδ m
  have hi : ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤
      ∫ g, tot (cst δ (path δ g)) (fine δ e 1 ∅ m g) 0 m ∂gaussLaw :=
    integral_mono (best_integrable hδ m) i1 fun g =>
      SharpCount.Mesh.best_le_tot (part g).1 (part g).2.1 (Nat.zero_le m)
  have n1 := hπ.near
  have y1 : y*(δ*m) ≤ 1/2*(δ*m) := mul_le_mul_of_nonneg_right hy1 hl0.le
  have y2 : y*(δ*m) ≤ x*(δ*m) := mul_le_mul_of_nonneg_right hyx hl0.le
  obtain ⟨i3, c3⟩ := A δ m H π (fine δ e 1 ∅ m) hδ (hδ'.trans m3) hH1 hH2 l1 hπ.part part hπ.meas
    (fine_eq_measurable δ e 1 ∅ m) hπ.int i1 (by linarith) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨i4, c4⟩ := fine_short hδ he he1 one_pos hS (x := ε/4 * (δ*m)) (by positivity)
    (by rw [hδe]; exact K δ m ∅ hδ (hδ'.trans m2) hm l0 hS)
  have i5 := fine_kink (M := m) hδ he he1 one_pos hS
  have b1 := B m ∅ hm l2 hS
  have b2 : beta δ e ∅ m =
      (∫ g, kinkSum δ g (fine δ e 1 ∅ m g) (fun _ _ _ => True) ∂gaussLaw) / (δ*m) := by
    have := beta_group hδ one_pos e ∅ m
    rw [hδe, one_mul] at this
    simp only [fine, hδe]
    exact this
  -- together
  have key (g : ℕ → ℝ) := cells_near hδ g (π := π g) hH0 (part g) (ρ := ρ₀) (by linarith)
  have hb := (i3.const_mul 2).add i4
  have i6 : Integrable (fun g => cellVar δ (path δ g) (π g) H (m/H) -
      kinkSum δ g (fine δ e 1 ∅ m g) (fun _ _ _ => True)) gaussLaw :=
    hb.mono' ((cellVar_measurable hπ.meas H (m/H)).aestronglyMeasurable.sub
      i5.aestronglyMeasurable) (ae_of_all _ key)
  have i7 : Integrable (fun g => cellVar δ (path δ g) (π g) H (m/H)) gaussLaw :=
    (i6.add i5).congr (ae_of_all _ fun g => sub_add_cancel _ _)
  refine ⟨i7, ?_⟩
  have f := (abs_integral_le_integral_abs.trans (integral_mono i6.abs hb key))
  have f1 := integral_add (i3.const_mul 2) i4
  rw [integral_const_mul] at f1
  simp only [Pi.add_apply] at f f1
  rw [f1, integral_sub i7 i5] at f
  have h1 : |(∫ g, cellVar δ (path δ g) (π g) H (m/H) ∂gaussLaw) / (δ*m) - beta δ e ∅ m| ≤
      ε/2 := by
    rw [b2, ← sub_div, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    linarith
  rw [abs_le] at h1 b1 ⊢
  constructor <;> linarith [h1.1, h1.2, b1.1, b1.2]

/-- **The kinks of the plain problem**, from below. For every nearly optimal partition, and so for
the plain optimal chain, the mean sum of the kinks is at least `kinkLim` per unit length, up to
ε. -/
theorem plain_kinks_ge : ∀ ε : ℝ, 0 < ε → ∃ x δ₀ : ℝ, 0 < x ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ L : ℝ, ∀ (m : ℕ) (π : (ℕ → ℝ) → Finset ℕ), Even m → L ≤ δ*m → PlainNear δ x m π →
      ENNReal.ofReal ((kinkLim - ε) * (δ*m)) ≤
        ∫⁻ g, ENNReal.ofReal (kinkSum δ g (π g) (fun _ _ _ => True)) ∂gaussLaw := by
  intro ε hε
  obtain ⟨r, hr, A⟩ := plain_cells ε hε
  obtain ⟨x, δ₀, hx, hδ₀, A⟩ := A r hr le_rfl
  refine ⟨x, min δ₀ (r/2), hx, by positivity, fun δ hδ hδ' => ?_⟩
  obtain ⟨L, A⟩ := A δ hδ (hδ'.trans (min_le_left _ _))
  refine ⟨max L 1, fun m π hm hL hπ => ?_⟩
  have hl0 : 0 < δ*m := by linarith [(le_max_right L 1).trans hL]
  obtain ⟨H, hH⟩ : ∃ H, H = ⌊r/δ⌋₊ := ⟨_, rfl⟩
  have k1 : (H:ℝ) ≤ r/δ := hH ▸ Nat.floor_le (by positivity)
  have k2 : r/δ < H + 1 := hH ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ hδ] at k1
  rw [div_lt_iff₀ hδ] at k2
  have k3 := hδ'.trans (min_le_right _ _)
  have hH0 : 0 < H := by
    by_contra h
    have : H = 0 := by omega
    rw [this] at k2; push_cast at k2; linarith
  obtain ⟨i, h⟩ := A m H π (by linarith) k1 hm ((le_max_left _ _).trans hL) hπ
  have h1 : (kinkLim - ε) * (δ*m) ≤ ∫ g, cellVar δ (path δ g) (π g) H (m/H) ∂gaussLaw := by
    rw [← le_div_iff₀ hl0]
    linarith [(abs_le.1 h).1]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun g =>
    Finset.sum_nonneg fun _ _ => by positivity)]
  exact lintegral_mono fun g => ENNReal.ofReal_le_ofReal
    (cells_le_kink hδ g hH0 (hπ.part g) (Nat.div_mul_le_self m H))

end OracleCount.PhiFinite
