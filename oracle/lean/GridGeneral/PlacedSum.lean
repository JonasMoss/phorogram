module

public import GridGeneral.PlacedBlock
public import GridGeneral.PlacedConst

/-! # The sum over the blocks of a mesh

`MeshSeq`: a sequence of meshes with G n ~ λ n^(1/3) cells, no cell longer than C n^(-1/3), and
cells of width (δ(x) + o(1)) n^(-1/3) near almost every x, where 1/δ has integral λ.
`MeshSeq.sum_tendsto`: the scaled sum of the mean optima of the blocks of m cells converges. Some
blocks may be left out if almost every x is in a used block for large n. One bin per block gives a
dominating function whose integrals converge, so Pratt's lemma applies. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g δ : ℝ → ℝ} {n m N : ℕ} {x C l : ℝ} {q F : ℕ → ℝ} {T : Finset ℕ}

/-! ### Step functions -/

/-- Value F J on the block [q J, q (J+1)) for J in T, and zero elsewhere. -/
def blockFn (q : ℕ → ℝ) (T : Finset ℕ) (F : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ J ∈ T, (Ico (q J) (q (J+1))).indicator (fun _ => F J) x

theorem blockFn_measurable (q : ℕ → ℝ) (T : Finset ℕ) (F : ℕ → ℝ) : Measurable (blockFn q T F) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

instance unitVol_finite : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

theorem blockFn_integrable (q : ℕ → ℝ) (T : Finset ℕ) (F : ℕ → ℝ) :
    Integrable (blockFn q T F) unitVol :=
  integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ico

theorem unitVol_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitVol.real (Ico a b) = b - a := by
  rw [unitVol, ← restrict_Ico_eq_restrict_Ioc, measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.2 (Ico_subset_Ico ha hb), Real.volume_real_Ico_of_le hab]

theorem blockFn_integral (h : ∀ J ∈ T, 0 ≤ q J ∧ q J ≤ q (J+1) ∧ q (J+1) ≤ 1) :
    ∫ x, blockFn q T F x ∂unitVol = ∑ J ∈ T, (q (J+1) - q J) * F J := by
  unfold blockFn
  rw [integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨h1, h2, h3⟩ := h J hJ
  rw [integral_indicator_const _ measurableSet_Ico, unitVol_Ico h1 h2 h3, smul_eq_mul]

theorem blockFn_eq (hq : ∀ i j, i ≤ j → j ≤ N → q i ≤ q j) (hT : T ⊆ Finset.range N) {J : ℕ}
    (hJ : J ∈ T) (hx : x ∈ Ico (q J) (q (J+1))) : blockFn q T F x = F J := by
  rw [blockFn, Finset.sum_eq_single J, indicator_of_mem hx]
  · intro I hI hne
    refine indicator_of_notMem (fun h => ?_) _
    have hI' := Finset.mem_range.1 (hT hI)
    have hJ' := Finset.mem_range.1 (hT hJ)
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact absurd (h.2.trans_le (hq (I+1) J h1 hJ'.le)) (not_lt.2 hx.1)
    · exact absurd (hx.2.trans_le (hq (J+1) I h1 hI'.le)) (not_lt.2 h.1)
  · exact fun h => absurd hJ h

theorem blockFn_nonneg (h : ∀ J ∈ T, 0 ≤ F J) (x : ℝ) : 0 ≤ blockFn q T F x :=
  Finset.sum_nonneg fun J hJ => indicator_nonneg (fun _ _ => h J hJ) x

theorem blockFn_mono {T' : Finset ℕ} {F' : ℕ → ℝ} (hT : T ⊆ T') (h : ∀ J ∈ T', F J ≤ F' J)
    (h0 : ∀ J ∈ T', 0 ≤ F' J) (x : ℝ) : blockFn q T F x ≤ blockFn q T' F' x :=
  (Finset.sum_le_sum fun J hJ => indicator_le_indicator (f := fun _ => F J)
    (g := fun _ => F' J) (h J (hT hJ))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hT fun J hJ _ =>
      indicator_nonneg (fun _ _ => h0 J hJ) x)

/-- Pratt's lemma for conditions that hold for large n. -/
theorem pratt_eventually {φ H : ℕ → ℝ → ℝ} {φ' H' : ℝ → ℝ} (hH' : Integrable H' unitVol)
    (h : ∀ᶠ n in atTop, AEStronglyMeasurable (φ n) unitVol ∧ Integrable (H n) unitVol ∧
      ∀ x, 0 ≤ φ n x ∧ φ n x ≤ H n x)
    (hl : ∀ᵐ x ∂unitVol, Tendsto (fun n => φ n x) atTop (𝓝 (φ' x)))
    (hl' : ∀ᵐ x ∂unitVol, Tendsto (fun n => H n x) atTop (𝓝 (H' x)))
    (hI : Tendsto (fun n => ∫ x, H n x ∂unitVol) atTop (𝓝 (∫ x, H' x ∂unitVol))) :
    Tendsto (fun n => ∫ x, φ n x ∂unitVol) atTop (𝓝 (∫ x, φ' x ∂unitVol)) := by
  obtain ⟨M, hM⟩ := h.exists_forall_of_atTop
  have hM' (n : ℕ) := hM (n + M) (by omega)
  have hs := tendsto_add_atTop_nat M
  exact (tendsto_add_atTop_iff_nat M).1 (pratt (fun n => (hM' n).1) (fun n => (hM' n).2.1) hH'
    (fun n => ae_of_all _ fun x => ((hM' n).2.2 x).1) (fun n => ae_of_all _ fun x =>
      ((hM' n).2.2 x).2) (hl.mono fun x hx => hx.comp hs) (hl'.mono fun x hx => hx.comp hs)
    (hI.comp hs))

/-! ### Sequences of meshes -/

/-- The blocks k n of m cells contain x, and their cells have width about δ n^(-1/3). -/
structure NearCells (P : ℕ → ℕ → ℝ) (G : ℕ → ℕ) (x δ : ℝ) (m : ℕ) (k : ℕ → ℕ) : Prop where
  mem : ∀ᶠ n in atTop, k n < G n / m ∧ x ∈ Ico (P n (k n * m)) (P n ((k n + 1) * m))
  win : NearWin x δ m fun n => shiftMesh (P n) (k n * m)

/-- Meshes with about l n^(1/3) cells and local cell width δ(x) n^(-1/3). -/
structure MeshSeq (P : ℕ → ℕ → ℝ) (G : ℕ → ℕ) (δ : ℝ → ℝ) (C l : ℝ) : Prop where
  fn : MeshFn δ C
  total : ∫ x, 1 / δ x ∂unitVol = l
  mesh : ∀ᶠ n in atTop, Mesh (P n) (G n)
  count : Tendsto (fun n => (G n:ℝ) / cb n) atTop (𝓝 l)
  gap : ∀ᶠ n in atTop, ∀ i < G n, cb n * (P n (i+1) - P n i) ≤ C
  cells : ∀ m, 0 < m → ∀ᵐ x ∂unitVol, ∃ k, NearCells P G x (δ x) m k

variable {P : ℕ → ℕ → ℝ} {G : ℕ → ℕ}

/-- The width of k cells. -/
theorem gap_sum {p : ℕ → ℝ} {K : ℕ} {c : ℝ} (h : ∀ i < K, c * (p (i+1) - p i) ≤ C) (i k : ℕ)
    (hk : i + k ≤ K) : c * (p (i+k) - p i) ≤ k * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := h (i+k) (by omega)
    push_cast
    rw [← add_assoc]; linarith

theorem block_le {J : ℕ} (hJ : J < N / m) : J * m + m ≤ N := by
  have := (Nat.mul_le_mul_right m hJ).trans (Nat.div_mul_le_self N m)
  rwa [Nat.succ_mul] at this

/-- Mean optimum of the block J. -/
def blockV (f : ℝ → ℝ) (p : ℕ → ℝ) (m n J : ℕ) : ℝ :=
  ∫ X, opt (meshCost f X (shiftMesh p (J*m))) m ∂iidLaw (densLaw f) n

/-- Bound for the scaled mean optimum of the block J per unit length. -/
def blockH (g : ℝ → ℝ) (p : ℕ → ℝ) (C : ℝ) (m n J : ℕ) : ℝ :=
  (m*C)^2 * ((∫ x in p (J*m)..p ((J+1)*m), g x ^ 2) / (p ((J+1)*m) - p (J*m))) +
    supBd g / (cb n * (p ((J+1)*m) - p (J*m)))

theorem blockV_le (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) {p : ℕ → ℝ} {K : ℕ} (h : Mesh p K)
    (hg : ∀ i < K, cb n * (p (i+1) - p i) ≤ C) {J : ℕ} (hJ : J < K / m) :
    blockV f p m n J / (cb n * (p ((J+1)*m) - p (J*m))) ≤ blockH g p C m n J := by
  have hc := cb_pos hn
  have h1 := block_le hJ
  have h2 := meshOpt_mean_le hD hn (h.win h1)
  have e : (J+1)*m = J*m + m := Nat.succ_mul J m
  have h3 := gap_sum hg (J*m) m h1
  simp only [shiftMesh, add_zero] at h2
  rw [blockV, blockH, e]
  have hW : 0 < p (J*m+m) - p (J*m) := sub_pos.2 (h.lt _ _ (by omega) h1)
  have hI : 0 ≤ ∫ x in p (J*m)..p (J*m+m), g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (sub_pos.1 hW).le fun _ => sq_nonneg _
  set W := p (J*m+m) - p (J*m)
  set I := ∫ x in p (J*m)..p (J*m+m), g x ^ 2
  refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
  rw [add_div]
  refine add_le_add ?_ le_rfl
  have e2 : (n:ℝ) * W^2 * I / (cb n * W) = (cb n * W)^2 * (I / W) := by
    rw [← cb_cube n]; field_simp
  rw [e2]
  have : 0 ≤ cb n * W := by positivity
  gcongr

section seq
variable (h : MeshSeq P G δ C l) (hm : 0 < m)
include h

theorem MeshSeq.blocks_count (hm : 0 < m) :
    Tendsto (fun n => ((G n / m : ℕ):ℝ) / cb n) atTop (𝓝 (l / m)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := h.count.div_const (m:ℝ)
  have h2 := h1.sub (cb_atTop.const_div_atTop 1)
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_ <;>
    filter_upwards [cb_eventually] with n hc
  · rw [div_right_comm, ← sub_div]
    gcongr
    have := Nat.lt_div_mul_add hm (a := G n)
    have h3 : (G n:ℝ) < ((G n/m:ℕ):ℝ) * m + m := by exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ hm']; linarith
  · rw [div_right_comm]
    gcongr
    exact Nat.cast_div_le

/-- The complete blocks fill [0,1], up to a rest of order n^(-1/3). -/
theorem MeshSeq.rest (hm : 0 < m) : ∀ᶠ n in atTop, 0 ≤ 1 - P n (G n / m * m) ∧
    cb n * (1 - P n (G n / m * m)) ≤ m * C := by
  filter_upwards [h.mesh, h.gap, cb_eventually] with n h1 h2 hc
  have h3 := Nat.div_mul_le_self (G n) m
  have h4 := gap_sum h2 (G n / m * m) (G n - G n / m * m) (by omega)
  rw [Nat.add_sub_cancel' h3, h1.last] at h4
  refine ⟨sub_nonneg.2 (h1.win_all.mem h3).2, h4.trans ?_⟩
  have h5 : G n - G n / m * m ≤ m := by have := Nat.lt_div_mul_add hm (a := G n); omega
  have hC : 0 ≤ C := le_trans (mul_nonneg hc.le (sub_nonneg.2
    (h1.lt 0 1 one_pos h1.pos).le)) (h2 0 h1.pos)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hC

theorem MeshSeq.fill (hm : 0 < m) :
    Tendsto (fun n => P n (G n / m * m)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => 1 - P n (G n / m * m)) atTop (𝓝 0) := by
    refine squeeze_zero' ((h.rest hm).mono fun _ h => h.1) ?_ (cb_atTop.const_div_atTop (m*C))
    filter_upwards [h.rest hm, cb_eventually] with n h1 hc
    rw [le_div_iff₀' hc]; exact h1.2
  simpa using h1.const_sub 1

theorem MeshSeq.mono_blocks (m : ℕ) : ∀ᶠ n in atTop, ∀ i j, i ≤ j → j ≤ G n / m →
    P n (i*m) ≤ P n (j*m) := h.mesh.mono fun _ h1 _ _ hij hj =>
  h1.win_all.le (Nat.mul_le_mul_right m hij)
    ((Nat.mul_le_mul_right m hj).trans (Nat.div_mul_le_self _ _))

theorem MeshSeq.blockH_integral (hD : Dens f g) (hm : 0 < m) :
    Tendsto (fun n => ∫ x, blockFn (fun J => P n (J*m)) (Finset.range (G n / m))
      (blockH g (P n) C m n) x ∂unitVol) atTop
      (𝓝 (∫ x, ((m*C)^2 * g x ^ 2 + supBd g * (1 / (m * δ x))) ∂unitVol)) := by
  have c1 : Continuous fun y => ∫ x in (0:ℝ)..y, g x ^ 2 :=
    intervalIntegral.continuous_primitive (fun a b => hD.sq a b) 0
  have hlim := (((c1.tendsto 1).comp (h.fill hm)).const_mul ((m*C)^2)).add
    ((h.blocks_count hm).const_mul (supBd g))
  have e : ∫ x, ((m*C)^2 * g x ^ 2 + supBd g * (1 / (m * δ x))) ∂unitVol =
      (m*C)^2 * (∫ x in (0:ℝ)..1, g x ^ 2) + supBd g * (l / m) := by
    have e1 (x : ℝ) : 1 / (m * δ x) = 1 / δ x / m := by rw [div_div, mul_comm]
    simp only [e1]
    rw [integral_add ((dens_sq_int hD).const_mul _) ((h.fn.inv.div_const _).const_mul _),
      integral_const_mul, integral_const_mul, integral_div, h.total,
      intervalIntegral.integral_of_le zero_le_one, unitVol]
  rw [e]
  refine hlim.congr' ?_
  filter_upwards [h.mesh, h.mono_blocks m, cb_eventually] with n h1 h2 hc
  have hin (J : ℕ) (hJ : J ∈ Finset.range (G n / m)) := Finset.mem_range.1 hJ
  have hlt (J : ℕ) (hJ : J ∈ Finset.range (G n / m)) : P n (J*m) < P n ((J+1)*m) :=
    h1.lt _ _ (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; exact block_le (hin J hJ))
  rw [blockFn_integral fun J hJ => ⟨(h1.win_all.mem (by
      have := block_le (hin J hJ); omega)).1, (hlt J hJ).le, (h1.win_all.mem (by
      rw [Nat.succ_mul]; exact block_le (hin J hJ))).2⟩]
  have e2 : ∀ J ∈ Finset.range (G n / m), (P n ((J+1)*m) - P n (J*m)) * blockH g (P n) C m n J =
      (m*C)^2 * (∫ x in P n (J*m)..P n ((J+1)*m), g x ^ 2) + supBd g / cb n := fun J hJ => by
    have := sub_pos.2 (hlt J hJ)
    rw [blockH]; field_simp
  have e3 := intervalIntegral.sum_integral_adjacent_intervals (n := G n / m) (μ := volume)
    (a := fun J : ℕ => P n (J*m)) (f := fun x => g x ^ 2) fun J _ => hD.sq _ _
  rw [zero_mul, h1.first] at e3
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, e3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  simp only [Function.comp]
  ring

/-- **The scaled sum over the blocks.** -/
theorem MeshSeq.sum_tendsto (hD : Dens f g) (hm : 0 < m) {T : ℕ → Finset ℕ}
    (hT : ∀ n, T n ⊆ Finset.range (G n / m))
    (hTx : ∀ x d k, 0 < d → NearCells P G x d m k → ∀ᶠ n in atTop, k n ∈ T n) :
    Tendsto (fun n => (∑ J ∈ T n, blockV f (P n) m n J) / cb n) atTop
      (𝓝 (∫ x, modelRisk |g x| (f x) (δ x) m / (m * δ x) ∂unitVol)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let q (n J : ℕ) : ℝ := P n (J*m)
  let F (n J : ℕ) : ℝ := blockV f (P n) m n J / (cb n * (q n (J+1) - q n J))
  have hlt : ∀ᶠ n in atTop, ∀ J ∈ Finset.range (G n / m), q n J < q n (J+1) := by
    filter_upwards [h.mesh] with n h1 J hJ
    exact h1.lt _ _ (by rw [Nat.succ_mul]; omega)
      (by rw [Nat.succ_mul]; exact block_le (Finset.mem_range.1 hJ))
  have hF0 : ∀ᶠ n in atTop, ∀ J ∈ Finset.range (G n / m), 0 ≤ F n J := by
    filter_upwards [h.mesh, hlt] with n h1 h2 J hJ
    exact div_nonneg (integral_nonneg fun X => meshOpt_nonneg f X
      (h1.win (block_le (Finset.mem_range.1 hJ)))) (mul_nonneg (cb_nonneg n)
        (sub_pos.2 (h2 J hJ)).le)
  have hx1 : ∀ᵐ x ∂unitVol, (0 < δ x ∧ δ x ≤ C) ∧ (x ∈ Ico (0:ℝ) 1 ∧ HasDerivAt f (g x) x ∧
      HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u ^ 2) (g x ^ 2) x) ∧
      ∃ k, NearCells P G x (δ x) m k := by
    filter_upwards [h.fn.bound, ae_hasDeriv hD, h.cells m hm] with x a b c using ⟨a, b, c⟩
  have hwidth {x d : ℝ} {k : ℕ → ℕ} (hk : NearCells P G x d m k) :
      Tendsto (fun n => cb n * (q n (k n + 1) - q n (k n))) atTop (𝓝 (m * d)) := by
    refine (hk.win.width m le_rfl).congr fun n => ?_
    simp only [q, shiftMesh, add_zero, Nat.succ_mul]
  have hmain := pratt_eventually (φ := fun n => blockFn (q n) (T n) (F n))
    (H := fun n => blockFn (q n) (Finset.range (G n / m)) (blockH g (P n) C m n))
    (φ' := fun x => modelRisk |g x| (f x) (δ x) m / (m * δ x))
    (H' := fun x => (m*C)^2 * g x ^ 2 + supBd g * (1 / (m * δ x)))
    (((dens_sq_int hD).const_mul _).add (by
      have := (h.fn.inv.div_const (m:ℝ)).const_mul (supBd g)
      refine this.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [div_div, mul_comm (m:ℝ)])) ?_ ?_ ?_ (h.blockH_integral hD hm)
  · refine hmain.congr' ?_
    filter_upwards [h.mesh, hlt, cb_eventually] with n h1 h2 hc
    rw [blockFn_integral fun J hJ => by
      have h3 := block_le (Finset.mem_range.1 (hT n hJ))
      exact ⟨(h1.win_all.mem (by omega)).1, (h2 J (hT n hJ)).le,
        (h1.win_all.mem (by rw [Nat.succ_mul]; exact h3)).2⟩, Finset.sum_div]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have := sub_pos.2 (h2 J (hT n hJ))
    simp only [F]
    field_simp
  · filter_upwards [h.mesh, h.gap, hF0, eventually_gt_atTop 0] with n h1 h2 h3 hn
    have h4 : ∀ J ∈ Finset.range (G n / m), F n J ≤ blockH g (P n) C m n J := fun J hJ =>
      blockV_le hD hn hm h1 h2 (Finset.mem_range.1 hJ)
    exact ⟨(blockFn_measurable _ _ _).aestronglyMeasurable, blockFn_integrable _ _ _, fun x =>
      ⟨blockFn_nonneg (fun J hJ => h3 J (hT n hJ)) x,
        blockFn_mono (hT n) h4 (fun J hJ => (h3 J hJ).trans (h4 J hJ)) x⟩⟩
  · filter_upwards [hx1] with x hx
    obtain ⟨⟨hd, -⟩, ⟨-, hd1, -⟩, k, hk⟩ := hx
    refine ((hk.win.risk hD hm hd hd1).div (hwidth hk) (by positivity)).congr' ?_
    filter_upwards [hk.mem, h.mono_blocks m, hTx x _ k hd hk] with n h1 h2 h3
    exact Eq.trans rfl (blockFn_eq (F := F n) h2 (hT n) h3 h1.2).symm
  · filter_upwards [hx1] with x hx
    obtain ⟨⟨hd, -⟩, ⟨-, -, hd2⟩, k, hk⟩ := hx
    have hw := hwidth hk
    have hw0 : Tendsto (fun n => q n (k n + 1) - q n (k n)) atTop (𝓝 0) := by
      have := hw.mul (cb_atTop.const_div_atTop 1)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [cb_eventually] with n hc
      field_simp
    have hmem : ∀ᶠ n in atTop, q n (k n) ≤ x ∧ x < q n (k n + 1) := hk.mem.mono fun n h => h.2
    have hl : Tendsto (fun n => q n (k n)) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hw0.const_sub x)
        tendsto_const_nhds (hmem.mono fun n h => ?_) (hmem.mono fun n h => h.1)
      linarith [h.2]
    have hr : Tendsto (fun n => q n (k n + 1)) atTop (𝓝 x) := by
      have := hl.add hw0
      rw [add_zero] at this
      exact this.congr fun n => by ring
    have h1 := straddle hd2 hmem hl hr
    refine ((h1.const_mul ((m*C)^2)).add ((hw.inv₀ (by positivity)).const_mul
      (supBd g))).congr' ?_ |>.trans (by rw [one_div])
    filter_upwards [hk.mem, h.mono_blocks m] with n h1 h2
    refine Eq.trans ?_ (blockFn_eq h2 subset_rfl (Finset.mem_range.2 h1.1) h1.2).symm
    rw [intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _), blockH,
      ← div_eq_mul_inv]

end seq
end OracleCount.GridGeneral
