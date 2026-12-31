import MenuOrder.Moments

/-! # The noise after the points next to a knot are drawn again

The blocks are the R cells to the left and to the right of the point k. Given the sample X, the new
noise on some cells of a block is a tame variable plus a small part of the old sum of the block
(`fresh_noise`). Here X is calm, and the density changes little on the blocks. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {a b c d k R m : ℕ} {A : ℝ}

/-- The left block of cells, as a set of numbers. -/
def lset (N k R : ℕ) : Set ℝ := Ico (gp N (k-R)) (gp N k)
def rset (N k R : ℕ) : Set ℝ := Ico (gp N k) (gp N (k+R))

theorem sets_disjoint (N k R : ℕ) : Disjoint (lset N k R) (rset N k R) :=
  disjoint_left.2 fun _ h h' => (h.2.trans_le h'.1).false

/-- The new sample. -/
def fresh (N k R : ℕ) (X : Fin n → ℝ) (Y : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  redraw (lset N k R) (rset N k R) X Y

/-- The law of the new points. -/
def freshLaw (f : ℝ → ℝ) (n N k R : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  newPi (densLaw f) (lset N k R) (rset N k R) n

def Inside (N k R : ℕ) (Y : Fin n → ℝ × ℝ) : Prop := ∀ i, Y i ∈ lset N k R ×ˢ rset N k R

/-- The density changes little on the cells near k, and is positive there. -/
def Steady (f : ℝ → ℝ) (n N L k : ℕ) : Prop :=
  ∀ l ∈ Finset.Icc (k-16^L) (min (k+16^L) N), ∀ l' ∈ Finset.Icc (k-16^L) (min (k+16^L) N),
    0 < lev f n N l ∧ lev f n N l ≤ 5/4 * lev f n N l'

/-- The mass of some cells of a block, against the mass of the block. -/
theorem share_le (hN : 0 < N) (hn : 0 < n) (h : ∀ l ∈ Finset.Ico c d, ∀ l' ∈ Finset.Ico c d,
      0 < lev f n N l ∧ lev f n N l ≤ 5/4 * lev f n N l')
    (hcd : c < d) (ha : c ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    0 < prim f (gp N d) - prim f (gp N c) ∧
    (prim f (gp N b) - prim f (gp N a)) * ((d:ℝ) - c) ≤
      5/4 * ((b:ℝ) - a) * (prim f (gp N d) - prim f (gp N c)) := by
  have hν := nu_pos hn hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hx : 0 < nu n N * N := by positivity
  have e {i j : ℕ} (hij : i ≤ j) : nu n N * N * (prim f (gp N j) - prim f (gp N i)) =
      ∑ l ∈ Finset.Ico i j, lev f n N l := by
    rw [Finset.sum_Ico_eq_sub _ hij]
    change _ = psum _ j - psum _ i
    rw [psum_lev, psum_lev]; ring
  constructor
  · refine pos_of_mul_pos_right (a := nu n N * N) ?_ hx.le
    rw [e hcd.le]
    exact Finset.sum_pos (fun l hl => (h l hl l hl).1) (Finset.nonempty_Ico.2 hcd)
  · refine le_of_mul_le_mul_left ?_ hx
    have h1 : ∀ l ∈ Finset.Ico a b, lev f n N l * ((d:ℝ) - c) ≤
        5/4 * ∑ l' ∈ Finset.Ico c d, lev f n N l' := fun l hl => by
      rw [Finset.mul_sum, ← Nat.cast_sub hcd.le, ← Nat.card_Ico, mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun l' hl' =>
        (h l (Finset.Ico_subset_Ico ha hb hl) l' hl').2
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.sum_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab,
      ← e hab, ← e hcd.le] at h2
    linarith

/-- The deviation splits into new noise and a share of the old deviation. -/
theorem dev_split {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (hn : 0 < n) {l r u v : ℝ} (X : Fin n → ℝ) {E : Set Θ}
    (hθ : ρ.real E * (prim f v - prim f u) = prim f r - prim f l) :
    ∃ I : Finset (Fin n), (I.card : ℝ) = n * (prim f v - prim f u) + dev f X u v ∧
      ∀ (Z : Fin n → ℝ) (Y : Fin n → Θ), (∀ i, (Ico l r).indicator (fun _ => (1:ℝ)) (Z i) =
        if X i ∈ Ico u v then E.indicator (fun _ => (1:ℝ)) (Y i) else 0) →
      dev f Z l r = ∑ i ∈ I, (E.indicator (fun _ => (1:ℝ)) (Y i) - ρ.real E) +
        ρ.real E * dev f X u v := by
  classical
  have hI : ((Finset.univ.filter fun i => X i ∈ Ico u v).card : ℝ) =
      n * (prim f v - prim f u) + dev f X u v := by
    rw [dev_eq hn, Finset.sum_sub_distrib]
    simp [indicator, Finset.sum_boole]; ring
  refine ⟨Finset.univ.filter fun i => X i ∈ Ico u v, hI, fun Z Y hY => ?_⟩
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => X i ∈ Ico u v),
      (E.indicator (fun _ => (1:ℝ)) (Y i) - ρ.real E) =
      ∑ i ∈ Finset.univ.filter (fun i => X i ∈ Ico u v), E.indicator (fun _ => (1:ℝ)) (Y i) -
        (n * (prim f v - prim f u) + dev f X u v) * ρ.real E := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hI]
  rw [e1, dev_eq hn Z, Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hY i,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hθ, Finset.card_univ, Fintype.card_fin]
  ring

/-- Hypotheses on the window. -/
structure Window (f f' : ℝ → ℝ) (σ : ℝ) (n N k R : ℕ) : Prop where
  dens : Dens f f'
  cells : 0 < N
  many : (N:ℝ) ≤ wid σ * n
  pos : 1 ≤ R
  left : R ≤ k
  right : k + R ≤ N
  reg : ∀ l ∈ Finset.Ico (k-R) (k+R), ∀ l' ∈ Finset.Ico (k-R) (k+R),
    0 < lev f n N l ∧ lev f n N l ≤ 5/4 * lev f n N l'

variable (w : Window f f' σ n N k R)
include w

theorem Window.n_pos : 0 < n := pos_of_wid w.cells w.many

theorem Window.lmass : 0 < (densLaw f).real (lset N k R) := by
  have := w.pos; have := w.left; have := w.right
  rw [lset, densLaw_Ico w.dens (gp_nonneg _ _) (gp_mono N (Nat.sub_le k R))
    ((gp_le_one w.cells).2 (by omega))]
  exact (share_le w.cells w.n_pos (c := k-R) (d := k) (a := k) (b := k) (fun l hl l' hl' => w.reg l
    (Finset.Ico_subset_Ico le_rfl (by omega) hl) l' (Finset.Ico_subset_Ico le_rfl (by omega) hl'))
    (by omega) (by omega) le_rfl le_rfl).1

theorem Window.rmass : 0 < (densLaw f).real (rset N k R) := by
  have := w.pos; have := w.left; have := w.right
  rw [rset, densLaw_Ico w.dens (gp_nonneg _ _) (gp_mono N (Nat.le_add_right k R))
    ((gp_le_one w.cells).2 (by omega))]
  exact (share_le w.cells w.n_pos (c := k) (d := k+R) (a := k) (b := k) (fun l hl l' hl' => w.reg l
    (Finset.Ico_subset_Ico (by omega) le_rfl hl) l' (Finset.Ico_subset_Ico (by omega) le_rfl hl'))
    (by omega) (by omega) le_rfl (by omega)).1

theorem Window.lne : densLaw f (lset N k R) ≠ 0 := fun h => by
  have := w.lmass; rw [measureReal_def, h] at this; simp at this

theorem Window.rne : densLaw f (rset N k R) ≠ 0 := fun h => by
  have := w.rmass; rw [measureReal_def, h] at this; simp at this

theorem Window.new_prob : IsProbabilityMeasure (newLaw (densLaw f) (lset N k R) (rset N k R)) := by
  have := w.dens.prob
  have := cond_isProbabilityMeasure w.lne
  have := cond_isProbabilityMeasure w.rne
  unfold newLaw; infer_instance

theorem Window.fresh_prob : IsProbabilityMeasure (freshLaw f n N k R) := by
  have := w.new_prob
  unfold freshLaw newPi; infer_instance

/-- **New noise on some cells of one block.** -/
theorem fresh_dev (hcd : (c = k-R ∧ k = d) ∨ (k = c ∧ d = k+R)) (ha : c ≤ a) (hab : a ≤ b)
    (hb : b ≤ d) (X : Fin n → ℝ) : ∃ (S : (Fin n → ℝ × ℝ) → ℝ) (θ v : ℝ),
      Tame (freshLaw f n N k R) S v ∧ 0 ≤ v ∧ 0 ≤ θ ∧ θ * R ≤ 5/4 * ((b:ℝ) - a) ∧
      v ≤ n * (prim f (gp N b) - prim f (gp N a)) + θ * |dev f X (gp N c) (gp N d)| ∧
      ∀ Y, Inside N k R Y → dev f (fresh N k R X Y) (gp N a) (gp N b) =
        S Y + θ * dev f X (gp N c) (gp N d) := by
  have hprob := w.new_prob
  have h0 := w.pos; have h1 := w.left; have h2 := w.right
  have hD := w.dens
  have hN := w.cells
  have hlt : c < d := by omega
  have hdN : d ≤ N := by omega
  have hR : (d:ℝ) - c = R := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.cast_sub h1]; ring
    · push_cast; ring
  obtain ⟨hp, hs⟩ := share_le (f := f) hN w.n_pos (c := c) (d := d) (a := a) (b := b)
    (fun l hl l' hl' => w.reg l (Finset.Ico_subset_Ico (by omega) (by omega) hl) l'
      (Finset.Ico_subset_Ico (by omega) (by omega) hl')) hlt ha hab hb
  rw [hR] at hs
  set P := prim f (gp N d) - prim f (gp N c) with hP
  set J : Set ℝ := Ico (gp N a) (gp N b) with hJ
  have hJs : J ⊆ Ico (gp N c) (gp N d) := Ico_subset_Ico (gp_mono N ha) (gp_mono N hb)
  have hJm : (densLaw f).real J = prim f (gp N b) - prim f (gp N a) :=
    densLaw_Ico hD (gp_nonneg _ _) (gp_mono N hab) ((gp_le_one hN).2 (by omega))
  -- the event for one new point
  obtain ⟨E, hE, hEm, hZ⟩ : ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      (newLaw (densLaw f) (lset N k R) (rset N k R)).real E * P =
        prim f (gp N b) - prim f (gp N a) ∧
      ∀ Y : Fin n → ℝ × ℝ, Inside N k R Y → ∀ i,
        J.indicator (fun _ => (1:ℝ)) (fresh N k R X Y i) =
          if X i ∈ Ico (gp N c) (gp N d) then E.indicator (fun _ => (1:ℝ)) (Y i) else 0 := by
    have hprob := hD.prob
    have q1 := cond_isProbabilityMeasure w.lne
    have q2 := cond_isProbabilityMeasure w.rne
    have hdis := sets_disjoint N k R
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨J ×ˢ univ, measurableSet_Ico.prod MeasurableSet.univ, ?_, fun Y hY i => ?_⟩
      · rw [newLaw, measureReal_prod_prod, probReal_univ, mul_one, lset,
          measureReal_def, cond_apply measurableSet_Ico, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inter_eq_self_of_subset_right hJs, hJm,
          densLaw_Ico hD (gp_nonneg _ _) (gp_mono N (Nat.sub_le k R)) ((gp_le_one hN).2 hdN), ← hP]
        field_simp
      · have hy := hY i
        unfold fresh redraw renew
        by_cases hx : X i ∈ lset N k R
        · rw [ite_eq_left hx, ite_eq_left (show X i ∈ Ico _ _ from hx)]
          by_cases hj : (Y i).1 ∈ J
          · rw [indicator_of_mem hj, indicator_of_mem (show Y i ∈ J ×ˢ univ from ⟨hj, mem_univ _⟩)]
          · rw [indicator_of_notMem hj, indicator_of_notMem (show Y i ∉ J ×ˢ univ from fun h => hj h.1)]
        · rw [ite_eq_right hx, ite_eq_right (show ¬ X i ∈ Ico _ _ from hx)]
          refine indicator_of_notMem (fun hj => ?_) _
          split_ifs at hj with h
          · exact disjoint_left.1 hdis (hJs hj) hy.2
          · exact hx (hJs hj)
    · refine ⟨univ ×ˢ J, MeasurableSet.univ.prod measurableSet_Ico, ?_, fun Y hY i => ?_⟩
      · rw [newLaw, measureReal_prod_prod, probReal_univ, one_mul, rset,
          measureReal_def, cond_apply measurableSet_Ico, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inter_eq_self_of_subset_right hJs, hJm,
          densLaw_Ico hD (gp_nonneg _ _) (gp_mono N (Nat.le_add_right k R))
            ((gp_le_one hN).2 hdN), ← hP]
        field_simp
      · have hy := hY i
        unfold fresh redraw renew
        by_cases hx : X i ∈ rset N k R
        · have hx' : X i ∉ lset N k R := fun h => disjoint_left.1 hdis h hx
          rw [ite_eq_right hx', ite_eq_left hx, ite_eq_left (show X i ∈ Ico _ _ from hx)]
          by_cases hj : (Y i).2 ∈ J
          · rw [indicator_of_mem hj, indicator_of_mem (show Y i ∈ univ ×ˢ J from ⟨mem_univ _, hj⟩)]
          · rw [indicator_of_notMem hj, indicator_of_notMem (show Y i ∉ univ ×ˢ J from fun h => hj h.2)]
        · rw [ite_eq_right hx, ite_eq_right (show ¬ X i ∈ Ico _ _ from hx)]
          refine indicator_of_notMem (fun hj => ?_) _
          split_ifs at hj with h
          · exact disjoint_left.1 hdis hy.1 (hJs hj)
          · exact hx (hJs hj)
  set θ := (newLaw (densLaw f) (lset N k R) (rset N k R)).real E with hθ
  have hθ0 : 0 ≤ θ := measureReal_nonneg
  obtain ⟨I, hI, hdev⟩ := dev_split (newLaw (densLaw f) (lset N k R) (rset N k R)) w.n_pos X hEm
  refine ⟨_, θ, I.card * θ, count_tame _ I hE, by positivity, hθ0, ?_, ?_, fun Y hY => ?_⟩
  · refine le_of_mul_le_mul_right ?_ hp
    calc θ * R * P = (θ * P) * R := by ring
      _ ≤ _ := by rw [hEm]; exact hs
  · rw [hI, add_mul, ← hEm]
    have := mul_le_mul_of_nonneg_left (le_abs_self (dev f X (gp N c) (gp N d))) hθ0
    linarith
  · exact hdev _ Y (hZ Y hY)

end OracleCount.MenuOrder
