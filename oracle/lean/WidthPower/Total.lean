module
public import WidthPower.LowZone
public import Penalised.EdgeLimit
import Mathlib.Tactic

/-! The limit of the whole loss in probability, for all near-maximisers at once. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε η : ℝ} {z : ℕ → ℝ} {k : ℕ}

theorem mesh_disjoint (h : Mesh z k) : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint
    fun i => Ico (z i) (z (i+1)) := by
  have key (i j : ℕ) (hj : j < k) (hij : i < j) :
      Disjoint (Ico (z i) (z (i+1))) (Ico (z j) (z (j+1))) :=
    Set.disjoint_left.mpr fun x hx hy =>
      ((hx.2.trans_le (h.mono (by omega : i+1 ≤ j) hj.le)).trans_le hy.1).false
  intro i hi j hj hne
  have hi := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact key i j hj h'
  · exact (key j i hi h').symm

/-- Some cells of a mesh inside a set. -/
theorem cells_le (h : Mesh z k) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hi : IntegrableOn φ (Ico 0 1))
    (I : Finset ℕ) (hI : I ⊆ Finset.range k) {S : Set ℝ} (hS : S ⊆ Ico 0 1)
    (hsub : ∀ i ∈ I, Ico (z i) (z (i+1)) ⊆ S) :
    ∑ i ∈ I, (∫ x in Ico (z i) (z (i+1)), φ x) ≤ ∫ x in S, φ x := by
  rw [← integral_biUnion_finset I (fun _ _ => measurableSet_Ico)
    ((mesh_disjoint h).subset (by exact_mod_cast hI))
    fun i hiI => hi.mono_set ((hsub i hiI).trans hS)]
  exact setIntegral_mono_set (hi.mono_set hS) (ae_of_all _ hφ)
    (Eventually.of_forall (iUnion₂_subset hsub))

theorem cells_eq (h : Mesh z k) (h0 : z 0 = 0) (h1 : z k = 1) {φ : ℝ → ℝ}
    (hi : IntegrableOn φ (Ico 0 1)) :
    ∑ i ∈ Finset.range k, (∫ x in Ico (z i) (z (i+1)), φ x) = ∫ x in Ico (0:ℝ) 1, φ x := by
  have hii (i : ℕ) (hik : i < k) : IntervalIntegrable φ volume (z i) (z (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (h.step i hik).le]
    refine hi.mono_set (Ico_subset_Ico ?_ ?_)
    · rw [← h0]; exact h.mono (Nat.zero_le _) hik.le
    · rw [← h1]; exact h.mono hik le_rfl
  have := intervalIntegral.sum_integral_adjacent_intervals hii
  rw [h0,h1,intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_of_le (h.step i (Finset.mem_range.mp hi)).le,
    integral_Ico_eq_integral_Ioc]

/-- The limit density of the loss, cut off outside the unit interval. -/
def target (f : ℝ → ℝ) (c p : ℝ) : ℝ → ℝ := (Ico (0:ℝ) 1).indicator fun x => |edgeTarget f c p x|

theorem target_facts (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p) :
    Integrable (target f c p) ∧ (∀ x, 0 ≤ target f c p x) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (∫ x in Ico s t, target f c p x) = Local.patchLoss f s t c p/c) ∧
    ∀ x ∈ Ico (0:ℝ) 1, ext f x = 0 → target f c p x = 0 := by
  have hti : IntegrableOn (edgeTarget f c p) (Ico 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((profileLoss_int hf c hp).div_const c))
  refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr hti.abs,
    fun x => indicator_nonneg (fun _ _ => abs_nonneg _) x,fun s t h0 hst h1 => ?_,fun x hx h => ?_⟩
  · rw [← edge_target_eq f c p hst,intervalIntegral.integral_of_le hst,← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    have hx1 := Ico_subset_Ico h0 h1 hx
    unfold target
    rw [indicator_of_mem hx1]
    exact abs_of_nonneg (div_nonneg (mul_nonneg (hf.nonneg x (Ico_subset_Icc_self hx1))
      (Local.lossConstant_bounds _ hp).1) hc.le)
  · rw [target,indicator_of_mem hx,edgeTarget]
    rw [ext_eq (Ico_subset_Icc_self hx)] at h
    simp [h]

theorem whp_total (hf : H1Density f) (h : Regime a p c w Δ) (hε : 0 < ε) :
    Whp f (fun n X => ∀ B, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
      |(n:ℝ)^(2/3:ℝ)*histLoss f X B - miseConstant f c p| ≤ ε) := by
  classical
  intro η hη
  have hη4 : 0 < η/4 := by positivity
  have he' : 0 < ε/8 := by positivity
  obtain ⟨hTi,hT0,hTe,hTz⟩ := target_facts hf h.c0 h.p0
  set T := target f c p
  obtain ⟨τ₀,hτ₀,hlow⟩ := ev_low hf h he' hη4
  obtain ⟨τ₁,hτ₁,hthin⟩ := thin_set hf hTi.integrableOn hT0 he'
  let τ := min τ₀ τ₁
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨θ,hθ,hedge⟩ := ev_edge hf h (by positivity : 0 < τ/2) he' hη4
  obtain ⟨δ,hδ,-,hu⟩ := ext_uniform hf (by positivity : 0 < τ/4)
  obtain ⟨θ',hθ',hshort⟩ := short_int (fun a b => hTi.intervalIntegrable) he'
  obtain ⟨k,z,hk,hm,hz0,hz1,hzs⟩ := exists_mesh le_rfl zero_lt_one le_rfl
    (by positivity : 0 < min θ (min δ θ'))
  let bad := fun i => ∃ x ∈ Icc (z i) (z (i+1)), ext f x < τ/2
  have hz (i) (hi : i < k) : 0 ≤ z i ∧ z i < z (i+1) ∧ z (i+1) ≤ 1 ∧ z (i+1)-z i ≤ θ ∧
      z (i+1)-z i ≤ δ ∧ z (i+1)-z i ≤ θ' := by
    have h1 := hzs i hi
    exact ⟨hz0.symm.trans_le (hm.mono (Nat.zero_le _) hi.le),hm.step i hi,
      (hm.mono hi le_rfl).trans_eq hz1,h1.trans (min_le_left _ _),
      h1.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h1.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hbad (i) (hi : i < k) (hb : bad i) : ∀ x ∈ Ico (z i) (z (i+1)), ext f x < τ := by
    obtain ⟨x₀,hx₀,h0⟩ := hb
    intro x hx
    have h1 := (abs_le.mp (hu x x₀ (abs_le.mpr ⟨by linarith [hx.1,hx₀.2,(hz i hi).2.2.2.2.1],
      by linarith [hx.2,hx₀.1,(hz i hi).2.2.2.2.1]⟩))).2
    linarith
  let P := fun (i : ℕ) (e : ℝ) (n : ℕ) (X : Fin n → ℝ) => ∀ B,
    NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
      (n:ℝ)^(2/3:ℝ)*(∫ x in Ico (z i) (z (i+1)), (ext f x-histogram X B x)^2) ≤ e
  have hE (i : ℕ) (hi : i < k) : Ev f (η/4) (fun n X => ¬bad i → P i (ε/8) n X) := by
    by_cases hb : bad i
    · refine Eventually.of_forall fun n => ?_
      simp [hb]; positivity
    · obtain ⟨g1,g2,g3,g4,-,-⟩ := hz i hi
      refine (hedge _ _ g1 g2 g3 g4 fun x hx => ?_).mono hf (Eventually.of_forall fun n X hX _ => hX)
      by_contra! h'; exact hb ⟨x,hx,h'⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hG : Whp f (fun n X => ∀ i ∈ Finset.range k, (¬bad i ∧ i ≠ 0 ∧ i+1 ≠ k) → ∀ B,
      NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
      |(n:ℝ)^(2/3:ℝ)*(∫ x in Ico (z i) (z (i+1)), (ext f x-histogram X B x)^2) -
        Local.patchLoss f (z i) (z (i+1)) c p/c| ≤ ε/(8*k)) := by
    refine whp_forall hf _ fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    by_cases hc : ¬bad i ∧ i ≠ 0 ∧ i+1 ≠ k
    · obtain ⟨g1,g2,g3,-⟩ := hz i hi
      have s0 : 0 < z i := hz0.symm.trans_lt ((hm.step 0 hk).trans_le
        (hm.mono (by have := hc.2.1; omega) hi.le))
      have s1 : z (i+1) < 1 := (hm.step (i+1) (by have := hc.2.2; omega)).trans_le
        ((hm.mono (by have := hc.2.2; omega) le_rfl).trans_eq hz1)
      refine (whp_good hf h s0 g2 s1 (fun x hx => ?_) (by positivity : 0 < ε/(8*k))).mono hf
        (Eventually.of_forall fun n X hX _ => hX)
      have he : ext f x = f x := ext_eq ⟨g1.trans hx.1,hx.2.trans g3⟩
      rw [← he]
      by_contra! h'; exact hc.1 ⟨x,hx,h'.trans_lt (by positivity)⟩
    · intro η' hη'
      refine Eventually.of_forall fun n => ?_
      simp only [hc,false_implies,not_true_eq_false]
      simp; exact hη'.le
  have hall := ((hlow.and hf (hE 0 hk)).and hf (hE (k-1) (by omega))).and hf (hG (η/4) hη4)
  rw [show η/4+η/4+η/4+η/4 = η by ring] at hall
  refine hall.mono hf (Eventually.of_forall fun n X hX B hB => ?_)
  obtain ⟨⟨⟨hXl,hX0⟩,hX1⟩,hXg⟩ := hX
  set r := (n:ℝ)^(2/3:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  let φ := fun x => (ext f x-histogram X B x)^2
  have hφ0 (x) : 0 ≤ φ x := sq_nonneg _
  have hφi : IntegrableOn φ (Ico 0 1) := (patch_ints (X := X) hf hB.valid.1 hB.valid.1 le_rfl).1
  let l := fun i => r*∫ x in Ico (z i) (z (i+1)), φ x
  let q := fun i => ∫ x in Ico (z i) (z (i+1)), T x
  have hl0 (i) : 0 ≤ l i := mul_nonneg hr (setIntegral_nonneg measurableSet_Ico fun x _ => hφ0 x)
  have hq0 (i) : 0 ≤ q i := setIntegral_nonneg measurableSet_Ico fun x _ => hT0 x
  have sl : ∑ i ∈ Finset.range k, l i = r*histLoss f X B := by
    rw [← Finset.mul_sum,cells_eq hm hz0 hz1 hφi,loss_Ico hf]
    congr 2; ext x; simp only [φ]; ring
  have sq : ∑ i ∈ Finset.range k, q i = miseConstant f c p := by
    rw [cells_eq hm hz0 hz1 hTi.integrableOn,hTe 0 1 le_rfl zero_le_one le_rfl]; rfl
  rw [← sl,← sq,← Finset.sum_sub_distrib]
  let Lo := (Finset.range k).filter bad
  have hLo : Lo ⊆ Finset.range k := Finset.filter_subset _ _
  have b1 : ∑ i ∈ Lo, l i ≤ ε/8 := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (cells_le hm hφ0 hφi Lo hLo
      (S := Ico 0 1 ∩ {x | ext f x < τ₀}) inter_subset_left fun i hi x hx => ?_) hr).trans (hXl B hB)
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨g1,-,g3,-⟩ := hz i (Finset.mem_range.mp h1)
    exact ⟨Ico_subset_Ico g1 g3 hx,(hbad i (Finset.mem_range.mp h1) h2 x hx).trans_le (min_le_left _ _)⟩
  have b2 : ∑ i ∈ Lo, q i ≤ ε/8 := by
    have hN : MeasurableSet {x | ext f x ≠ 0} :=
      (measurableSet_eq_fun hf.dens.cont.measurable measurable_const).compl
    have h1 := cells_le hm hT0 hTi.integrableOn Lo hLo
      (S := Ico 0 1 ∩ {x | ext f x ≤ τ₁}) inter_subset_left fun i hi x hx => by
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
        obtain ⟨g1,-,g3,-⟩ := hz i (Finset.mem_range.mp h1)
        exact ⟨Ico_subset_Ico g1 g3 hx,
          (hbad i (Finset.mem_range.mp h1) h2 x hx).le.trans (min_le_right _ _)⟩
    refine h1.trans (le_trans (le_of_eq ?_) hthin)
    have hS : MeasurableSet (Ico (0:ℝ) 1 ∩ {x | ext f x ≤ τ₁}) :=
      measurableSet_Ico.inter (measurableSet_le hf.dens.cont.measurable measurable_const)
    have h2 : Ico (0:ℝ) 1 ∩ {x | ext f x ≠ 0 ∧ ext f x ≤ τ₁} =
        (Ico (0:ℝ) 1 ∩ {x | ext f x ≤ τ₁}) ∩ {x | ext f x ≠ 0} := by
      ext x; simp only [mem_inter_iff,mem_ofPred_eq]; tauto
    rw [h2,← setIntegral_indicator hN]
    refine setIntegral_congr_fun hS fun x hx => ?_
    by_cases h0 : ext f x = 0
    · rw [indicator_of_notMem (s := {x | ext f x ≠ 0}) (fun h' => h' h0),hTz x hx.1 h0]
    · rw [indicator_of_mem (s := {x | ext f x ≠ 0}) h0]
  let Ed := ({0,k-1} : Finset ℕ).filter fun i => ¬bad i
  have hcell (i) (hi : i ∈ Finset.range k) : |l i-q i| ≤ (if i ∈ Lo then l i+q i else 0) +
      (if i ∈ Ed then ε/4 else 0) + ε/(8*k) := by
    have hik := Finset.mem_range.mp hi
    obtain ⟨g1,g2,g3,g4,g5,g6⟩ := hz i hik
    have g0 : 0 < ε/(8*k) := by positivity
    have hp1 : |l i-q i| ≤ l i+q i := abs_le.mpr ⟨by linarith [hl0 i],by linarith [hq0 i]⟩
    by_cases hb : bad i
    · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hi,hb⟩)]
      have : 0 ≤ (if i ∈ Ed then ε/4 else 0) := by split_ifs <;> positivity
      linarith
    rw [ite_eq_right (fun h => hb (Finset.mem_filter.mp h).2)]
    by_cases he : i = 0 ∨ i+1 = k
    · have hiE : i ∈ Ed := Finset.mem_filter.mpr ⟨by
        rcases he with h|h
        · simp [h]
        · simp [← h],hb⟩
      rw [ite_eq_left hiE]
      have h1 : l i ≤ ε/8 := by
        rcases he with h|h
        · subst h; exact hX0 hb B hB
        · have : k-1 = i := by omega
          rw [this] at hX1; exact hX1 hb B hB
      have h2 : q i ≤ ε/8 := hshort _ _ g1 g2.le g3 g6
      linarith
    · push Not at he
      have h1 := hXg i hi ⟨hb,he.1,he.2⟩ B hB
      rw [← hTe _ _ g1 g2.le g3] at h1
      have : 0 ≤ (if i ∈ Ed then ε/4 else 0) := by split_ifs <;> positivity
      change |l i-q i| ≤ _ at h1
      linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
  have e1 : (Finset.range k).filter (· ∈ Lo) = Lo := by
    ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2,fun h => ⟨hLo h,h⟩⟩
  have e2 : (((Finset.range k).filter (· ∈ Ed)).card:ℝ) ≤ 2 := by
    have h1 : (Finset.range k).filter (· ∈ Ed) ⊆ {0,k-1} := fun i hi =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_le_two
  rw [e1,Finset.sum_add_distrib]
  have e3 : (k:ℝ)*(ε/(8*k)) = ε/8 := by field_simp
  have e4 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ ε/4)
  linarith

end OracleCount.WidthPower
