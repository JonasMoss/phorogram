module

public import H1Counts.Compete
public import H1Counts.Blocks

/-! Crossings of the fitted curve in physical coordinates, avoiding an
exceptional set of times. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x T p d lo hi A B η β : ℝ} {P : Bins}
  {allowed : ℝ → Prop}

/-- The fitted curve on the central window, centred at the empirical process. -/
def midCurve (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (T A B p d : ℝ) : ℝ → ℝ :=
  fun s => (curve f X P T A B (p+d*s) - batchZ n T (times f X) p)/√d

private theorem jump (hX : Reg f X) (i : Fin n) : rightCDF X (X i) = leftCDF X (X i) + 1/n := by
  have heq (j : Fin n) : (if X j ≤ X i then (1:ℝ) else 0) =
      (if X j < X i then 1 else 0) + (if j = i then 1 else 0) := by
    rcases lt_trichotomy (X j) (X i) with h | h | h
    · have hj : j ≠ i := fun e => h.ne (congrArg X e)
      simp [h,h.le,hj]
    · have hj : j = i := hX.inj (show prim f (X j) = prim f (X i) by rw [h])
      simp [hj]
    · have hj : j ≠ i := fun e => h.ne (congrArg X e.symm)
      simp [h.not_ge,h.not_gt,hj]
  simp_rw [rightCDF,leftCDF,heq,Finset.sum_add_distrib]
  simp [add_div]

private theorem mid_preState (h : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hd : 0 < d) (hm : 1 ≤ (n:ℝ)*(d/T)) (hX : Reg f X)
    (hx : x ∈ Icc A B) (hw : prim f x ∈ Ioc (p/T) (p/T+d/T)) (P : Bins) :
    preState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (times f X))
        ((prim f x-p/T)/(d/T)) - midCurve f X P T A B p d ((prim f x-p/T)/(d/T)) =
      (n:ℝ)*(leftCDF X x - ∫ z in (0:ℝ)..x, histogram X P z) / √((n:ℝ)*(d/T)) := by
  have hleft : leftCDF X x = before (times f X) (prim f x) / n := by
    change leftCDF X x = (∑ i, if prim f (X i) < prim f x then (1:ℝ) else 0) / n
    simp_rw [fun i => h.lt_iff (y := X i) (s.fpos hx)]
    rfl
  have hpre := window_preState hX.inj (div_pos hd hT) hm hw
  change preState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (times f X))
    ((prim f x-p/T)/(d/T)) = (before (times f X) (prim f x) - (n:ℝ)*prim f x -
    ((∑ i, if (times f X).2 i ≤ p/T then (1:ℝ) else 0) - (n:ℝ)*(p/T))) / √((n:ℝ)*(d/T)) at hpre
  rw [hpre, midCurve, show p+d*((prim f x-p/T)/(d/T)) = T*prim f x by field_simp; ring,
    s.curve_eq h hT hx, hleft, batchZ, block_sqrt hT hn, hn]
  field_simp
  ring

theorem GoodOff.lift {D : Set ℝ} (h : Dens f g) (s : Spot f lo hi A B) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hd : 0 < d) (hm : 1 ≤ (n:ℝ)*(d/T)) (hX : Reg f X)
    (hP : PartitionOn allowed P) (hA : T*prim f A ≤ p) (hB : p+d ≤ T*prim f B)
    (hg : GoodOff η β (1/√((n:ℝ)*(d/T))) D (windowJumps (p/T) (d/T) (times f X)))
    (hu : HasEnergyOn (midCurve f X P T A B p d) 0 1 (η^2))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, |midCurve f X P T A B p d t| ≤ η) :
    ∃ S : Finset ℝ, β*T*√d ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, x ∈ Icc A B ∧ T*prim f x ∈ Ioc p (p+d) ∧ (T*prim f x - p)/d ∉ D ∧
        ∃ e ∈ P, x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
  let R := √((n:ℝ)*(d/T))
  let τ := windowJumps (p/T) (d/T) (times f X)
  let u := midCurve f X P T A B p d
  let C := (crossings (1/R) β τ u).filter (· ∉ D)
  have hR : 0 < R := sqrt_pos.mpr (zero_lt_one.trans_le hm)
  have hn₀ : 0 < (n:ℝ) := hn.symm ▸ pow_pos hT 3
  have lift (t : ℝ) (ht : t ∈ C) :
      ∃ x, (prim f x - p/T)/(d/T) = t ∧ x ∈ Icc A B ∧ T*prim f x ∈ Ioc p (p+d) ∧
        (T*prim f x - p)/d ∉ D ∧
        ∃ e ∈ P, x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
    obtain ⟨ht, htD⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht',hpre,hpost⟩ := Finset.mem_filter.mp ht
    rw [postState_eq, ite_eq_left ht'] at hpost
    have hmem := ht'
    unfold τ windowJumps at hmem
    rw [ite_eq_left hX.inj] at hmem
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hmem
    have hw : prim f (X i) ∈ Ioc (p/T) (p/T+d/T) := (Finset.mem_filter.mp hi').2
    have hw' : T*prim f (X i) ∈ Ioc p (p+d) := by
      rw [← add_div] at hw
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hT).mp hw.1,
        by rw [mul_comm]; exact (le_div_iff₀ hT).mp hw.2⟩
    have hAB : X i ∈ Icc A B := by
      constructor
      · by_contra! hlt
        have := mul_le_mul_of_nonneg_left (h.mono hlt.le) hT.le
        linarith [hw'.1]
      · by_contra! hlt
        have := mul_lt_mul_of_pos_left (h.prim_lt hlt (.inl (s.fpos (right_mem_Icc.mpr s.lt.le)))) hT
        linarith [hw'.2]
    have eD : (T*prim f (X i) - p)/d = ((times f X).2 i - p/T)/(d/T) := by
      change _ = (prim f (X i) - p/T)/(d/T); field_simp
    refine ⟨X i, rfl, hAB, hw', by rw [eD]; exact htD, ?_⟩
    obtain ⟨e,he,hie⟩ := hP.covers _ (Ioo_subset_Ico_self (hX.mem i))
    refine ⟨e,he,hie,?_⟩
    rw [hP.crossing_iff (fun j => (hX.mem j).1.le) he (Ico_subset_Icc_self hie), jump hX i]
    let F := ∫ z in (0:ℝ)..X i, histogram X P z
    let q := (prim f (X i)-p/T)/(d/T)
    have eq : preState (1/R) τ q - u q = (n:ℝ)*(leftCDF X (X i) - F)/R :=
      mid_preState h s hT hn hd hm hX hAB hw P
    change preState (1/R) τ q - u q < -β*(1/R) at hpre
    change β*(1/R) < preState (1/R) τ q + 1/R - u q at hpost
    rw [eq] at hpre
    rw [add_sub_right_comm,eq] at hpost
    change leftCDF X (X i) + β/n ≤ F ∧ F + β/n ≤ leftCDF X (X i) + 1/n
    field_simp at hpre hpost ⊢
    constructor <;> linarith only [hpre,hpost]
  choose! F hF using lift
  have hinj : InjOn F (↑C : Set ℝ) := by
    intro t ht s hs h
    rw [← (hF t ht).1,h,(hF s hs).1]
  refine ⟨C.image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    have h := hg.2 _ hu ha
    change β/(1/R) ≤ (C.card:ℝ) at h
    unfold R at h
    rw [div_div_eq_mul_div,div_one,block_sqrt hT hn,← mul_assoc] at h
    exact h
  · intro x hx'
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx'
    exact (hF t ht).2

end OracleCount
