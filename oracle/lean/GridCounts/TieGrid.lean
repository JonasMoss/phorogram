module
public import GridCounts.GMomentGrid
public import GridCounts.GaussPath
public import GridCounts.CostData
import Mathlib.Tactic

/-! # Vary one interior height of the Gaussian window

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
A height change by z in natural units adds z to one increment and
subtracts z from the next. The changes cancel at every later site.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T G x R p : ℝ} {t : Fin (k+1) → Icc l r}

/-- Reconstruct physical cumulative masses at the grid sites. -/
def gridMass (f : ℝ → ℝ) (T : ℝ) (t : Fin (k+1) → Icc l r) (u : Fin k → ℝ) (a : ℝ) :=
  probClock f a + (if h : ∃ i, (t i).val = a then gridPath u h.choose else 0)/T^2

@[fun_prop]
theorem measurable_gridMass (f : ℝ → ℝ) (T : ℝ) (t : Fin (k+1) → Icc l r) (a : ℝ) :
    Measurable (fun u => gridMass f T t u a) := by
  unfold gridMass
  split
  · exact measurable_const.add (((measurable_pi_apply _).comp measurable_gridPath).div_const _)
  · exact measurable_const

theorem WindowGrid.physical_surj (hw : WindowGrid T (G/T) x R t)
    (hp : p ∈ latticeSites l (1/G) ∩ Icc l r) : ∃ i, (t i).val = p := by
  have hu : T*(p-l) ∈ latticeSites 0 (1/(G/T)) := by
    obtain ⟨j,hj⟩ := hp.1
    refine ⟨j,?_⟩
    dsimp only at hj ⊢
    rw [← hj,div_div_eq_mul_div]
    ring
  have hb : T*(p-l) ∈ Icc 0 (T*(r-l)) :=
    ⟨mul_nonneg hw.time.le (sub_nonneg.mpr hp.2.1),
      mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2.2 _) hw.time.le⟩
  obtain ⟨i,hi⟩ := hw.surj hu hb
  exact ⟨i,sub_left_inj.mp (mul_left_cancel₀ hw.time.ne' hi)⟩

theorem WindowGrid.sites_card (hw : WindowGrid T (G/T) x R t)
    (hs : (latticeSites l (1/G) ∩ Icc l r).Finite) :
    hs.toFinset.card ≤ k+1 := by
  have hi : hs.toFinset ⊆ Finset.univ.image fun i => (t i).val := by
    intro a ha
    obtain ⟨i,rfl⟩ := hw.physical_surj (hs.mem_toFinset.mp ha)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simpa using (Finset.card_le_card hi).trans Finset.card_image_le

private theorem gridPath_shift {i j : Fin k} (hij : i.succ = j.castSucc)
    (u : Fin k → ℝ) (z : ℝ) (a : Fin (k+1)) :
    gridPath (fun h => u h + if h = i then z else if h = j then -z else 0) a =
      gridPath u a + if a = i.succ then z else 0 := by
  unfold gridPath
  induction a using Fin.induction with
  | zero => simp [Ne.symm (Fin.succ_ne_zero i)]
  | succ m ih =>
    rw [Fin.partialSum_succ,Fin.partialSum_succ,ih]
    have h₁ : m.castSucc = i.succ ↔ m = j := by rw [hij,Fin.castSucc_inj]
    simp only [h₁,Fin.succ_inj]
    have h₂ : i ≠ j := by
      have h := congrArg Fin.val hij
      rw [Fin.val_succ,Fin.val_castSucc] at h
      omega
    split_ifs <;> first | omega | ring

theorem WindowGrid.gridMass_shift (hw : WindowGrid T (G/T) x R t) (f : ℝ → ℝ)
    (hp : p ∈ latticeSites l (1/G) ∩ Ioo l r) :
    ∃ i j : Fin k, i ≠ j ∧ ∀ (u : Fin k → ℝ) (z a : ℝ),
      gridMass f T t (fun h => u h + if h = i then z else if h = j then -z else 0) a =
        gridMass f T t u a + if a = p then z/T^2 else 0 := by
  obtain ⟨m,hm⟩ := hw.physical_surj (p := p) ⟨hp.1,hp.2.1.le,hp.2.2.le⟩
  have h₀ : m ≠ 0 := fun he => hp.2.1.ne (hw.start.symm.trans (he ▸ hm))
  have hk : m ≠ Fin.last k := fun he => hp.2.2.ne (hm.symm.trans (he.symm ▸ hw.stop))
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h₀
  have hlt : i.val+1 < k :=
    lt_of_le_of_ne i.isLt (fun he => hk (Fin.ext he))
  let j : Fin k := ⟨i.val+1,hlt⟩
  have hij : i.succ = j.castSucc := rfl
  refine ⟨i,j,ne_of_lt (show i < j from Nat.lt_succ_self i.val),?_⟩
  intro u z a
  unfold gridMass
  by_cases ha : ∃ m, (t m).val = a
  · have hiff : ha.choose = i.succ ↔ a = p :=
      ⟨fun e => ha.choose_spec.symm.trans (e ▸ hm),
        fun e => hw.increasing.injective (Subtype.ext (ha.choose_spec.trans (e.trans hm.symm)))⟩
    simp only [dite_eq_left ha,gridPath_shift hij,hiff]
    split <;> ring
  · have hap : a ≠ p := fun he => ha ⟨i.succ,hm.trans he.symm⟩
    simp [ha,hap]

theorem WindowGrid.gridMass_ae (hw : WindowGrid T (G/T) x R t)
    {f : ℝ → ℝ} {P : Measure (WindowPath l r)} (h : WindowGaussian f l r T P) :
    ∀ᵐ Z ∂P, EqOn (gridMass f T t (gridIncrements t (fun _ => 0) Z)) (stepGaussian f T Z)
      (latticeSites l (1/G) ∩ Icc l r) := by
  have hlr := (t 0).property.1.trans (t 0).property.2
  filter_upwards [h.starts_zero hlr] with Z hZ
  have hz : Z (t 0) = 0 := by rwa [show t 0 = ⟨l,left_mem_Icc.mpr hlr⟩ from Subtype.ext hw.start]
  have he (i : Fin (k+1)) : gridPath (gridIncrements t (fun _ => 0) Z) i = Z (t i) := by
    unfold gridPath
    induction i using Fin.induction with
    | zero => simp [hz]
    | succ j ih =>
      rw [Fin.partialSum_succ,ih,gridIncrements]
      ring
  intro p hp
  have hm := hw.physical_surj hp
  have heq : t hm.choose = ⟨p,hp.2⟩ := Subtype.ext hm.choose_spec
  rw [gridMass,stepGaussian,dite_eq_left hm,dite_eq_left hp.2,he,heq]

end OracleCount.GridCone
