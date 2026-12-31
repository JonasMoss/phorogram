module
public import WidthPower.PatchCompare
import Mathlib.Tactic

/-! The bins of a near-maximiser for the power a, on one cell of a grid, can be put into a
near-maximiser of least squares without losing much. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter MeasureTheory Penalised
open Penalised.Extreme.Fast (criterion)
open Penalised.Extreme.Fast.Bias (phi psi)

variable {a s t u U₀ κ w y p Δ Δ' : ℝ} {f : ℝ → ℝ} {z : ℕ → ℝ} {n k : ℕ} {X : Fin n → ℝ} {A D E : Bins}

/-- Bins between consecutive cuts add up. -/
theorem children_add (hE : FreePartition E) (ht : HasCuts {t} E) (hst : s ≤ t) (htu : t ≤ u)
    (F : ℝ × ℝ → ℝ) : ∑ e ∈ children E (s,u), F e =
      (∑ e ∈ children E (s,t), F e) + ∑ e ∈ children E (t,u), F e := by
  classical
  have hdis : Disjoint (children E (s,t)) (children E (t,u)) := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨h1,-,h2⟩ := Finset.mem_filter.mp he
    obtain ⟨-,h3,-⟩ := Finset.mem_filter.mp hf
    exact ((h3.trans_lt (hE.proper e h1).2.1).trans_le h2).false
  rw [← Finset.sum_union hdis]
  congr 1
  ext e
  simp only [children,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro ⟨h1,h2,h3⟩
    rcases ht t (by simp) e h1 with h|h
    · exact .inl ⟨h1,h2,h⟩
    · exact .inr ⟨h1,h,h3⟩
  · rintro (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · exact ⟨h1,h2,h3.trans htu⟩
    · exact ⟨h1,hst.trans h2,h3⟩

/-- A finite grid of cuts z 0 < ... < z k in the unit interval. -/
structure Mesh (z : ℕ → ℝ) (k : ℕ) : Prop where
  zero : 0 ≤ z 0
  one : z k ≤ 1
  step : ∀ i < k, z i < z (i+1)

theorem Mesh.mono (h : Mesh z k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : z i ≤ z j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.step j (by omega)).le

theorem mesh_sum (h : Mesh z k) (hE : FreePartition E) (hz : ∀ i ≤ k, HasCuts {z i} E)
    (F : ℝ × ℝ → ℝ) : ∑ i ∈ Finset.range k, ∑ e ∈ children E (z i,z (i+1)), F e =
      ∑ e ∈ children E (z 0,z k), F e := by
  have key : ∀ j ≤ k, ∑ i ∈ Finset.range j, ∑ e ∈ children E (z i,z (i+1)), F e =
      ∑ e ∈ children E (z 0,z j), F e := by
    intro j
    induction j with
    | zero =>
      intro _
      have : children E (z 0,z 0) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp he
        exact ((h2.trans_lt (hE.proper e h1).2.1).trans_le h3).false
      simp [this]
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ,ih (by omega),
        children_add hE (hz j (by omega)) (h.mono (Nat.zero_le _) (by omega)) (h.step j hj).le]
  exact key k le_rfl

theorem cuts_pair (h1 : HasCuts {s} E) (h2 : HasCuts {t} E) : HasCuts {s,t} E := by
  intro z hz e he
  rcases Finset.mem_insert.mp hz with h|h
  · exact h1 z (by simp [h]) e he
  · exact h2 z h e he

/-- The bins of D between two grid points satisfy the exchange inequality for the power a.
Dividing each cell by its own weight gives nearly the exchange inequality of least squares. -/
theorem splice {v L U : ℕ → ℝ} {lam : ℝ} (hm : Mesh z k) (hk : 0 < k) (hlam : 0 < lam) (hU₀ : 0 ≤ U₀)
    (hb : ∀ i < k, Band a (v i) κ (L i) (U i) ∧ U i ≤ U₀ ∧ lam ≤ v i^(a-1))
    (hκ : 0 ≤ κ) (hf : H1Density f) (hn : 0 < n) (hw : 0 < w) (hp : 0 ≤ p) (hΔ : 0 ≤ Δ)
    (hD : NearMax w Δ (criterion a p X) D) (hA : NearMax w Δ' (criterion 1 p X) A)
    (hzD : ∀ i ≤ k, HasCuts {z i} D) (hzA : ∀ i ≤ k, HasCuts {z i} A)
    (hbf : ∀ i < k, ∀ x ∈ Icc (z i) (z (i+1)), ext f x ∈ Icc (L i) (U i))
    (hhD : ∀ i < k, ∀ e ∈ children D (z i,z (i+1)), sampleHeight X e.1 e.2 ∈ Icc (L i) (U i))
    (hhA : ∀ i < k, ∀ e ∈ children A (z i,z (i+1)), sampleHeight X e.1 e.2 ∈ Icc (L i) (U i))
    (hy : NoiseBound f w univ X y) :
    ∃ F, NearMax w (Δ' + (k*Δ + κ*(burden f X A p w y U₀ (z 0) (z k)+
        burden f X D p w y U₀ (z 0) (z k)))/lam)
        (criterion 1 p X) F ∧ ∀ x ∈ Ico (z 0) (z k), histogram X F x = histogram X D x := by
  classical
  obtain ⟨βA,hA0,hAs,hAb⟩ := bin_compare hf hn hw hp hA.valid hU₀ hy
  obtain ⟨βD,hD0,hDs,hDb⟩ := bin_compare hf hn hw hp hD.valid hU₀ hy
  have h0k := cuts_pair (hzA 0 (Nat.zero_le _)) (hzA k le_rfl)
  obtain ⟨F,hF,hFs,hFh⟩ := swap hA.valid h0k hD.valid
    (cuts_pair (hzD 0 (Nat.zero_le _)) (hzD k le_rfl))
  let S := fun (E : Bins) (i : ℕ) => ∑ e ∈ children E (z i,z (i+1)), score 1 p X e
  let T := fun (β : ℝ × ℝ → ℝ) (E : Bins) (i : ℕ) => ∑ e ∈ children E (z i,z (i+1)), β e
  have cell (i) (hi : i < k) : lam*(S A i-S D i) ≤ Δ + κ*(T βA A i+T βD D i) := by
    obtain ⟨hB,hUU,hl⟩ := hb i hi
    have hzi := hm.step i hi
    have h0 : 0 ≤ z i := hm.zero.trans (hm.mono (Nat.zero_le _) (by omega))
    have h1 : z (i+1) ≤ 1 := (hm.mono (by omega) le_rfl).trans hm.one
    have cD := cuts_pair (hzD i (by omega)) (hzD (i+1) hi)
    have cA := cuts_pair (hzA i (by omega)) (hzA (i+1) hi)
    let Q := common a (v i) (L i) (U i) (ext f) X (z (i+1)) -
      common a (v i) (L i) (U i) (ext f) X (z i)
    have comp {E : Bins} {β : ℝ × ℝ → ℝ} (hE : Valid w E) (hc : HasCuts {z i,z (i+1)} E)
        (hh : ∀ e ∈ children E (z i,z (i+1)), sampleHeight X e.1 e.2 ∈ Icc (L i) (U i))
        (hbin : ∀ e ∈ E, ∀ a v κ L U : ℝ, Band a v κ L U → U ≤ U₀ →
          (∀ x ∈ Icc e.1 e.2, ext f x ∈ Icc L U) → sampleHeight X e.1 e.2 ∈ Icc L U →
          |common a v L U (ext f) X e.2-common a v L U (ext f) X e.1 -
            (score a p X e-v^(a-1)*score 1 p X e)| ≤ κ*β e) :
        |Q - ((∑ e ∈ children E (z i,z (i+1)), score a p X e)-v i^(a-1)*S E i)| ≤ κ*T β E i := by
      have ht := telescope hE.1 hc h0 hzi h1 (common a (v i) (L i) (U i) (ext f) X)
      unfold Q S T
      rw [← ht,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      obtain ⟨h2,h3,h4⟩ := Finset.mem_filter.mp he
      exact hbin e h2 a (v i) κ (L i) (U i) hB hUU
        (fun x hx => hbf i hi x ⟨h3.trans hx.1,hx.2.trans h4⟩) (hh e he)
    have c1 := abs_le.mp (comp hA.valid cA (hhA i hi) hAb)
    have c2 := abs_le.mp (comp hD.valid cD (hhD i hi) hDb)
    obtain ⟨G,hG,hGs,-⟩ := swap hD.valid cD hA.valid cA
    have h2 := hD.bound G hG
    rw [criterion_sum,criterion_sum,hGs] at h2
    change _ - (∑ e ∈ children D (z i,z (i+1)), score a p X e) +
      (∑ e ∈ children A (z i,z (i+1)), score a p X e) ≤ _ at h2
    have h3 : v i^(a-1)*(S A i-S D i) ≤ Δ + κ*(T βA A i+T βD D i) := by
      linarith [c1.1,c1.2,c2.1,c2.2]
    rcases le_total 0 (S A i-S D i) with h|h
    · exact (mul_le_mul_of_nonneg_right hl h).trans h3
    · have hT {E : Bins} {β : ℝ × ℝ → ℝ} (h : ∀ e ∈ E, 0 ≤ β e) : 0 ≤ T β E i :=
        Finset.sum_nonneg fun e he => h e (Finset.mem_filter.mp he).1
      have := mul_nonneg hκ (add_nonneg (hT hA0) (hT hD0))
      linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le h]
  have total := Finset.sum_le_sum fun i (hi : i ∈ Finset.range k) => cell i (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib] at total
  simp only [S,T] at total
  rw [mesh_sum hm hA.valid.1 hzA,mesh_sum hm hD.valid.1 hzD,mesh_sum hm hA.valid.1 hzA,
    mesh_sum hm hD.valid.1 hzD] at total
  have hzz : z 0 < z k := (hm.step 0 hk).trans_le (hm.mono (by omega) le_rfl)
  have sA := hAs _ _ hm.zero hzz hm.one h0k
  have sD := hDs _ _ hm.zero hzz hm.one (cuts_pair (hzD 0 (Nat.zero_le _)) (hzD k le_rfl))
  have h6 := mul_le_mul_of_nonneg_left (add_le_add sA sD) hκ
  refine ⟨F,⟨hF,fun B hB => ?_⟩,hFh X⟩
  have h3 := hA.bound B hB
  have h4 : criterion 1 p X F = criterion 1 p X A - (∑ e ∈ children A (z 0,z k), score 1 p X e) +
      ∑ e ∈ children D (z 0,z k), score 1 p X e := by
    rw [criterion_sum,criterion_sum,hFs]; rfl
  have h5 := (le_div_iff₀' hlam).mpr (total.trans (add_le_add_right h6 _))
  rw [h4]; linarith

/-- The power-one criterion is least squares up to a constant. -/
theorem criterion_one {B : Bins} (hB : FreePartition B) (p : ℝ) (X : Fin n → ℝ) :
    criterion 1 p X B = lsScore X p B - n*sampleMass X 0 1 := by
  have h2 := (refines_unit hB).sum_sampleMass (unit_partition (G := 1) (by decide)).free hB
    (b := (0,1)) (by simp) X
  rw [children_unit hB] at h2
  have h3 : ∑ e ∈ B, (e.2-e.1)*phi 1 (sampleHeight X e.1 e.2) = energy X B - sampleMass X 0 1 := by
    rw [← h2]
    unfold energy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← height_mass X (hB.proper e he).2.1]
    unfold phi
    rw [ite_eq_right one_ne_zero,show (1:ℝ)+1 = 2 by norm_num,rpow_two]; ring
  unfold criterion lsScore
  rw [h3,Extreme.Fast.penalty_one]; ring

theorem nearMax_one {B : Bins} : NearMax w Δ (criterion 1 p X) B ↔ NearMax w Δ (lsScore X p) B := by
  constructor <;> intro h <;> refine ⟨h.valid,fun C hC => ?_⟩ <;> have := h.bound C hC <;>
    simp only [criterion_one hC.1,criterion_one h.valid.1] at * <;> linarith

end OracleCount.WidthPower
