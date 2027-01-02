module
public import Penalised.FastEndpointWindow
public import Penalised.FastEndpointGrid
public import Penalised.FastEndpointCover
public import Penalised.FastEndpointCharge
import Mathlib.Tactic

/-! Compare raw endpoint sums with the integral over a slope. Bins
without a successful tile pay only for the part inside the slope. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointSum
open Set MeasureTheory Classical RawTransfer EndpointWindow EndpointCover ShapePacking

variable {p q M ε h L η : ℝ} {v r g : ℝ → ℝ} {D H : Bins} {e : ℝ × ℝ}
  {J S : Finset ℤ} {l u : ℤ → ℝ}

def charged (p q : ℝ) (v r : ℝ → ℝ) := (Icc p q).indicator fun x => v x/r x

theorem accurate (hd : FreePartition D) (he : e ∈ D)
    (hg : RawTransfer.Weight p q M (charged p q v r)) (hq : q ≤ 1)
    (hh : 0 < h) (hM : 0 ≤ M) (hsm : M/L^6 ≤ ε)
    (hcharge : ∀ {y : ℝ}, y ∈ Icc p q → e.1 < e.2 → Icc e.1 e.2 ⊆ Icc p q →
      (∃ x ∈ Icc e.1 e.2, |x-y| ≤ h) → |(e.2-e.1)/h-r y| ≤ η →
      |h*v e.2 - ∫ t in e.1..e.2, charged p q v r t| ≤ ε*h)
    (hr : Regular r p q h L η e) :
    |h * RawWeight.weight false (h/L^6) ((Icc p q).indicator v) e -
      ∫ t in e.1..e.2, charged p q v r t| ≤ ε*h := by
  have hproper := (hd.proper _ he).2.1
  by_cases hl : h/L^6 < e.2-e.1
  · obtain ⟨h₁,h₂,y,hy,hx,hw⟩ := hr hl
    have ht := h₂.trans_le hq
    have hx' : e.2 ∈ Icc p q := ⟨(h₁.trans hproper).le,h₂.le⟩
    simpa only [RawWeight.weight,EventRaw.keep,EventRaw.point,Bool.false_eq_true,
      ite_false,hl,ht,and_self,ite_true,indicator_of_mem hx'] using
        hcharge hy hproper (Icc_subset_Icc h₁.le h₂.le) hx hw
  have hz : RawWeight.weight false (h/L^6) ((Icc p q).indicator v) e = 0 := by
    simp [RawWeight.weight,EventRaw.keep,hl]
  rw [hz,mul_zero,zero_sub,abs_neg,abs_of_nonneg (nonneg hd hg he)]
  refine (EndpointCover.single hd hg he).trans ((mul_le_mul_of_nonneg_left (le_of_not_gt hl) hM).trans ?_)
  exact (show M*(h/L^6) = (M/L^6)*h by ring).le.trans
    (mul_le_mul_of_nonneg_right hsm hh.le)

theorem many (hd : FreePartition D) (hsub : H ⊆ D) (hh : 0 < h) (hM : 0 ≤ M)
    (hv : RawTransfer.Weight p q M v) (hg : RawTransfer.Weight p q M g)
    (hl : ∀ i ∈ J, u i - l i ≤ h)
    (hc : ∀ e ∈ H, ∀ x ∈ Icc e.1 e.2 ∩ Icc p q, ∃ i ∈ J, x ∈ Icc (l i) (u i)) :
    |∑ e ∈ H, (h*RawWeight.weight false (h/L^6) v e - ∫ x in e.1..e.2, g x)| ≤
      M*h*(RawSparse.count D J l u + J.card) := by
  let A := H.filter fun e => e.2 ∈ Icc p q
  let W := RawWeight.weight false (h/L^6) v
  have ha : A ⊆ meeting D J l u := by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    have hw := (hd.proper _ (hsub he)).2.1.le
    obtain ⟨i,hi,h⟩ := hc e he e.2 ⟨right_mem_Icc.mpr hw,hx⟩
    exact Finset.mem_filter.mpr ⟨hsub he,i,hi,hw.trans h.2,h.1⟩
  have hb : |∑ e ∈ H, h*W e| ≤ M*h*RawSparse.count D J l u := by
    have he : (∑ e ∈ A, h*W e) = ∑ e ∈ H, h*W e := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro e he hn
      have ht : v e.2 = 0 := by_contra fun h => hn (Finset.mem_filter.mpr ⟨he,hv.supp _ h⟩)
      simp [W,RawWeight.weight,EventRaw.point,ht]
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ A, M*h := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [abs_mul,abs_of_pos hh,mul_comm]
        exact mul_le_mul_of_nonneg_right
          (RawWeight.bound hd (hsub (Finset.mem_filter.mp he).1) hv.bound false _) hh.le
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ha)) (by positivity)
  rw [Finset.sum_sub_distrib,mul_add]
  refine (abs_sub _ _).trans (add_le_add hb ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun e he => nonneg hd hg (hsub he))]
  exact cover hd hsub hg hh.le hl hc

def Close (D : Bins) (v g : ℝ → ℝ) (h L ε : ℝ) (e : ℝ × ℝ) : Prop :=
  e ∈ D ∧ |h * RawWeight.weight false (h/L^6) v e - ∫ t in e.1..e.2, g t| ≤ ε*h

/-- Successful and failed tiles are allowed to share endpoints.
A bin meeting even one successful tile gets the small per-bin error. -/
theorem compare (hd : FreePartition D) (hh : 0 < h) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (hv : RawTransfer.Weight p q M v) (hg : RawTransfer.Weight p q M g)
    (hl : ∀ i ∈ S, u i - l i ≤ h)
    (hc : ∀ x ∈ Icc p q, ∃ i ∈ S, x ∈ Icc (l i) (u i))
    (hsub : J ⊆ S)
    (ha : ∀ i ∈ S, i ∉ J → ∀ e ∈ D, ∀ x ∈ Icc e.1 e.2, x ∈ Icc (l i) (u i) →
      Close D v g h L ε e) :
    |h*RawWeight.total false (h/L^6) v D - ∫ x in p..q, g x| ≤
      ε*h*RawSparse.count D S l u + M*h*(RawSparse.count D J l u + J.card) := by
  let G := fun e => e ∈ meeting D S l u ∧ Close D v g h L ε e
  let F := fun e : ℝ × ℝ => h * RawWeight.weight false (h/L^6) v e -
    ∫ x in e.1..e.2, g x
  have hgood : |∑ e ∈ D.filter G, F e| ≤ ε*h*RawSparse.count D S l u := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ D.filter G, ε*h := Finset.sum_le_sum fun _ he =>
        (Finset.mem_filter.mp he).2.2.2
      _ ≤ _ := by
        have hs : D.filter G ⊆ meeting D S l u := fun _ he => (Finset.mem_filter.mp he).2.1
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hs)) (by positivity)
  rw [RawWeight.total,Finset.mul_sum,← total_piece hd hg hp hq hpq,
    ← Finset.sum_sub_distrib,← Finset.sum_filter_add_sum_filter_not D G]
  refine (abs_add_le _ _).trans (add_le_add hgood
    (many hd (Finset.filter_subset ..) hh hM hv hg (fun i hi => hl i (hsub hi)) ?_))
  intro e he x hx
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp he
  obtain ⟨i,hi,ht⟩ := hc x hx.2
  by_cases hj : i ∈ J
  · exact ⟨i,hj,ht⟩
  exact (hn ⟨Finset.mem_filter.mpr ⟨he,i,hi,hx.1.1.trans ht.2,ht.1.trans hx.1.2⟩,
    ha i hi hj e he x hx.1 ht⟩).elim

end OracleCount.Penalised.Extreme.Fast.EndpointSum
