module
public import Penalised.FastMarkedCell
public import Penalised.FastRawWeight
public import Penalised.FastRawSparse
import Mathlib.Tactic

/-! A single charge for each short bin meeting any failed tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedSum
open Real MeasureTheory Set Filter Topology MarkedBase ShapePacking MarkedCell
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f g v : ℝ → ℝ} {D : Bins} {J I : Set ℝ}
    {b U T w h L γ ε d R : ℝ} {e : ℝ × ℝ}

def total (v : ℝ → ℝ) (D : Bins) (d : ℝ) (I : Set ℝ) :=
  ∑ e ∈ bins D d I, v e.1

theorem total_eq (v : ℝ → ℝ) (D : Bins) (d : ℝ) (I : Set ℝ) :
    total v D d I = RawWeight.total true d (I.indicator v) D := by
  simp only [total,bins,Finset.sum_filter,RawWeight.total,RawWeight.weight,
    EventRaw.keep,EventRaw.point,↓reduceIte,indicator,ite_and]

theorem one (D : Bins) (d : ℝ) (I : Set ℝ) :
    total (fun _ => 1) D d I = ((bins D d I).card:ℝ) := by simp [total]

def delta (γ : ℝ) (f v : ℝ → ℝ) (X : Fin n → ℝ) (L : ℝ) (J : Set ℝ) (e : ℝ × ℝ) :=
  (if e.1 ∈ J then MarkedCell.cost γ f X L e else 0) - v e.1

theorem sum_delta (hJ : J ⊆ I) :
    (∑ e ∈ bins D d I, delta γ f v X L J e) =
      (n:ℝ)/L*loss γ f X D d J - total v D d I := by
  unfold delta
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  have eq : (bins D d I).filter (fun e => e.1 ∈ J) = bins D d J := by
    ext e
    simp only [bins,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,hJ h.2.2⟩,h.2.2⟩⟩
  rw [eq,loss,Finset.mul_sum]
  rfl

theorem power_bound (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) (hi : Bias.Inside e) :
    |(f e.1)^γ| ≤ U^γ := by
  have hx : e.1 ∈ Icc (0:ℝ) 1 := ⟨hi.1,hi.2.1.le.trans hi.2.2⟩
  have hp := (P.positive _ hx).le
  rw [abs_of_nonneg (rpow_nonneg hp _)]
  exact rpow_le_rpow hp (P.upper _ hx) hg

theorem bad (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) (hL : 0 < L)
    (ha : Accurate γ f X w h L 1) (hi : Bias.Inside e)
    (hw : w ≤ e.2-e.1) (hs : e.2-e.1 ≤ h/L^6) (hv : |v e.1| ≤ U^γ) :
    |delta γ f v X L J e| ≤ (1+U^γ)*(1+MarkedCell.noise f X L e) := by
  have hn := noise_nn (X := X) (f := f) (e := e) hL
  apply (abs_sub _ _).trans
  have ht := ha e hi hw hs
  have hm : |(f e.1)^γ*MarkedCell.noise f X L e| ≤ U^γ*MarkedCell.noise f X L e := by
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (power_bound P hg hi) hn
  split
  · linarith only [ht,hm,hv,abs_sub_abs_le_abs_sub (MarkedCell.cost γ f X L e) ((f e.1)^γ*MarkedCell.noise f X L e)]
  rw [abs_zero]
  linarith only [hv,hn,hm,abs_nonneg ((f e.1)^γ*MarkedCell.noise f X L e)]

theorem good (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ)
    (ha : Accurate γ f X w h L ε) (hi : Bias.Inside e)
    (hw : w ≤ e.2-e.1) (hs : e.2-e.1 ≤ h/L^6) (hj : e.1 ∈ J)
    (he : ε ∈ Icc (0:ℝ) 1) (hz : |MarkedCell.noise f X L e - 1| ≤ ε) :
    |delta γ f (fun x => (f x)^γ) X L J e| ≤ ε*(3+U^γ) := by
  rw [delta,ite_eq_left hj]
  refine (abs_sub_le _ ((f e.1)^γ*MarkedCell.noise f X L e) _).trans (le_trans
    (add_le_add (ha e hi hw hs) (show _ ≤ U^γ*ε from ?_)) ?_)
  · rw [← mul_sub_one,abs_mul]
    exact mul_le_mul (power_bound P hg hi) hz (abs_nonneg _) ((abs_nonneg _).trans
      (power_bound P hg hi))
  linarith only [mul_le_mul_of_nonneg_left ((abs_le.mp hz).2.trans he.2) he.1]

private theorem charge {S Q : Bins} {a Z : ℝ × ℝ → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hn : ∀ e, 0 ≤ Z e) (he : 0 ≤ ε)
    (ha : ∀ e ∈ S, |a e| ≤ M*(1+Z e)) (hg : ∀ e ∈ S, e ∉ Q → |a e| ≤ ε) :
    |∑ e ∈ S, a e| ≤ ε*S.card + M*(Q.card + ∑ e ∈ Q, Z e) := by
  calc
    _ ≤ ∑ e ∈ S, |a e| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ e ∈ S, (ε + if e ∈ Q then M*(1+Z e) else 0) := by
      apply Finset.sum_le_sum
      intro e h
      split
      · exact (ha e h).trans (le_add_of_nonneg_left he)
      · simpa using hg e h (by assumption)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm _ ε,
        ← Finset.sum_filter,← Finset.mul_sum]
      apply add_le_add le_rfl
      refine mul_le_mul_of_nonneg_left ?_ hm
      have eq : (∑ e ∈ Q, (1+Z e)) = Q.card + ∑ e ∈ Q, Z e := by simp [Finset.sum_add_distrib]
      rw [← eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ h => (Finset.mem_filter.mp h).2) (fun e _ _ => add_nonneg zero_le_one (hn e))

theorem compare {S : Finset ℤ} {a c : ℤ → ℝ}
    (P : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) (hL : 0 < L) (he : 0 ≤ ε)
    (hD : Valid w D) (hJ : J ⊆ I) (hv : ∀ x ∈ I, |v x| ≤ U^γ)
    (ha : Accurate γ f X w h L 1)
    (hc : ShapeSparse.Controlled f X D S a c b 1 T h L R)
    (hok : ∀ e ∈ bins D (h/L^6) I, e ∉ meeting D S a c → |delta γ f v X L J e| ≤ ε) :
    |(n:ℝ)/L*loss γ f X D (h/L^6) J - total v D (h/L^6) I| ≤
      ε*total (fun _ => 1) D (h/L^6) I +
        (1+U^γ)*(RawSparse.factor b 1 T*(S.card+R/L)) := by
  let Q := shorts (meeting D S a c) (h/L^6)
  have hU := P.pos.trans_le P.ordered
  have hM : 0 ≤ 1+U^γ := by positivity
  rw [← sum_delta hJ,one]
  refine (charge (Q := Q) (Z := MarkedCell.noise f X L) hM (fun _ => noise_nn hL)
    he ?_ ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hM))
  · intro e hi
    obtain ⟨hd,hs,hx⟩ := Finset.mem_filter.mp hi
    exact bad P hg hL ha (hD.1.proper e hd) (hD.2 e hd) hs (hv _ hx)
  · intro e hi hn
    exact hok e hi (fun hm => hn (Finset.mem_filter.mpr ⟨hm,(Finset.mem_filter.mp hi).2.1⟩))
  · simp only [MarkedCell.noise,← Finset.mul_sum]
    exact (add_le_add (Nat.cast_le.mpr (Finset.card_filter_le ..)) le_rfl).trans hc.2

end OracleCount.Penalised.Extreme.Fast.MarkedSum
