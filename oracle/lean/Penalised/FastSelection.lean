module
public import Penalised.FastExpansion
import Mathlib.Tactic

/-! From a fitted score to the scalar fast-price problem. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

def shortCount (f : ℝ → ℝ) (γ L d : ℝ) (D : Bins) :=
  total (shorts D (splitAt d L)) (powerWeight f γ)/d

def cap (W : ℝ) := 4*(W+2)
def multiplier (W : ℝ) := 10 + cap W + W

variable {p M W u y B N e A b q : ℝ}

theorem optimal_cost (hm : 0 < M) (hp : 1 ≤ p) :
    let c := Price.root (M^3/12) p / M
    M/(12*c^2) + p*(c*M) = Price.benchmark (M^3/12) p := by
  intro c
  have ha : 0 < M^3/12 := by positivity
  have hp' : 0 < p := by linarith
  have hr := Price.root_pos ha hp'
  have he := Price.root_cube ha hp'
  unfold Price.benchmark Price.effective c
  rw [ite_eq_right (not_lt.mpr hp)]
  field_simp at he ⊢
  linarith only [he]

/-- The half-count noise estimate bounds the size of the fit even when
the price tends to one. This step precedes the capped bias theorem. -/
theorem absorb (hp : 1 ≤ p) (he : 0 ≤ e) (he' : e ≤ 1/32)
    (hw : 0 ≤ W) (hb : 0 ≤ B) (hq : 0 ≤ q)
    (hn : N ≤ q/2+e*(1+q)) (hA : A ≤ W)
    (hc : B-N+p*q ≤ A+3*e+e*(2+B+q+(W+3))+e) :
    B+q ≤ cap W ∧ B-N+p*q ≤ A+multiplier W*e := by
  have h1 := mul_le_mul_of_nonneg_right he' (show 0 ≤ 10+B+2*q+W by positivity)
  have h2 := mul_le_mul_of_nonneg_right hp hq
  have hsize : B+q ≤ cap W := by
    unfold cap
    linarith
  refine ⟨hsize,?_⟩
  unfold multiplier
  linarith only [hc,he,mul_le_mul_of_nonneg_right hsize he]

variable {n : ℕ} {X : Fin n → ℝ} {D E : Bins} {f g : ℝ → ℝ}
  {γ v V J L d w c r s : ℝ}

theorem tally_eq (f : ℝ → ℝ) (γ L d : ℝ) (D : Bins) :
    tally γ f d D = Bias.priceCount f γ L d D + shortCount f γ L d D := by
  unfold tally Bias.priceCount shortCount
  rw [add_comm,← add_div,split_total]

theorem measures (hf : Continuous f) (hv : 0 < v)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, v ≤ f x^γ ∧ f x^γ ≤ V) (hd : 0 < d)
    (hD : FreePartition D) (X : Fin n → ℝ) (hl : 0 < L) :
    0 ≤ tally γ f d D ∧ D.card/d*v ≤ tally γ f d D ∧
    0 ≤ shortCount f γ L d D ∧ 0 ≤ fluctuation γ f X d L D := by
  have hw (e) (he : e ∈ D) : v ≤ powerWeight f γ e := by
    obtain ⟨l,m,r⟩ := hD.proper e he
    obtain ⟨x,hx,h⟩ := Bias.avg_attained hf (e := e) ⟨l,m,r⟩
    change v ≤ Bias.avg f e^γ
    rw [← h]
    exact (hz x ⟨l.trans hx.1.le,hx.2.le.trans r⟩).1
  have hn (e) (he : e ∈ D) := hv.le.trans (hw e he)
  refine ⟨div_nonneg (Finset.sum_nonneg hn) hd.le,?_,
    div_nonneg (Finset.sum_nonneg fun e he => hn e (Finset.mem_filter.mp he).1) hd.le,
    div_nonneg (Finset.sum_nonneg fun e he => mul_nonneg (hn e he) (sq_nonneg _)) (mul_pos hd hl).le⟩
  rw [div_mul_eq_mul_div,← nsmul_eq_mul,← Finset.sum_const]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hw) hd.le

def Certified (M p e : ℝ) (f : ℝ → ℝ) (γ L d : ℝ) (X : Fin n → ℝ) (D : Bins) :=
  Price.NearFit (M^3/12) p e (Bias.priceCount f γ L d D) (shortCount f γ L d D)
    (Bias.scaledBias f γ d D) (fluctuation γ f X d L D)

set_option maxHeartbeats 800000 in
theorem certify (hf : Continuous f) (hv : 0 < v)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, v ≤ f x^γ ∧ f x^γ ≤ V)
    (hJ : 0 ≤ J) (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    (hd : 0 < d) (hl : 0 < L) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (he : 0 ≤ e) (he' : e ≤ 1/32) (hr : r ≤ e) (hs : s ≤ e) (ht : 1/(d*L) ≤ e)
    (hw : 0 ≤ W) (hbench : Price.benchmark (M^3/12) p ≤ W)
    (hopt : M/(12*c^2)+p*(c*M) = Price.benchmark (M^3/12) p)
    (hsc : Expansion f X γ w d L 2 r) (hco : Controls (densLaw f) X w L d V J s)
    (hD : NearMax w 1 (criterion γ (p*L) X) D) (hE : Valid w E)
    (hshort : shorts E (splitAt d L) = ∅)
    (hu : |Bias.priceCount f γ L d E-c*M| ≤ e)
    (hb : |Bias.scaledBias f γ d E-M/(12*c^2)| ≤ e)
    (hnn : ∀ F, FreePartition F → 0 ≤ Bias.scaledBias f γ d F)
    (hlower : ∀ F, FreePartition F → (F.card:ℝ)/d*v ≤ cap W →
      Bias.scaledBias f γ d F ≤ cap W →
      0 < Bias.priceCount f γ L d F ∧
      M^3/(12*(Bias.priceCount f γ L d F)^2)-e ≤ Bias.scaledBias f γ d F) :
    Bias.scaledBias f γ d D + tally γ f d D ≤ cap W ∧
    Certified M p (multiplier W*e) f γ L d X D := by
  obtain ⟨hQ,hcard,hy,_⟩ := measures hf hv hz hd hD.valid.1 X hl
  obtain ⟨hQ',_,_,hn'⟩ := measures hf hv hz hd hE.1 X hl
  have hB := hnn D hD.valid.1
  have hB' := hnn E hE.1
  have htally : tally γ f d E = Bias.priceCount f γ L d E := by
    rw [tally_eq f γ L,shortCount,hshort]
    simp [total]
  rw [← htally] at hu
  have hcost : Bias.scaledBias f γ d E+p*tally γ f d E ≤ Price.benchmark (M^3/12) p+3*e := by
    linarith only [hopt,(abs_le.mp hb).2,mul_le_mul_of_nonneg_left (abs_le.mp hu).2
      (show 0 ≤ p by linarith),mul_le_mul_of_nonneg_right hp' he]
  have hcap : Bias.scaledBias f γ d E + tally γ f d E ≤ W+3 := by
    linarith [mul_le_mul_of_nonneg_right hp hQ']
  have hcmp := hsc.compare hd hl (show p ∈ Icc (0:ℝ) 2 from ⟨by linarith,hp'⟩) hD hE
  have hsize : 0 ≤ sizeTerm γ f d D + sizeTerm γ f d E := by unfold sizeTerm; positivity
  have hcmp' := hcmp.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hr hsize)) ht)
  unfold proxy sizeTerm at hcmp'
  obtain ⟨hz',had⟩ := power_weights hf hD.valid.1 hJ
    (fun x hx => ⟨hv.le.trans (hz _ hx).1,(hz _ hx).2⟩) hj
  have bound (t : ℝ) : fluctuation γ f X d L D ≤
      Price.noiseCap t (Bias.priceCount f γ L d D) (shortCount f γ L d D) + e*(1+tally γ f d D) :=
    (hco D hD.valid _ hz' had t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+tally γ f d D)))
  have hn := bound 1
  simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte] at hn
  have hn₁ := hn.trans (add_le_add (min_le_right _ _) le_rfl)
  rw [← tally_eq] at hn₁
  obtain ⟨hsize',hobj⟩ := absorb hp he he' hw hB hQ hn₁ hbench (by
    linarith only [hcmp',hcost,hn',mul_le_mul_of_nonneg_left hcap he])
  have hmult : e ≤ multiplier W*e := by unfold multiplier cap; nlinarith
  obtain ⟨hpos,hlo⟩ := hlower D hD.valid.1 (by linarith) (by linarith)
  refine ⟨hsize',le_trans he hmult,hpos,hy,?_,?_,?_⟩
  · rw [← div_mul_eq_div_div]; exact (sub_le_sub_left hmult _).trans hlo
  · refine (bound p).trans (add_le_add le_rfl ?_)
    rw [mul_comm (multiplier W)]
    exact mul_le_mul_of_nonneg_left (by unfold multiplier; linarith) he
  rw [← tally_eq]
  exact hobj

end OracleCount.Penalised.Extreme.Fast
