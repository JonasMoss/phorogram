module
public import Penalised.FastMarkedMean
import Mathlib.Tactic

/-! Transfer a local comparison to expectation, with an additive o(1/L) error. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedTransfer
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate MarkedMean
open scoped Classical

variable {n : ℕ} {f v g : ℝ → ℝ} {I J : Set ℝ}
    {b U T w h L α z γ ε : ℝ}

/-- On the complement of the failed tiles every short bin has a small
error. This condition is uniform over all one-unit near maximizers. -/
def Cover (f v : ℝ → ℝ) (n : ℕ) (I J : Set ℝ) (w h L α z T γ ε m : ℝ) : Prop :=
  ∃ (S : Finset ℤ) (a c : ℤ → ℝ) (F : ℤ → Set (Fin n → ℝ)),
    ShapeSparse.Tiles f S a c h L 1 T ∧
    (∑ i ∈ S, (data f n).real (F i)) ≤ m ∧
    ∀ X D, NearMax w 1 (criterion α z X) D → ∀ e ∈ bins D (h/L^6) I,
      e ∉ ShapePacking.meeting D (RawSparse.failed S F X) a c →
        |MarkedSum.delta γ f v X L J e| ≤ ε

def factor (b U T γ : ℝ) := (1+U^γ)*RawSparse.factor b 1 T

private theorem exceptional {H M C : ℝ} {k : ℕ}
    (hn : 1 ≤ (n:ℝ)) (hh : 0 ≤ H) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    ((n:ℝ)*(H*(n:ℝ)^k)+n*M)*(C/(n:ℝ)^(k+2)) ≤ (H+M)*C := by
  have hp := zero_lt_one.trans_le hn
  have h₂ : 1 ≤ (n:ℝ)^k := one_le_pow₀ hn
  calc
    _ = (H+M/(n:ℝ)^k)*C/n := by field_simp; ring
    _ ≤ (H+M)*C := by
      refine (div_le_self (by positivity) hn).trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (div_le_self hm h₂)) hc

variable {N : ℕ → ℕ} {V Y W Z m : ℕ → ℝ}

theorem transfer (reg : Regime atTop N V Y W) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (ha : 0 ≤ α) (hz : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hj : J ⊆ I)
    (hmeas : Measurable v) (hv : ∀ x ∈ I, |v x| ≤ U^γ) (he : 0 ≤ ε)
    (hm : Tendsto (fun i => Y i*V i*m i) atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, Cover f v (N i) I J (W i) (Y i) (V i) α (Z i) T γ ε (m i))
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (Z i) X) (fit i X)) :
    ∃ r : ℕ → ℝ, Tendsto (fun i => V i*r i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, |expected γ f (data f (N i)) (fit i) (Y i) (V i) J -
        Y i*countMean (data f (N i)) (fit i) (Y i) (V i) I v| ≤
          spread γ f (data f (N i)) (fit i) (Y i) (V i) I J v ∧
        spread γ f (data f (N i)) (fit i) (Y i) (V i) I J v ≤
        ε*(Y i*countMean (data f (N i)) (fit i) (Y i) (V i) I (fun _ => 1)) + r i := by
  obtain ⟨H,hH,k,hpoly⟩ := MarkedCrude.polynomial reg P.dens P.positive hg
  obtain ⟨C,hC,hsparse⟩ := ShapeSparse.uniform reg P.dens P.slopes P.pos P.ordered
    ha 1 T zero_le_one (k+2) 5 ℤ
  let M := U^γ
  let K := factor b U T γ
  have hM : 0 ≤ M := rpow_nonneg (P.pos.trans_le P.ordered).le _
  have hK : 0 ≤ K := mul_nonneg (add_nonneg zero_le_one hM)
    (ShapeAbsorb.K_pos (ShapeSparse.budget_ge P.pos zero_le_one T)).le
  let r := fun i => Y i*(K*(m i+C/(Y i*V i^6)/V i)+(H+M)*C)
  refine ⟨r,?_,?_⟩
  · have hr : Tendsto (fun i => C/V i^6) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp reg.level)
    have ht := ((hm.add hr).const_mul K).add ((RawRate.hL_zero reg).mul_const ((H+M)*C))
    simp only [add_zero,mul_zero,zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [reg.pos,reg.level.eventually (eventually_gt_atTop 0)] with i hh hl
    unfold r
    field_simp
  have := P.dens.prob
  filter_upwards [hsparse,hpoly,hc,obs,hfit,reg.pos,reg.pos_w,
    reg.level.eventually (eventually_ge_atTop 1),reg.size.eventually (eventually_ge_atTop 1),
    ShapeHeight.eventually_size reg P.pos 0,ShapeSpacing.price reg.level hz,
    MarkedCell.uniform reg P hg (ShapeHeight.coeff b U (k+2)) zero_lt_one]
    with i hs hp hcov ho hfit' hh hw hl hn hnw hz' ha'
  obtain ⟨E,hE,hP,R,hr,hi,hG,hgood⟩ := hs
  obtain ⟨S,a,c,F,htiles,hF,hlocal⟩ := hcov
  have hN : 1 ≤ (N i:ℝ) := by exact_mod_cast hn
  have hL := zero_lt_one.trans_le hl
  have hcmp := MarkedMean.compare (fit := fit i) (γ := γ) (v := v) (J := J) (ε := ε) (K := K)
    (E := E) (R := R) (S := S) (F := F) P.dens.cont hg hI hJ hmeas
    hM hv ho (hfit'.mono fun _ h => h.valid) hh hl hw hnw.1
    (fun X D => hp X D _ _) hE hi hr hK he ?_
  refine ⟨hcmp.1,hcmp.2.trans ?_⟩
  rotate_left
  · filter_upwards [hfit',hgood] with X hd hx he'
    have hsub : RawSparse.failed S F X ⊆ S := fun _ h => (RawSparse.mem_failed.mp h).1
    have htile := (hx he').2 hz' hd (RawSparse.restrict_tiles htiles hsub)
    rw [show K = (1+U^γ)*RawSparse.factor b 1 T from rfl, mul_assoc (1+U^γ)]
    exact MarkedSum.compare P hg hL he hd.valid hj hv (ha' X (hx he').1)
      htile (hlocal X _ hd)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add hF
      (div_le_div_of_nonneg_right hG hL.le)) hK
  exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans (exceptional hN hH.le hM hC.le)

end OracleCount.Penalised.Extreme.Fast.MarkedTransfer
