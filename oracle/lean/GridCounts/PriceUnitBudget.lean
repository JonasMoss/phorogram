module
public import GridCounts.PriceUnitMax
public import GridCounts.RatioFee
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # One empirical count bound for every pair of endpoints

For oracle/notes/ratio-one-general.md §3, (3.2). Localize the
coupling error to any subinterval. Lowering the price by one natural
unit compares each count with a sample count on that subinterval.
The latter is bounded by the maximum on the entire window.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open GeneralPilot

variable {n k : ℕ} {a l r T G D β β₀ H u ω A B ρ : ℝ}
  {M N g q : ℝ → ℝ} {X : Fin n → ℝ} {x : ℕ → ℝ}

theorem MassClose.unit_restrict (h : MassClose 0 (T*(B-A)) ρ
    (stepMass T A M) (stepMass T A N)) (ht : 0 < T) (hl : A ≤ l) (hr : r ≤ B) :
    MassClose 0 (T*(r-l)) ρ (stepMass T l M) (stepMass T l N) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun t h₀ => ?_⟩
  have he : A + (T*(l-A)+t)/T = l + t/T := by
    rw [add_div,mul_div_cancel_left₀ _ ht.ne']
    ring
  have hs := hc (T*(l-A)+t) ⟨add_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hl)) h₀.1,by
    linarith only [h₀.2,mul_le_mul_of_nonneg_left hr ht.le]⟩
  simpa only [stepMass,he] using hs

theorem StepControl.unit_budget
    (h : StepControl n T G (x 0) (x k) (β₀+1) H u ω (leftCDF X) N g q)
    (hn : 0 < n) (ht : 0 < T) (hL : 1 ≤ G/T) (hH : 0 ≤ H) (hu : 0 ≤ u) (ho : 0 ≤ ω)
    (hsmall : H*(G/T)*stepRate (G/T) 1 u ω ≤ 1/2) (hk : 0 < k)
    (hg : BoundedSlope A B D g)
    (he : EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites a (1/G)))
    (hb : |β| ≤ β₀)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) x k)
    (hl : A ≤ x 0) (hr : x k ≤ B) :
    (k:ℝ)/(G/T)^((1:ℝ)/5) ≤ 3*stepBudget n T G a A B D β₀ X := by
  have hG := ht.trans_le ((one_le_div ht).mp hL)
  obtain ⟨y,j,hyl,hyr,hy⟩ := lattice_best_path
    (histogramFee (leftCDF X) g (samplePrice n T G (β-1))) (one_div_pos.mpr hG)
    (hx.mem 0 hk.le) (hx.mem _ le_rfl) (hx.mono hk le_rfl)
  have hα : |β-1| ≤ β₀+1 := (abs_sub _ _).trans (by rw [abs_one]; gcongr)
  have hfit : VisitFit X T G a A B D (β₀+1) y j := by
    refine ⟨g,β-1,hg,hα,hy.recost ?_⟩
    intro v hv w hw _
    rw [histogramFee,histogramFee,he hv,he hw]
  have hs : y '' Iic j ⊆ Icc A B := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(hl.trans hyl.ge).trans (hy.ordered (Nat.zero_le _) hi),
      (hy.ordered hi le_rfl).trans (hyr.le.trans hr)⟩
  have hm : StrictMonoOn y (Iic j) := fun _ _ _ hj hij => hy.mono hij hj
  have hmax := hfit.le_visitMax hG
  rw [inter_eq_self_of_subset_left hs,hm.injOn.ncard_image,ncard_Iic_nat] at hmax
  have hc := h.count hn hL hH hu ho hsmall hb hy hx hyl hyr rfl rfl
  refine (le_add_of_nonneg_left zero_le_one).trans (hc.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  unfold stepCount stepBudget
  exact add_le_add_right
    (div_le_div_of_nonneg_right ((Nat.cast_le.mpr (Nat.le_succ j)).trans hmax) (by positivity)) _

theorem BestPath.unit_physical {f : ℝ → ℝ} {m : ℕ} {z R c : ℝ}
    {t : Fin (m+1) → Icc l r} (hf : H1Density f) (hn : T^3 = (n:ℝ))
    (hw : WindowGrid T (G/T) z R t) (Z : WindowPath l r)
    (hx : BestPath (latticeSites 0 (1/(G/T))) (fee (readGrid (G/T)
      (driftPath f T z 1 t Z)) id (β*(G/T)^(-(6:ℝ)/5))) x k)
    (hl : 0 ≤ x 0) (hr : x k ≤ (m:ℝ)/(G/T)) :
    BestPath (latticeSites l (1/G)) (histogramFee
      (fun v => stepGaussian f T Z v + c*v) (stepLine (fun v => f v+c) z 1)
      (samplePrice n T G β)) (fun i => l+x i/T) k := by
  have ht := hw.time
  have hc := hw.centred hf Z 1 c
  have hb : x k ≤ T*(r-l) := hr.trans_eq hw.width.symm
  have hs : latticeSites 0 (1/(G/T)) ∩ Icc (x 0) (x k) ⊆
      latticeSites 0 (1/(G/T)) ∩ Icc 0 (T*(r-l)) :=
    inter_subset_inter_right _ (Icc_subset_Icc hl hb)
  have hq : stepTarget T l (stepLine (fun v => f v+c) z 1) =
      fun v => stepTarget T l (stepLine f z 1) v + T*c := by
    funext v
    unfold stepTarget stepLine
    ring
  have he (v : ℝ) : stepTarget T l (stepLine f z 1) v + T*c =
      (T*(f z + (l-z)) + T*c) + id v := by
    unfold stepTarget stepLine
    simp only [id_eq]
    field_simp
    ring
  have hsite : ((fun v => l+v/T) ⁻¹' latticeSites l (1/G)) = latticeSites 0 (1/(G/T)) := by
    ext v
    simp only [mem_preimage,latticeSites,mem_range,zero_add,add_right_inj]
    refine exists_congr fun i => ?_
    field_simp
  have hp : T^3 * samplePrice n T G β = β*(G/T)^(-(6:ℝ)/5) := by
    rw [samplePrice,← hn,mul_div_cancel₀ _ (by positivity : T^3 ≠ 0)]
  apply BestPath.step_unscale ht
  rw [hsite,hp,hq]
  exact hx.histogram_of_centred rfl rfl
    (fun a ha b hb hab => hc a (hs ha) b (hs hb) hab) continuous_id he

end OracleCount.GridCone
