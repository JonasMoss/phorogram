module

public import GridCounts.GridEnergy
public import GridMiddle.RunOccupation
public import GridMiddle.ForceSwing

/-! Two consecutive count increments exclude a probe in the interior.
All bounds below are pathwise, on the single simultaneous swing event. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G Q i j k : ℕ} {X : Fin n → ℝ} {B : Bins} {L R A H δ : ℝ}

private theorem band_drift (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hi : i+Q ≤ G)
    (close : ∀ z ∈ Ioo ((i:ℝ)/G) (((i+Q:ℕ):ℝ)/G), |histogram X B z - density z| ≤ δ)
    (cost : n*δ*(Q/(G:ℝ)) ≤ H) {a : ℝ} (hb : sampleTimes n X ∈ jumpBand n G Q H a i) :
    a*H-H < drift X B (((i+Q:ℕ):ℝ)/G) - drift X B ((i:ℝ)/G) ∧
    drift X B (((i+Q:ℕ):ℝ)/G) - drift X B ((i:ℝ)/G) < a*H+3*H := by
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hl : (0:ℝ) ≤ (i:ℝ)/G := by positivity
  have hr : ((i+Q:ℕ):ℝ)/G ≤ 1 := (div_le_one hg').mpr (by exact_mod_cast hi)
  have hle : (i:ℝ)/G ≤ ((i+Q:ℕ):ℝ)/G := by gcongr; omega
  have hf : Continuous density := by unfold density; fun_prop
  have hI := (restrict_interval (fit.valid.histogram_integrable X) hl hle hr).sub
    (hf.intervalIntegrable _ _)
  have he : |fitError X B ((i:ℝ)/G) (((i+Q:ℕ):ℝ)/G)| ≤ H := by
    have hu := intervalIntegral.integral_mono_on_of_le_Ioo hle hI.abs
      (intervalIntegrable_const (c := δ)) close
    rw [intervalIntegral.integral_const,smul_eq_mul,Nat.cast_add,add_div,add_sub_cancel_left] at hu
    unfold fitError
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    rw [mul_assoc] at cost
    refine (mul_le_mul_of_nonneg_left
      ((intervalIntegral.abs_integral_le_integral_abs hle).trans ?_) (Nat.cast_nonneg n)).trans cost
    simpa only [Nat.cast_add,add_div,mul_comm,mul_assoc] using hu
  have hc (t : ℕ) : (n:ℝ)*leftCDF X ((t:ℝ)/G) = gridCum X G t := by
    rw [leftCDF_gridCum,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [fit.valid.drift_sub X hl hle hr,hc,hc]
  have eq := congrArg (fun a : ℕ => (a:ℝ)) (gridCell_count hx G (Nat.le_add_right i Q))
  rw [Nat.cast_add] at eq
  simp only [jumpBand,mem_ofPred_eq,gridRate] at hb
  constructor <;> linarith only [eq,hb.1,hb.2,(abs_le.mp he).1,(abs_le.mp he).2]

private theorem no_swing (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hi : i+2*Q ≤ G)
    (hl : 0 ≤ L) (hr : R ≤ 1) (kl : IsKnot B L) (kr : IsKnot B R) (gr : OnGrid G R)
    (ha : 0 < A) (hmesh : 2*((n:ℝ)/G) ≤ A^2/(16*n)) (hd : A^2/(16*n) ≤ H)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R, |histogram X B x - histogram X B y| ≤ A/n/128)
    (height : ∀ z ∈ Ico L R, histogram X B z ∈ Icc (0:ℝ) 2)
    (left : L ≤ (i:ℝ)/G-A/n) (right : ((i+2*Q:ℕ):ℝ)/G+A/n ≤ R)
    (close : ∀ z ∈ Ioo ((i:ℝ)/G) (((i+2*Q:ℕ):ℝ)/G), |histogram X B z - density z| ≤ δ)
    (cost : n*δ*(Q/(G:ℝ)) ≤ H) (hs : |drift X B ((i:ℝ)/G)| ≤ 7*H) :
    sampleTimes n X ∉ swing n G Q H i := by
  rintro ⟨h1,h2⟩
  rw [show i+2*Q = i+Q+Q by omega] at right close
  have hA : 0 < A/n := by positivity
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hd
  have m1 : (i:ℝ)/G ≤ ((i+Q:ℕ):ℝ)/G := by gcongr; omega
  have m2 : ((i+Q:ℕ):ℝ)/G ≤ ((i+Q+Q:ℕ):ℝ)/G := by gcongr; omega
  have u := band_drift fit hn hg hx (by omega : i+Q ≤ G)
    (fun z hz => close z ⟨hz.1,hz.2.trans_le m2⟩) cost h1
  have v := band_drift fit hn hg hx (by omega : i+Q+Q ≤ G)
    (fun z hz => close z ⟨m1.trans_lt hz.1,hz.2⟩) cost h2
  have hh := no_upcrossing fit (fun t => (hx t).1.le) hn hg hl hr kl kr gr ha
    (Nat.le_add_right (i+Q) Q) (by omega) (by linarith) right osc
    (fun z hz => (height z ⟨by linarith [hz.1],by linarith [hz.2]⟩).2) hmesh
    (by linarith [u.1,(abs_le.mp hs).1,show 0 < A^2/(16*n) by positivity])
  linarith only [hh,hd,hH,u.2,v.2,(abs_le.mp hs).2]

/-- Count visits in the interior of a run, using its first and last selected
sites. The cutoff is imposed only at selected sites. The final 2Q sites are
reserved for trials that would run past the last selected site. -/
theorem interior_visits (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hh : 1 ≤ H) (force : ForcesSwing X G Q k H)
    (hl : 0 ≤ L) (hr : R ≤ 1) (kl : IsKnot B L) (kr : IsKnot B R) (gr : OnGrid G R)
    (ha : 0 < A) (hmesh : 2*((n:ℝ)/G) ≤ A^2/(16*n)) (hd : A^2/(16*n) ≤ H)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R, |histogram X B x - histogram X B y| ≤ A/n/128)
    (height : ∀ z ∈ Ico L R, histogram X B z ∈ Icc (0:ℝ) 2)
    {width tol v : ℝ} (hv : 0 ≤ v)
    (variation : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R, |histogram X B x - histogram X B y| ≤ v)
    (cost : n*(v+tol+width)*(Q/(G:ℝ)) ≤ H)
    (flat : n*v*width ≤ H) (S : Finset ℕ)
    (span : ∀ i ∈ S, ∀ j ∈ S, (j:ℝ)/G-(i:ℝ)/G ≤ width)
    (sites : ∀ i ∈ S, L ≤ (i:ℝ)/G-A/n ∧ (i:ℝ)/G+A/n ≤ R ∧
      |drift X B ((i:ℝ)/G)| ≤ H ∧ |histogram X B ((i:ℝ)/G) - density ((i:ℝ)/G)| ≤ tol) :
    S.card ≤ (k+1)*(2*Q) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  let i := S.min' hne
  let j := S.max' hne
  have hi : i ∈ S := S.min'_mem hne
  have hj : j ∈ S := S.max'_mem hne
  obtain ⟨hil,_,hid,hic⟩ := sites i hi
  have hjr := (sites j hj).2.1
  have ha' : 0 < A/n := by positivity
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hjg : j ≤ G := by
    have ht : (j:ℝ)/G ≤ 1 := by linarith
    exact_mod_cast (div_le_one hg').mp ht
  have hiL : (i:ℝ)/G ∈ Ico L R := ⟨by linarith,by linarith [(sites i hi).2.1]⟩
  let c := histogram X B ((i:ℝ)/G)
  have hc : c ∈ Icc (0:ℝ) 2 := height _ hiL
  let b := ⌊(n:ℝ)*c⌋₊
  have hb : b ≤ 2*n := by
    have h : (b:ℝ) ≤ 2*n := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hc.1)).trans
      (by linarith [mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg (α := ℝ) n)])
    exact_mod_cast h
  let F := gridLine G i (gridCum X G i) b
  have err (t : ℕ) (hit : i ≤ t) (htj : t ≤ j) :
      |(gridCum X G t:ℝ) - F t - drift X B ((t:ℝ)/G)| ≤ 3*H := by
    have h1 : (t:ℝ)/G ≤ (j:ℝ)/G := by gcongr
    refine line_error (δ := v) fit hn hg hh hit (htj.trans hjg) hid hc.1 ?_ ?_
    · intro z hz
      exact variation z ⟨hiL.1.trans hz.1.le,by linarith [hz.2]⟩ _ hiL
    · exact (mul_le_mul_of_nonneg_left ((sub_le_sub_right h1 _).trans (span i hi j hj))
        (by positivity)).trans flat
  rw [Nat.succ_mul,← Finset.card_filter_add_card_filter_not (s := S) (fun t => t+2*Q ≤ j)]
  refine Nat.add_le_add ?_ ?_
  · by_cases hlen : i+2*Q ≤ j
    · have no (t) (ht : t ∈ Finset.Icc i (j-2*Q))
          (hline : |(gridCum X G t:ℝ) - F t| ≤ 4*H) :
          sampleTimes n X ∉ swing n G Q H t := by
        obtain ⟨hit,htj⟩ := Finset.mem_Icc.mp ht
        have h1 : (i:ℝ)/G ≤ (t:ℝ)/G := by gcongr
        have h2 : ((t+2*Q:ℕ):ℝ)/G ≤ (j:ℝ)/G := by gcongr; omega
        have herr := err t hit (by omega)
        refine no_swing fit hn hg hx (by omega) hl hr kl kr gr ha hmesh hd osc height
          (by linarith) (by linarith) ?_ cost ?_
        · intro z hz
          have hz' : z ∈ Ico L R := ⟨by linarith [hz.1],by linarith [hz.2]⟩
          have hv := variation z hz' _ hiL
          have hw := span i hi j hj
          unfold density at hic ⊢
          apply abs_le.mpr
          constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hic).1,
            (abs_le.mp hic).2,hz.1,hz.2]
        · apply abs_le.mpr
          constructor <;> linarith only [(abs_le.mp herr).1,(abs_le.mp herr).2,
            (abs_le.mp hline).1,(abs_le.mp hline).2]
      refine le_trans (Finset.card_le_card ?_) (force i (j-2*Q) (by omega) (by omega)
        _ (gridCum_le X G i) b hb no)
      intro t ht
      obtain ⟨ht,htj⟩ := Finset.mem_filter.mp ht
      have hit : i ≤ t := S.min'_le _ ht
      have herr := err t hit (by omega)
      have hd' := (sites t ht).2.2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hit,by omega⟩,?_⟩
      change |(gridCum X G t:ℝ) - F t| ≤ 4*H
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp herr).1,(abs_le.mp herr).2,
        (abs_le.mp hd').1,(abs_le.mp hd').2]
    · have hem : (S.filter fun t => t+2*Q ≤ j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t ht
        have : i ≤ t := S.min'_le _ ht
        omega
      simp [hem]
  · refine le_trans (Finset.card_le_card (t := Finset.Ico (j+1-2*Q) (j+1)) ?_) ?_
    · intro t ht
      obtain ⟨ht,htj⟩ := Finset.mem_filter.mp ht
      have : t ≤ j := S.le_max' _ ht
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · rw [Nat.card_Ico]; omega

end OracleCount.GridMiddle
