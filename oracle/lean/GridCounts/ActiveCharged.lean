module

public import GridCounts.ActiveCells

/-! Every active grid point is a charged point of its bin, unless it is within
Q of an end or the middle of the bin, or the fit is steep there. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {g : ℕ → ℕ}

/-- Inside one bin the integral of the histogram over q cells. -/
theorem GridSeq.fitError_bin (s : GridSeq B G m g) (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n)
    {i : ℕ} (hi : i < m) {e q : ℕ} (h1 : g i ≤ e) (h2 : e+q ≤ g (i+1)) :
    fitError X B ((e:ℝ)/G) (((e+q:ℕ):ℝ)/G) =
      ((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)*q - gridRate n G e (e+q) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt := s.lt i hi
  have hq : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast hlt)
  have hf : Continuous density := by unfold density; fun_prop
  have hle : (e:ℝ)/G ≤ ((e+q:ℕ):ℝ)/G := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right e q) hG'.le
  have hae : ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), histogram X B z =
      ∫ _ in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), sampleHeight X ((g i:ℝ)/G) ((g (i+1):ℝ)/G) := by
    rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    exact h.histogram_eq X (s.mem i hi) ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h1) hG'.le).trans hz.1,
      hz.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast h2) hG'.le)⟩
  have hint : IntervalIntegrable (histogram X B) volume ((e:ℝ)/G) (((e+q:ℕ):ℝ)/G) := by
    refine restrict_interval (h.histogram_integrable X) (by positivity) hle ((div_le_one hG').mpr ?_)
    have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
    rw [s.last] at this
    exact_mod_cast h2.trans this
  unfold fitError gridRate
  rw [intervalIntegral.integral_sub hint (hf.intervalIntegrable _ _),hae,intervalIntegral.integral_const,
    integral_density,smul_eq_mul,sampleHeight,grid_mass X hlt.le,Nat.cast_sub (gridCum_mono X G hlt.le),
    Nat.cast_sub hlt.le]
  push_cast
  field_simp
  ring

theorem GridSeq.drift_bin (s : GridSeq B G m g) (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) {i : ℕ} (hi : i < m) {e : ℕ} (h1 : g i ≤ e) (h2 : e ≤ g (i+1)) :
    drift X B ((e:ℝ)/G) = (gridCum X G e:ℝ) - gridCum X G (g i) -
      ((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)*((e:ℝ)-g i) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt := s.lt i hi
  have hq : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast hlt)
  unfold drift
  rw [h.integral_eq_fittedCDF (fun j => (hX j).1.le) (s.mem i hi)
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) hG'.le,div_le_div_of_nonneg_right (by exact_mod_cast h2) hG'.le⟩,
    fittedCDF,sampleHeight,grid_mass X hlt.le,leftCDF_gridCum,leftCDF_gridCum,Nat.cast_sub (gridCum_mono X G hlt.le),
    Nat.cast_sub hlt.le]
  field_simp
  ring

theorem GridSeq.active_le (s : GridSeq B G m g) (h : PartitionOn allowed B) {d : WalkData} (hd : d.Good)
    (hdn : d.n = n) (hdG : d.G = G) (hda : d.a = √((n:ℝ)/G)*√(d.Q:ℝ)) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    ((activeCells X B G d.a).card:ℝ) ≤ totalCharged d X G m g true + totalCharged d X G m g false +
      8*d.Q*m + 2*(d.Q*(n*totalLoss X B)) := by
  have hG : 0 < G := hdG ▸ hd.gpos
  have hn : 0 < n := hdn ▸ hd.npos
  have hQ := hd.qpos
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let St := steepStarts X B G d.Q d.a
  have hSt : (St.card:ℝ) ≤ d.Q*(n*totalLoss X B) := by
    unfold St; rw [hda]; exact h.steep_le hG hn hQ
  let v (i : ℕ) : ℝ := ((gridCum X G (g (i+1)) - gridCum X G (g i) : ℕ):ℝ)/((g (i+1)-g i:ℕ):ℝ)
  let C (dir : Bool) (i : ℕ) : Finset ℕ := ((Finset.range (g (i+1)-g i+1)).filter fun y => d.Q ≤ y ∧
      2*(y+d.Q) ≤ g (i+1)-g i ∧ Charged d.n d.G d.Q d.a dir (if dir then g i else g (i+1)) (v i) y
        (countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 y) (sampleTimes n X)))
  let W (i : ℕ) : Finset ℕ := (Finset.range d.Q).image (fun t => g i+t) ∪
    (Finset.range d.Q).image (fun t => g (i+1)-1-t) ∪
    (Finset.range (2*d.Q+2)).image (fun t => g i+(g (i+1)-g i)/2-d.Q+t)
  let U : Finset ℕ := (Finset.range m).biUnion fun i => (C true i).image (fun y => g i+y) ∪
    (C false i).image (fun y => g (i+1)-y) ∪ W i
  have hW (i) : (W i).card ≤ 6*d.Q := by
    unfold W
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_union_le ((Finset.range d.Q).image (fun t => g i+t))
      ((Finset.range d.Q).image (fun t => g (i+1)-1-t))
    have h2 := (Finset.card_image_le (s := Finset.range d.Q) (f := fun t => g i+t))
    have h3 := (Finset.card_image_le (s := Finset.range d.Q) (f := fun t => g (i+1)-1-t))
    have h4 := (Finset.card_image_le (s := Finset.range (2*d.Q+2)) (f := fun t => g i+(g (i+1)-g i)/2-d.Q+t))
    rw [Finset.card_range] at h2 h3 h4
    omega
  have hsub : activeCells X B G d.a ⊆ U ∪ (St ∪ St.image fun e => e+d.Q) := by
    intro e he
    obtain ⟨he1,he2⟩ := Finset.mem_filter.mp he
    have heG := Finset.mem_range.mp he1
    by_contra hnot
    obtain ⟨hnU,hnS⟩ := not_or.mp (fun hh => hnot (Finset.mem_union.mpr hh))
    obtain ⟨hnS1,hnS2⟩ := not_or.mp (fun hh => hnS (Finset.mem_union.mpr hh))
    obtain ⟨b,hb,heb⟩ := h.covers ((e:ℝ)/G) ⟨by positivity,(div_lt_one hG').mpr (by exact_mod_cast heG)⟩
    obtain ⟨i,hi,rfl⟩ := s.all b hb
    have h1 : g i ≤ e := by
      have := (div_le_div_iff_of_pos_right hG').mp heb.1
      exact_mod_cast this
    have h2 : e < g (i+1) := by
      have := (div_lt_div_iff_of_pos_right hG').mp heb.2
      exact_mod_cast this
    have hgG : g (i+1) ≤ G := by
      have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
      rwa [s.last] at this
    have hlt := s.lt i hi
    have hnP : e ∉ (C true i).image (fun y => g i+y) ∪ (C false i).image (fun y => g (i+1)-y) ∪ W i := fun hh =>
      hnU (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hh⟩)
    obtain ⟨hnC,hnW⟩ := not_or.mp (fun hh => hnP (Finset.mem_union.mpr hh))
    obtain ⟨hnC1,hnC2⟩ := not_or.mp (fun hh => hnC (Finset.mem_union.mpr hh))
    obtain ⟨hnW12,hnW3⟩ := not_or.mp (fun hh => hnW (Finset.mem_union.mpr hh))
    obtain ⟨hnW1,hnW2⟩ := not_or.mp (fun hh => hnW12 (Finset.mem_union.mpr hh))
    have k1 : g i+d.Q ≤ e := by
      by_contra hc
      exact hnW1 (Finset.mem_image.mpr ⟨e-g i,Finset.mem_range.mpr (by omega),by omega⟩)
    have k2 : e+d.Q < g (i+1) := by
      by_contra hc
      exact hnW2 (Finset.mem_image.mpr ⟨g (i+1)-1-e,Finset.mem_range.mpr (by omega),by omega⟩)
    have k3 : e < g i+(g (i+1)-g i)/2-d.Q ∨ g i+(g (i+1)-g i)/2-d.Q+(2*d.Q+2) ≤ e := by
      by_contra! hc
      exact hnW3 (Finset.mem_image.mpr ⟨e-(g i+(g (i+1)-g i)/2-d.Q),Finset.mem_range.mpr (by omega),by omega⟩)
    have hdrift := s.drift_bin h hG hn hX hi h1 h2.le
    have hqpos : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast hlt)
    have hvq : v i*((g (i+1):ℝ)-g i) = (gridCum X G (g (i+1)):ℝ)-gridCum X G (g i) := by
      unfold v
      rw [Nat.cast_sub (gridCum_mono X G hlt.le),Nat.cast_sub hlt.le]
      field_simp
    have hbr (dir : Bool) {y : ℕ} (hy : y ≤ g (i+1)-g i) (hey : (if dir then g i+y else g (i+1)-y) = e) :
        |bridge dir (v i) y (countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 y) (sampleTimes n X))| ≤ d.a := by
      have hb := bridge_eq (G := G) hX dir hlt hy
      simp only [hey] at hb
      rw [hdG]
      have e1 : bridge dir (v i) y (countIn (stepCell G dir (if dir then g i else g (i+1)) 0 y) (sampleTimes n X)) =
          -drift X B ((e:ℝ)/G) := by
        apply mul_right_cancel₀ hqpos.ne'
        refine hb.trans ?_
        rw [hdrift]
        change _ = -((gridCum X G e:ℝ) - gridCum X G (g i) - v i*((e:ℝ)-g i))*((g (i+1):ℝ)-g i)
        have : v i*((e:ℝ)-g i)*((g (i+1):ℝ)-g i) =
          ((gridCum X G (g (i+1)):ℝ)-gridCum X G (g i))*((e:ℝ)-g i) := by rw [← hvq]; ring
        linarith
      rw [e1,abs_neg]; exact he2
    rcases k3 with k3|k3
    · refine hnC1 (Finset.mem_image.mpr ⟨e-g i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,by omega,
        hbr true (by omega) (by simp only [ite_true]; omega),?_⟩,by omega⟩)
      have hs : ¬ d.a < |fitError X B ((e:ℝ)/G) (((e+d.Q:ℕ):ℝ)/G)| := fun hc =>
        hnS1 (Finset.mem_filter.mpr ⟨he1,by omega,hc⟩)
      rw [s.fitError_bin h hG hn hi h1 k2.le] at hs
      have e2 : stepRate d.n d.G true (g i) (e-g i) (e-g i+d.Q) = gridRate n G e (e+d.Q) := by
        rw [hdn,hdG]
        change gridRate n G (g i+(e-g i)) (g i+(e-g i+d.Q)) = _
        rw [show g i+(e-g i) = e by omega,show g i+(e-g i+d.Q) = e+d.Q by omega]
      simp only [ite_true]
      rw [e2]
      exact not_lt.mp hs
    · refine hnC2 (Finset.mem_image.mpr ⟨g (i+1)-e,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,by omega,
        hbr false (by omega) (by simp only [Bool.false_eq_true,ite_false]; omega),?_⟩,by omega⟩)
      have hs : ¬ d.a < |fitError X B (((e-d.Q:ℕ):ℝ)/G) (((e-d.Q+d.Q:ℕ):ℝ)/G)| := fun hc =>
        hnS2 (Finset.mem_image.mpr ⟨e-d.Q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hc⟩,by omega⟩)
      rw [s.fitError_bin h hG hn hi (by omega) (by omega)] at hs
      have e2 : stepRate d.n d.G false (g (i+1)) (g (i+1)-e) (g (i+1)-e+d.Q) = gridRate n G (e-d.Q) (e-d.Q+d.Q) := by
        rw [hdn,hdG]
        change gridRate n G (g (i+1)-(g (i+1)-e+d.Q)) (g (i+1)-(g (i+1)-e)) = _
        rw [show g (i+1)-(g (i+1)-e+d.Q) = e-d.Q by omega,show g (i+1)-(g (i+1)-e) = e-d.Q+d.Q by omega]
      simp only [Bool.false_eq_true,ite_false]
      rw [e2]
      exact not_lt.mp hs
  have hUc : U.card ≤ totalCharged d X G m g true + totalCharged d X G m g false + 6*d.Q*m := by
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ i ∈ Finset.range m, ((C true i).card + (C false i).card + 6*d.Q) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
            (add_le_add Finset.card_image_le Finset.card_image_le)) (hW i))
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
        rw [mul_comm m]
        rfl
  have hfin : (activeCells X B G d.a).card ≤ U.card + (St.card + St.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add_right
      ((Finset.card_union_le _ _).trans (add_le_add_right Finset.card_image_le _)) _))
  have h1 : ((activeCells X B G d.a).card:ℝ) ≤ totalCharged d X G m g true + totalCharged d X G m g false +
      6*d.Q*m + (St.card+St.card) := by exact_mod_cast hfin.trans (Nat.add_le_add_right hUc _)
  have h2 : (0:ℝ) ≤ d.Q*m := by positivity
  linarith

end OracleCount
