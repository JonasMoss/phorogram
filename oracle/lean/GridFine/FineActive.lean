module

public import GridFine.FineCharged
public import GridCounts.ActiveCharged

/-! From observations with small drift to charged grid points when a cell has
fewer observations than a window has cells. Only bins of admissible height are
used. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

variable {n G m Q : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {g : ℕ → ℕ} {K : ℕ → ℝ}

/-- Grid points with drift at most a that lie in a bin of admissible height. -/
def okActive (X : Fin n → ℝ) (B : Bins) (G m : ℕ) (g : ℕ → ℕ) (ok : ℝ → Prop) (a : ℝ) :
    Finset ℕ :=
  (Finset.range G).filter fun e => |drift X B ((e:ℝ)/G)| ≤ a ∧
    ∃ i < m, g i ≤ e ∧ e < g (i+1) ∧ ok (binHeight X G g i)

/-- From observations with small drift to active grid points in admissible bins.
A cell holds at most 2n/G + K observations. Cells with a large K or a large
fitting error are few. -/
theorem fine_cells {ok : ℝ → Prop} (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n)
    (hQ : 0 < Q)
    (hX : CellBound X G K) (hK : ∀ e, 0 ≤ K e) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hQs : (n:ℝ)/G ≤ Q) (s : GridSeq B G m g) (P : Fin n → Prop)
    (hok : ∀ i, P i → ∀ j < m, X i ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G) → ok (binHeight X G g j)) :
    ((Finset.univ.filter fun i : Fin n => P i ∧
      |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ) ≤
      2*((n:ℝ)/G)*(64*(n*totalLoss X B)/Q +
        (okActive X B G m g ok (√((n:ℝ)/G)*√(Q:ℝ))).card) + 257*∑ e ∈ Finset.range G, K e := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  set σ := √((n:ℝ)/G) with hs
  have hs0 : 0 < σ := by positivity
  have hss : (n:ℝ)/G = σ^2 := (sq_sqrt (by positivity)).symm
  set r := √(Q:ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hrr : (Q:ℝ) = r^2 := (sq_sqrt (by positivity)).symm
  have hsQ : σ^2 ≤ Q := by rw [← hss]; exact hQs
  let c (i : Fin n) : ℕ := ⌊X i*G⌋₊
  have hc (i) : c i < G ∧ (c i:ℝ)/G ≤ X i ∧ X i < ((c i:ℝ)+1)/G := by
    have h0 : 0 ≤ X i*G := mul_nonneg (hx i).1.le hG'.le
    refine ⟨(Nat.floor_lt h0).mpr (by nlinarith [(hx i).2]),(div_le_iff₀ hG').mpr (Nat.floor_le h0),
      (lt_div_iff₀ hG').mpr (Nat.lt_floor_add_one _)⟩
  let S := Finset.univ.filter fun i : Fin n => P i ∧ |drift X B (X i)| ≤ σ*r/4
  let N (e : ℕ) := (S.filter fun i => c i = e).card
  have hN (e : ℕ) : (N e:ℝ) ≤ (gridCum X G (e+1):ℝ) - gridCum X G e := by
    have h1 : N e + gridCum X G e ≤ gridCum X G (e+1) := by
      unfold N gridCum
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
        · intro i hi
          have h2 := (Finset.mem_filter.mp hi).2
          have h3 := (hc i).2.2
          rw [h2] at h3
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by push_cast; exact h3⟩
        · intro i hi
          have h2 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2.trans
            (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self e) hG')⟩
      · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
        have h2 := (Finset.mem_filter.mp hi).2
        have h3 := (hc i).2.1
        rw [h2] at h3
        exact absurd (Finset.mem_filter.mp hi').2 h3.not_gt
    have : ((N e:ℝ) + gridCum X G e) ≤ gridCum X G (e+1) := by exact_mod_cast h1
    linarith
  have hE0 (e : ℕ) : 0 ≤ cellError X B G e := cellError_nonneg hG e
  let A (e : ℕ) : Prop := |drift X B ((e:ℝ)/G)| ≤ σ*r ∧
    ∃ i < m, g i ≤ e ∧ e < g (i+1) ∧ ok (binHeight X G g i)
  have hcell (e : ℕ) (he : e ∈ Finset.range G) : (N e:ℝ) ≤
      2*σ^2*(64*(n*cellError X B G e)/Q + (if A e then 1 else 0)) + 257*K e := by
    have he' := Finset.mem_range.mp he
    have h1 := (hN e).trans (cell_count_le hX hK hn he')
    rw [hss,sqrt_sq hs0.le] at h1
    have hKe := hK e
    have hEe : 0 ≤ (n:ℝ)*cellError X B G e := mul_nonneg hn'.le (hE0 e)
    have t2 : 0 ≤ 64*(n*cellError X B G e)/Q := by positivity
    have t3 : (0:ℝ) ≤ (if A e then 1 else 0) := by split <;> norm_num
    have hk2 := sq_sqrt (show 0 ≤ 2*K e by positivity)
    have hk0 := sqrt_nonneg (2*K e)
    have hN2 : (N e:ℝ) ≤ 2*σ^2 + K e := by
      nlinarith [sq_nonneg (√(2*K e)-σ)]
    have t4 : 0 ≤ 2*σ^2*(64*(n*cellError X B G e)/Q + (if A e then 1 else 0)) := by positivity
    rcases le_or_gt (K e) (Q/128) with hk|hk
    · rcases le_or_gt ((n:ℝ)*cellError X B G e) (Q/64) with hq|hq
      · rcases Nat.eq_zero_or_pos (N e) with h0|h0
        · rw [h0]; push_cast; positivity
        obtain ⟨i,hi⟩ := Finset.card_pos.mp h0
        obtain ⟨hiS,hie⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiP,hid⟩ := (Finset.mem_filter.mp hiS).2
        obtain ⟨_,hi1,hi2⟩ := hc i
        rw [hie] at hi1 hi2
        have hsub := h.drift_sub X (by positivity) hi1 (hx i).2.le
        have hloc : |(n:ℝ)*leftCDF X (X i) - n*cdf (X i) -
            (n*leftCDF X ((e:ℝ)/G) - n*cdf ((e:ℝ)/G))| ≤ σ*r/8 := by
          have h4 : (n:ℝ)*leftCDF X ((e:ℝ)/G) = gridCum X G e := by
            rw [leftCDF_gridCum X G e]; field_simp
          rw [h4]
          rcases hi1.eq_or_lt with h5|h5
          · rw [← h5,h4,sub_self,abs_zero]; positivity
          · have h6 := hX e he' (X i) ⟨h5,hi2.le⟩
            apply abs_le_of_sq_le_sq _ (by positivity)
            refine h6.trans ?_
            rw [hss,div_pow,mul_pow,← hrr]
            nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
        have hfit : |fitError X B ((e:ℝ)/G) (X i)| ≤ σ*r/8 := by
          have h4 := h.fitError_sq (X := X) hG (q := 1) (by omega : e+1 ≤ G) le_rfl hi1
              (by push_cast; exact hi2.le)
          apply abs_le_of_sq_le_sq _ (by positivity)
          refine h4.trans ?_
          rw [hss,div_pow,mul_pow,← hrr]
          simp only [Nat.cast_one,mul_one,Finset.sum_range_one,Nat.add_zero]
          nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg σ)]
        have hact : |drift X B ((e:ℝ)/G)| ≤ σ*r := by
          have a1 := abs_le.mp hid
          have a2 := abs_le.mp hloc
          have a3 := abs_le.mp hfit
          have : 0 < σ*r := by positivity
          exact abs_le.mpr ⟨by linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2],
              by linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]⟩
        have hA : A e := by
          obtain ⟨b,hb,hib⟩ := h.covers (X i) (Ioo_subset_Ico_self (hx i))
          obtain ⟨j,hj,rfl⟩ := s.all b hb
          refine ⟨hact,j,hj,?_,?_,hok i hiP j hj hib⟩
          · have h4 := (div_le_iff₀ hG').mp hib.1
            rw [← hie]
            exact Nat.le_floor h4
          · have h4 := hi1.trans_lt hib.2
            rw [div_lt_div_iff_of_pos_right hG'] at h4
            exact_mod_cast h4
        rw [ite_eq_left hA]
        nlinarith [mul_nonneg (sq_nonneg σ) t2]
      · have h4 : 1 ≤ 64*(n*cellError X B G e)/Q := by rw [le_div_iff₀ hQ']; linarith
        nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg σ),mul_nonneg (sq_nonneg σ) t3]
    · linarith
  have hSN : S.card = ∑ e ∈ Finset.range G, N e :=
    Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hc i).1)
  change (S.card:ℝ) ≤ _
  rw [hSN]
  push_cast
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,h.cellError_total hG,hss]
  congr 3
  unfold okActive
  rw [Finset.card_filter]
  push_cast
  rfl

/-- An active grid point in an admissible bin is charged, unless it is within Q
of an end or the middle of the bin, or the fit is steep there. -/
theorem fine_active_le {d : WalkData} {ok : ℝ → Prop} (s : GridSeq B G m g)
    (h : PartitionOn allowed B) (hd : FineGood d ok)
    (hdn : d.n = n) (hdG : d.G = G) (hda : d.a = √((n:ℝ)/G)*√(d.Q:ℝ)) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
        :
    ((okActive X B G m g ok d.a).card:ℝ) ≤
      fineCharged d ok X G m g true + fineCharged d ok X G m g false + 8*d.Q*m +
          2*(d.Q*(n*totalLoss X B)) := by
  have hG : 0 < G := hdG ▸ hd.gpos
  have hn : 0 < n := hdn ▸ hd.npos
  have hQ := hd.qpos
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let St := steepStarts X B G d.Q d.a
  have hSt : (St.card:ℝ) ≤ d.Q*(n*totalLoss X B) := by
    unfold St; rw [hda]; exact h.steep_le hG hn hQ
  let v (i : ℕ) : ℝ := binHeight X G g i
  let C (dir : Bool) (i : ℕ) : Finset ℕ := if ok (v i) then
      ((Finset.range (g (i+1)-g i+1)).filter fun y => d.Q ≤ y ∧
      2*(y+d.Q) ≤ g (i+1)-g i ∧ Charged d.n d.G d.Q d.a dir (if dir then g i else g (i+1)) (v i) y
        (countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 y) (sampleTimes n X))) else ∅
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
    have h4 := (Finset.card_image_le (s := Finset.range (2*d.Q+2))
        (f := fun t => g i+(g (i+1)-g i)/2-d.Q+t))
    rw [Finset.card_range] at h2 h3 h4
    omega
  have hsub : okActive X B G m g ok d.a ⊆ U ∪ (St ∪ St.image fun e => e+d.Q) := by
    intro e he
    obtain ⟨he1,he2,i,hi,h1,h2,hoki⟩ := Finset.mem_filter.mp he
    have heG := Finset.mem_range.mp he1
    by_contra hnot
    obtain ⟨hnU,hnS⟩ := not_or.mp (fun hh => hnot (Finset.mem_union.mpr hh))
    obtain ⟨hnS1,hnS2⟩ := not_or.mp (fun hh => hnS (Finset.mem_union.mpr hh))
    have hgG : g (i+1) ≤ G := by
      have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
      rwa [s.last] at this
    have hlt := s.lt i hi
    have hnP : e ∉ (C true i).image (fun y => g i+y) ∪ (C false i).image (fun y => g (i+1)-y) ∪ W
        i := fun hh =>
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
      exact hnW3 (Finset.mem_image.mpr ⟨e-(g i+(g (i+1)-g i)/2-d.Q),Finset.mem_range.mpr (by omega),
          by omega⟩)
    have hdrift := s.drift_bin h hG hn hX hi h1 h2.le
    have hqpos : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast hlt)
    have hvq : v i*((g (i+1):ℝ)-g i) = (gridCum X G (g (i+1)):ℝ)-gridCum X G (g i) := by
      unfold v binHeight
      rw [Nat.cast_sub (gridCum_mono X G hlt.le),Nat.cast_sub hlt.le]
      field_simp
    have hbr (dir : Bool) {y : ℕ} (hy : y ≤ g (i+1)-g i)
        (hey : (if dir then g i+y else g (i+1)-y) = e) :
        |bridge dir (v i) y (countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 y)
            (sampleTimes n X))| ≤ d.a := by
      have hb := bridge_eq (G := G) hX dir hlt hy
      simp only [hey] at hb
      rw [hdG]
      have e1 : bridge dir (v i) y (countIn (stepCell G dir (if dir then g i else g (i+1)) 0 y)
          (sampleTimes n X)) =
          -drift X B ((e:ℝ)/G) := by
        apply mul_right_cancel₀ hqpos.ne'
        refine hb.trans ?_
        rw [hdrift]
        change _ = -((gridCum X G e:ℝ) - gridCum X G (g i) - v i*((e:ℝ)-g i))*((g (i+1):ℝ)-g i)
        have : v i*((e:ℝ)-g i)*((g (i+1):ℝ)-g i) =
          ((gridCum X G (g (i+1)):ℝ)-gridCum X G (g i))*((e:ℝ)-g i) := by rw [← hvq]; ring
        linarith
      rw [e1,abs_neg]; exact he2
    have hCi (dir : Bool) : C dir i = ((Finset.range (g (i+1)-g i+1)).filter fun y => d.Q ≤ y ∧
        2*(y+d.Q) ≤ g (i+1)-g i ∧ Charged d.n d.G d.Q d.a dir (if dir then g i else g (i+1)) (v i) y
          (countIn (stepCell d.G dir (if dir then g i else g (i+1)) 0 y) (sampleTimes n X))) :=
      ite_eq_left hoki
    rw [hCi] at hnC1 hnC2
    rcases k3 with k3|k3
    · refine hnC1 (Finset.mem_image.mpr ⟨e-g i,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),by omega,by omega,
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
    · refine hnC2 (Finset.mem_image.mpr ⟨g (i+1)-e,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),by omega,by omega,
        hbr false (by omega) (by simp only [Bool.false_eq_true,ite_false]; omega),?_⟩,by omega⟩)
      have hs : ¬ d.a < |fitError X B (((e-d.Q:ℕ):ℝ)/G) (((e-d.Q+d.Q:ℕ):ℝ)/G)| := fun hc =>
        hnS2 (Finset.mem_image.mpr ⟨e-d.Q,Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),by omega,hc⟩,by omega⟩)
      rw [s.fitError_bin h hG hn hi (by omega) (by omega)] at hs
      have e2 : stepRate d.n d.G false (g (i+1)) (g (i+1)-e) (g (i+1)-e+d.Q) = gridRate n G (e-d.Q)
          (e-d.Q+d.Q) := by
        rw [hdn,hdG]
        change gridRate n G (g (i+1)-(g (i+1)-e+d.Q)) (g (i+1)-(g (i+1)-e)) = _
        rw [show g (i+1)-(g (i+1)-e+d.Q) = e-d.Q by omega,show g (i+1)-(g (i+1)-e) =
            e-d.Q+d.Q by omega]
      simp only [Bool.false_eq_true,ite_false]
      rw [e2]
      exact not_lt.mp hs
  have hCc (dir : Bool) (i : ℕ) : (C dir i).card = if ok (binHeight X G g i) then
      halfCharged d dir (if dir then g i else g (i+1)) (g (i+1)-g i) (binHeight X G g i)
        (sampleTimes n X) else 0 := by
    unfold C
    change (if ok (binHeight X G g i) then _ else _ : Finset ℕ).card = _
    split
    · rfl
    · rfl
  have hUc : U.card ≤ fineCharged d ok X G m g true + fineCharged d ok X G m g false + 6*d.Q*m := by
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ i ∈ Finset.range m, ((C true i).card + (C false i).card + 6*d.Q) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
            (add_le_add Finset.card_image_le Finset.card_image_le)) (hW i))
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
        simp only [hCc]
        rw [mul_comm m]
        rfl
  have hfin : (okActive X B G m g ok d.a).card ≤ U.card + (St.card + St.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add_right
      ((Finset.card_union_le _ _).trans (add_le_add_right Finset.card_image_le _)) _))
  have h1 : ((okActive X B G m g ok d.a).card:ℝ) ≤ fineCharged d ok X G m g true +
      fineCharged d ok X G m g false +
      6*d.Q*m + (St.card+St.card) := by exact_mod_cast hfin.trans (Nat.add_le_add_right hUc _)
  have h2 : (0:ℝ) ≤ d.Q*m := by positivity
  linarith

end OracleCount.GridFine
