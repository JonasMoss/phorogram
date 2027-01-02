module

public import GridH1.RunHeights
public import GridH1.StrictChain

/-! Counting strict jumps in runs with small endpoint differences. -/
open Set MeasureTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle
variable {f g : ℝ → ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {i j : ℕ} {L : ℝ}

/-- A strict adjacent pair has either large combined width or a large jump. -/
theorem jump_charge (seq : GridSeq B G m s) (strict : Unmergeable f X B)
    (hn : 0 < n) (hg : 0 < G) (hi : i+1 < m) (hl : 0 < L) :
    1 ≤ ((s (i+2):ℝ)-s i)/L +
      ((n:ℝ)/G)*L^2*|seqHeight X G s (i+1)-seqHeight X G s i| := by
  have h₁ := seq.lt i (by omega)
  have h₂ := seq.lt (i+1) hi
  have hq : (s i:ℝ) < s (i+1) := by exact_mod_cast h₁
  have hd : (s (i+1):ℝ) < s (i+2) := by exact_mod_cast h₂
  by_cases big : L ≤ (s (i+2):ℝ)-s i
  · exact (one_le_div hl).mpr big |>.trans (le_add_of_nonneg_right (by positivity))
  let q := s (i+1)-s i
  let d := s (i+2)-s (i+1)
  let a := gridCum X G (s (i+1)) - gridCum X G (s i)
  let b := gridCum X G (s (i+2)) - gridCum X G (s (i+1))
  have ne : b*q ≠ a*d := by
    intro e
    have he : (b:ℝ)*q = a*d := by exact_mod_cast e
    unfold a b q d at he
    rw [Nat.cast_sub h₁.le,Nat.cast_sub h₂.le,Nat.cast_sub (gridCum_mono X G h₁.le),
      Nat.cast_sub (gridCum_mono X G h₂.le)] at he
    have h := strict_pair seq strict hn hg (show i+2 ≤ m from hi)
    simp only [StrictPair,detCount,he,sub_self,zero_mul,lt_self_iff_false] at h
  let ν := (n:ℝ)/G
  have hv : 0 < ν := by unfold ν; positivity
  have gap := center_gap hv (by norm_num : (0:ℝ) < 1) (Nat.sub_pos_of_lt h₂)
    (Nat.sub_pos_of_lt h₁) (R := L/2)
    (by rw [Nat.cast_sub h₂.le]; linarith) (by rw [Nat.cast_sub h₁.le]; linarith) ne
  rw [show 1/(ν*(L/2)^2)/(4*1) = 1/(ν*L^2) by field_simp; ring] at gap
  have hu := (div_le_iff₀ (by positivity : 0 < ν*L^2)).mp gap
  rw [← bin_density hn hg seq X _ hi,← bin_density hn hg seq X i (by omega)]
  refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg (by linarith) hl.le))
  rw [mul_comm]
  have e (x y : ℝ) : x/(ν*y) = x/y/ν := by ring
  rw [e,e] at hu
  exact hu

private theorem directed (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (fit : GridFit f X G B) (strict : Unmergeable f X B) (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) (hij : i ≤ j) (hj : j < m) (hl : 0 < L)
    {σ : ℝ} (sign : σ = 1 ∨ σ = -1) :
    (j:ℝ)-i ≤ (((s (j+1):ℝ)-s (i+1))+((s j:ℝ)-s i))/L +
      ((n:ℝ)/G)*L^2*(σ*(seqHeight X G s j-seqHeight X G s i) +
        2*((∫ z in u i..u j, |g z|)-σ*(f (u j)-f (u i)))) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hr := abs_le.mp (p.residual seq fit hf (Nat.le_succ j) hj)
    have hv : |f (u (j+1))-f (u j)| ≤ ∫ z in u j..u (j+1), |g z| := by
      rw [hf.ftc]
      exact intervalIntegral.abs_integral_le_integral_abs (p.ordered seq (Nat.le_succ j) hj)
    have hstep : |seqHeight X G s (j+1)-seqHeight X G s j| ≤
        σ*(seqHeight X G s (j+1)-seqHeight X G s j) +
        2*((∫ z in u j..u (j+1), |g z|)-σ*(f (u (j+1))-f (u j))) := by
      rcases sign with rfl|rfl <;> apply abs_le.mpr <;> constructor <;>
        linarith only [hr.1,hr.2,(abs_le.mp hv).1,(abs_le.mp hv).2]
    have hc := (jump_charge seq strict hn hg hj hl).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hstep (by positivity)))
    rw [Nat.cast_add,Nat.cast_one,← intervalIntegral.integral_add_adjacent_intervals
      (hf.int (u i) (u j)).abs (hf.int (u j) (u (j+1))).abs]
    refine le_trans (b := ((j:ℝ)-i)+1) (by linarith) ((add_le_add (ih (by omega)) hc).trans_eq ?_)
    ring

/-- Count the jumps between two bins by width and the variation lost to
reversals. L is a free width in grid cells. -/
theorem RunPoints.count (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (fit : GridFit f X G B) (strict : Unmergeable f X B) (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) (hij : i ≤ j) (hj : j < m) (hl : 0 < L) :
    (j:ℝ)-i ≤ 2*((s (j+1):ℝ)-s i)/L +
      ((n:ℝ)/G)*L^2*(|seqHeight X G s j-seqHeight X G s i| +
        2*((∫ z in u i..u j, |g z|)-|f (u j)-f (u i)|)) := by
  let σ : ℝ := if f (u i) ≤ f (u j) then 1 else -1
  have sign : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have e : σ*(f (u j)-f (u i)) = |f (u j)-f (u i)| := by
    unfold σ
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),one_mul]
    · rw [abs_of_nonpos (by linarith),neg_one_mul]
  have h := directed p seq fit strict hf hn hg hij hj hl sign
  rw [e] at h
  refine h.trans (add_le_add (div_le_div_of_nonneg_right ?_ hl.le)
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)))
  · have h₁ : (s i:ℝ) < s (i+1) := by exact_mod_cast seq.lt i (by omega)
    have h₂ : (s j:ℝ) < s (j+1) := by exact_mod_cast seq.lt j hj
    linarith
  · rcases sign with h|h
    · rw [h,one_mul]; exact le_abs_self _
    · rw [h,neg_one_mul]; exact neg_le_abs _

/-- Enlarge the interval without decreasing the cost of reversals. -/
theorem reversal_mono (hf : Dens f g) {l a b r : ℝ} (ha : l ≤ a) (hb : b ≤ r) :
    (∫ z in a..b, |g z|)-|f b-f a| ≤ (∫ z in l..r, |g z|)-|f r-f l| := by
  have h₁ : |f a-f l| ≤ ∫ z in l..a, |g z| := by
    rw [hf.ftc]; exact intervalIntegral.abs_integral_le_integral_abs ha
  have h₂ : |f r-f b| ≤ ∫ z in b..r, |g z| := by
    rw [hf.ftc]; exact intervalIntegral.abs_integral_le_integral_abs hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.int l a).abs (hf.int a r).abs,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.int a b).abs (hf.int b r).abs]
  linarith [abs_sub_le (f r) (f b) (f l),abs_sub_le (f b) (f a) (f l)]

private theorem cube_charge {d w c : ℝ} (hd : 0 < d) (hw : 0 < w)
    (h : ∀ L : ℝ, 0 < L → d ≤ 2*w/L + c*L^2) :
    d^3 ≤ 27*w^2*c := by
  have e := h (3*w/d) (by positivity)
  field_simp at e
  linarith

/-- A separated rational band forces a whole run of a strict fit to have
small oscillation and few jumps. Only its two end bins need lie in the band.
The enclosing interval may be larger than the run. -/
theorem band_run_count (seq : GridSeq B G m s) (fit : GridFit f X G B)
    (strict : Unmergeable f X B) (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) (hij : i < j) (hj : j < m)
    {l r R v : ℝ} (hl : l ≤ (s i:ℝ)/G) (hr : (s (j+1):ℝ)/G ≤ r)
    (bi : band ((n:ℝ)/G) R v (binHeight X G s i))
    (bj : band ((n:ℝ)/G) R v (binHeight X G s j))
    (gap : 2*(∫ z in l..r, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4) :
    let E := (∫ z in l..r, |g z|)-|f r-f l|
    (∀ k t, i ≤ k → k ≤ t → t ≤ j →
      |seqHeight X G s t - seqHeight X G s k| ≤ v+E) ∧
    ((j:ℝ)-i)^3 ≤ 27*((s (j+1):ℝ)-s i)^2*((n:ℝ)/G*(v+2*E)) := by
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  have ha := hl.trans (p i (hij.trans hj)).1.1.le
  have hb := (p j hj).1.2.le.trans hr
  have rev := reversal_mono hf ha hb
  have hmono : (∫ z in u i..u j, |g z|) ≤ ∫ z in l..r, |g z| :=
    intervalIntegral.integral_mono_interval ha (p.ordered seq hij.le hj) hb
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hf.int _ _).abs
  obtain ⟨endgap,osc⟩ := p.band_run seq fit hf hn hg hij.le hj bi bj
    (lt_of_le_of_lt (by gcongr) gap)
  refine ⟨fun k t h₁ h₂ h₃ => (osc k t h₁ h₂ h₃).trans (by gcongr),?_⟩
  have hw : s i < s (j+1) := (seq.lt i (by omega)).trans_le
    (seq.le_of_le (by omega) (by omega))
  refine cube_charge (sub_pos.mpr (by exact_mod_cast hij))
    (sub_pos.mpr (by exact_mod_cast hw)) (fun L hL => ?_)
  refine (p.count seq fit strict hf hn hg hij.le hj hL).trans ?_
  rw [mul_right_comm ((n:ℝ)/G) (_ + _) (L^2)]
  gcongr

/-- The selected bins need not be consecutive. In particular a block with
right hand side below one contains at most one selected bin. -/
theorem band_card_cube (seq : GridSeq B G m s) (fit : GridFit f X G B)
    (strict : Unmergeable f X B) (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) {l r R v : ℝ} (hlr : l ≤ r) (hv : 0 ≤ v)
    (gap : 2*(∫ z in l..r, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < m ∧ l ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ r ∧
      band ((n:ℝ)/G) R v (binHeight X G s i)) :
    ((S.card:ℝ)-1)^3 ≤ 27*n*G*(r-l)^2*(v+2*((∫ z in l..r, |g z|)-|f r-f l|)) := by
  have he : 0 ≤ (∫ z in l..r, |g z|)-|f r-f l| := by
    rw [hf.ftc]
    exact sub_nonneg.mpr (intervalIntegral.abs_integral_le_integral_abs hlr)
  by_cases hs : S.card ≤ 1
  · have h : (S.card:ℝ)-1 ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hs)
    rw [show ((S.card:ℝ)-1)^3 = ((S.card:ℝ)-1)^2*((S.card:ℝ)-1) by ring]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans (by positivity)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.min' hne
  let j := S.max' hne
  have hsub : S ⊆ Finset.Icc i j := fun x hx =>
    Finset.mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hij : i < j := by omega
  obtain ⟨_,hl,_,bi⟩ := hS i (S.min'_mem hne)
  obtain ⟨hj,_,hr,bj⟩ := hS j (S.max'_mem hne)
  have ht := (band_run_count seq fit strict hf hn hg hij hj hl hr bi bj gap).2
  have h₁ : (S.card:ℝ)-1 ≤ (j:ℝ)-i := by
    have : (S.card:ℝ)+i ≤ (j:ℝ)+1 := by exact_mod_cast (show S.card+i ≤ j+1 by omega)
    linarith
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have h₂ : (s (j+1):ℝ)-s i ≤ (G:ℝ)*(r-l) := by
    linarith [(le_div_iff₀ hg').mp hl,(div_le_iff₀ hg').mp hr]
  have h₃ : 0 ≤ (s (j+1):ℝ)-s i := sub_nonneg.mpr
    (by exact_mod_cast seq.le_of_le (by omega : i ≤ j+1) (by omega))
  have h₄ : 0 ≤ (S.card:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ S.card by omega))
  refine le_trans (b := ((j:ℝ)-i)^3) (by gcongr) (ht.trans ?_)
  calc
    _ ≤ 27*((G:ℝ)*(r-l))^2*((n:ℝ)/G*(v+2*((∫ z in l..r, |g z|)-|f r-f l|))) := by gcongr
    _ = _ := by field_simp

end OracleCount.GridH1
