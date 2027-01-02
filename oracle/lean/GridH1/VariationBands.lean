module

public import GridH1.RunCount
public import GridH1.ArithmeticPath

/-! Global band counts by partitioning in accumulated target variation.
The width and reversal costs telescope across the selected runs. -/
open Set MeasureTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

private theorem group_count (V W Z : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (S : Finset ℕ)
    (ordered : ∀ i ∈ S, ∀ j ∈ S, i < j → Z i ≤ W j)
    (span : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → V j - V i < 1 →
      (j:ℝ)-i ≤ Z j - W i + C) :
    ∀ j ∈ S, (∀ k ∈ S, k ≤ j) →
    ∀ w, (∀ k ∈ S, w ≤ W k) → (∀ k ∈ S, 0 ≤ V k) →
    (S.card:ℝ) ≤ Z j - w + (1 + V j)*(1+C) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro j hj top w hw hv
    let U := S.filter fun k => V j - V k < 1
    have hju : j ∈ U := Finset.mem_filter.mpr ⟨hj,by linarith⟩
    let i := U.min' ⟨j,hju⟩
    have hi := Finset.mem_filter.mp (show i ∈ U from Finset.min'_mem _ _)
    have hij := top i hi.1
    let T := S.filter fun k => k < i
    have rest : (S.card:ℝ) ≤ T.card + ((j:ℝ)-i+1) := by
      have h : S ⊆ T ∪ Finset.Icc i j := by
        intro k hk
        rcases lt_or_ge k i with h|h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨h,top k hk⟩)
      have h' := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
      rw [Nat.card_Icc] at h'
      have hz : S.card + i ≤ T.card + j + 1 := by omega
      have hz' : (S.card:ℝ)+i ≤ T.card + (j:ℝ) + 1 := by exact_mod_cast hz
      linarith
    have block := span i hi.1 j hj hij hi.2
    rcases T.eq_empty_or_nonempty with ht|ht
    · rw [ht,Finset.card_empty,Nat.cast_zero] at rest
      nlinarith only [rest,block,hw i hi.1,hv j hj,hc]
    let k := T.max' ht
    have hk : k ∈ T := Finset.max'_mem _ _
    have hks := Finset.mem_filter.mp hk
    have gap : 1 ≤ V j - V k := by
      by_contra! h
      exact hks.2.not_ge (Finset.min'_le U k (Finset.mem_filter.mpr ⟨hks.1,h⟩))
    have sub : T ⊆ S := Finset.filter_subset _ _
    have ss : T ⊂ S := ⟨sub,fun h => (lt_irrefl i) (Finset.mem_filter.mp (h hi.1)).2⟩
    have pre := ih T ss (fun x hx y hy => ordered x (sub hx) y (sub hy))
      (fun x hx y hy => span x (sub hx) y (sub hy)) k hk
      (fun x hx => Finset.le_max' _ x hx) w (fun x hx => hw x (sub hx)) (fun x hx => hv x (sub hx))
    linarith only [rest,block,pre,ordered k hks.1 i hi.1 hks.2,
      mul_le_mul_of_nonneg_right gap (show 0 ≤ 1+C by linarith)]

variable {f g : ℝ → ℝ} {n G m : ℕ} {X : Fin n → ℝ} {P : Bins}
  {s : ℕ → ℕ} {l r R v L : ℝ}

set_option maxHeartbeats 800000 in
/-- Count any subset of a denominator band on an arbitrary interval.
Only the band thickness needs to be smaller than the spacing. -/
theorem variation_band_count (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (strict : Unmergeable f X P) (hf : Dens f g)
    (hn : 0 < n) (hg : 0 < G) (hlr : l ≤ r) (hv : 0 ≤ v) (hr : 0 < R) (hl : 0 < L)
    (thin : v ≤ 1/(((n:ℝ)/G)*R^2)/8)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < m ∧ l ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ r ∧
      band ((n:ℝ)/G) R v (binHeight X G s i)) :
    let ν := (n:ℝ)/G
    let V := ∫ z in l..r, |g z|
    (S.card:ℝ) ≤ 2*G*(r-l)/L + 2*(ν*L^2)*(V-|f r-f l|) +
      (1+16*(ν*R^2)*V)*(1+ν*L^2*v) := by
  intro ν V
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  let F (x : ℝ) := ∫ z in l..x, |g z|
  let E (x : ℝ) := F x - |f x-f l|
  have diff (x y : ℝ) : F y - F x = ∫ z in x..y, |g z| := by
    unfold F
    rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
      (hf.int l x).abs (hf.int x y).abs]
  have step {x y : ℝ} (h : x ≤ y) :
      (∫ z in x..y, |g z|)-|f y-f x| ≤ E y - E x := by
    unfold E
    linarith only [diff x y,abs_sub_le (f y) (f x) (f l)]
  have mono : Monotone E := by
    intro x y h
    apply sub_nonneg.mp
    refine le_trans ?_ (step h)
    rw [hf.ftc]
    exact sub_nonneg.mpr (intervalIntegral.abs_integral_le_integral_abs h)
  have fm : Monotone F := by
    intro x y h
    rw [← sub_nonneg, diff]
    exact intervalIntegral.integral_nonneg h (fun z _ => abs_nonneg _)
  have en {x : ℝ} (h : l ≤ x) : 0 ≤ E x := by simpa [E,F] using mono h
  have fnn {x : ℝ} (h : l ≤ x) : 0 ≤ F x := by simpa [F] using fm h
  have hV : 0 ≤ V := fnn hlr
  have hE : 0 ≤ V-|f r-f l| := en hlr
  have hg' : (0:ℝ) < G := by positivity
  have hν : 0 < ν := by unfold ν; positivity
  let K := 16*(ν*R^2)
  let A := ν*L^2
  have hk : 0 < K := by unfold K; positivity
  have ha : 0 < A := by unfold A; positivity
  let W (i : ℕ) := 2*((s i:ℝ)-l*G)/L + 2*A*E (u i)
  let Z (i : ℕ) := 2*((s (i+1):ℝ)-l*G)/L + 2*A*E (u i)
  have left (i) (hi : i ∈ S) := (hS i hi).2.1.trans (p i (hS i hi).1).1.1.le
  have right (i) (hi : i ∈ S) := (p i (hS i hi).1).1.2.le.trans (hS i hi).2.2.1
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs,Finset.card_empty,Nat.cast_zero]
    have := sub_nonneg.mpr hlr
    positivity
  let j := S.max' hs
  have hj : j ∈ S := S.max'_mem hs
  have bound : (S.card:ℝ) ≤ Z j - 0 + (1 + K*F (u j))*(1+A*v) := by
    refine group_count (fun i => K*F (u i)) W Z (by positivity) S ?_ ?_ j hj
      (fun i hi => S.le_max' i hi) 0 ?_ (fun i hi => mul_nonneg hk.le (fnn (left i hi)))
    · intro i hi k hki hik
      have sk := (hS k hki).1
      have h1 := seq.le_of_le (show i+1 ≤ k from hik) sk.le
      have h2 := mono (p.ordered seq hik.le sk)
      unfold Z W
      gcongr
    · intro i hi k hki hik hsmall
      have sk := (hS k hki).1
      rw [← mul_sub,diff] at hsmall
      have gap : 2*(∫ z in u i..u k, |g z|)+v < 1/(ν*R^2)/4 := by
        have h := (lt_div_iff₀' hk).mpr hsmall
        rw [show 1/K = 1/(ν*R^2)/16 by unfold K; ring] at h
        change v ≤ 1/(ν*R^2)/8 at thin
        linarith only [h,thin]
      have endgap := (p.band_run seq fit hf hn hg hik sk (hS i hi).2.2.2 (hS k hki).2.2.2 gap).1
      have pay := p.count seq fit strict hf hn hg hik sk hl
      have charge := add_le_add endgap
        (mul_le_mul_of_nonneg_left (step (p.ordered seq hik sk)) (by norm_num : (0:ℝ) ≤ 2))
      unfold Z W
      refine pay.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left charge ha.le)).trans_eq ?_)
      unfold A ν
      ring
    · intro i hi
      have := sub_nonneg.mpr ((le_div_iff₀ hg').mp (hS i hi).2.1)
      have := en (left i hi)
      unfold W
      positivity
  rw [sub_zero] at bound
  have hu : (s (j+1):ℝ)-l*G ≤ G*(r-l) := by
    linarith only [(div_le_iff₀ hg').mp (hS j hj).2.2.1]
  have he : E (u j) ≤ V-|f r-f l| := mono (right j hj)
  have hv' : F (u j) ≤ V := fm (right j hj)
  unfold Z at bound
  refine bound.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [mul_assoc (2:ℝ)]
    gcongr
  · exact mul_le_mul_of_nonneg_left he (by positivity)
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hv' hk.le)) (by positivity)

end OracleCount.GridH1
