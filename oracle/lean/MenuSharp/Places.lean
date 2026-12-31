module

public import MenuSharp.Row
public import MenuSharp.Tops
public import MenuSharp.Equi
public import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-! # The allowed places of a periodic pattern

B is a periodic set of allowed fine places, with N places in each period of kP fine cells. `plc` lists
its places from 0 on. `gaps_best` is `equal_spacing` for one large number of steps. `start_loss`
compares the maximum of the coarse walk with the maximum over the allowed places. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- A periodic pattern of allowed fine places, k fine cells in a coarse one, period P coarse cells, gaps
at most G coarse cells, N places in each period. -/
structure Pattern (k P G N : ℕ) (B : ℤ → Prop) : Prop where
  k_pos : 0 < k
  P_pos : 0 < P
  per : ∀ t : ℤ, B (t + (k*P : ℕ)) ↔ B t
  gap : ∀ t : ℤ, ∃ y : ℕ, y ≤ k*G ∧ B (t+y)
  card : open scoped Classical in ((Finset.range (k*P)).filter fun x : ℕ => B x).card = N

open scoped Classical in
/-- The allowed places in order. -/
def plc (B : ℤ → Prop) (l : ℕ) : ℕ := Nat.nth (fun x : ℕ => B x) l

variable {k P G N : ℕ} {B : ℤ → Prop}

theorem Pattern.inf (h : Pattern k P G N B) : {x : ℕ | B x}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨y, -, hB⟩ := h.gap ((a:ℤ)+1)
  exact ⟨a+1+y, by simpa [add_assoc] using hB, by omega⟩

theorem Pattern.mono (h : Pattern k P G N B) : StrictMono (plc B) := Nat.nth_strictMono h.inf

theorem Pattern.mem (h : Pattern k P G N B) (l : ℕ) : B (plc B l) := Nat.nth_mem_of_infinite h.inf l

theorem Pattern.surj (_h : Pattern k P G N B) {x : ℕ} (hx : B x) : ∃ l, plc B l = x := by
  classical
  exact ⟨Nat.count (fun x : ℕ => B x) x, Nat.nth_count (p := fun x : ℕ => B x) hx⟩

theorem Pattern.count_add (h : Pattern k P G N B) (x : ℕ) :
    open scoped Classical in Nat.count (fun x : ℕ => B x) (x + k*P) =
      Nat.count (fun x : ℕ => B x) x + N := by
  classical
  have hp : Function.Periodic (fun x : ℕ => B x) (k*P) := fun x => by
    have := h.per x
    simpa using this
  have h1 := Nat.filter_Ico_card_eq_of_periodic x (k*P) (fun x : ℕ => B x) hp
  have h2 : Nat.count (fun x : ℕ => B x) (k*P) = N := by
    rw [Nat.count_eq_card_filter_range]; convert h.card
  have h3 : (Finset.range (x+k*P)).filter (fun x : ℕ => B x) =
      (Finset.range x).filter (fun x : ℕ => B x) ∪
        (Finset.Ico x (x+k*P)).filter (fun x : ℕ => B x) := by
    rw [← Finset.filter_union]; congr 1
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, h3,
    Finset.card_union_of_disjoint, h1, h2]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]; intro i hi hj
  have := Finset.mem_range.1 hi; have := (Finset.mem_Ico.1 hj).1; omega

theorem Pattern.shift (h : Pattern k P G N B) (l : ℕ) : plc B (l+N) = plc B l + k*P := by
  classical
  have h1 : Nat.count (fun x : ℕ => B x) (plc B l) = l :=
    Nat.count_nth_of_infinite (p := fun x : ℕ => B x) h.inf l
  have h2 := h.count_add (plc B l)
  rw [h1] at h2
  have h3 : B ((plc B l + k*P : ℕ):ℤ) := by
    have := (h.per (plc B l)).2 (h.mem l)
    rw [Nat.cast_add]; exact this
  have h4 := Nat.nth_count (p := fun x : ℕ => B x) h3
  rw [h2] at h4
  exact h4

theorem Pattern.N_pos (h : Pattern k P G N B) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · have := h.shift 0
    rw [h0, add_zero] at this
    have h1 := Nat.mul_pos h.k_pos h.P_pos
    omega
  · exact h0

theorem Pattern.shifts (h : Pattern k P G N B) (l a : ℕ) :
    plc B (l+a*N) = plc B l + a*(k*P) := by
  induction a with
  | zero => simp
  | succ a ih => rw [show l+(a+1)*N = l+a*N+N by ring, h.shift, ih]; ring

/-- m steps are at least m periods over N long, up to one period. -/
theorem Pattern.far (h : Pattern k P G N B) (i m : ℕ) :
    plc B i + (m/N)*(k*P) ≤ plc B (i+m) := by
  rw [← h.shifts]
  exact h.mono.monotone (by have := Nat.div_mul_le_self m N; omega)

/-- The gap after the place l, in fine cells. -/
def gapAt (B : ℤ → Prop) (l : ℕ) : ℝ := ((plc B (l+1) - plc B l : ℕ) : ℝ)

/-- The mean maximum over m steps from the place i. -/
def fromAt (B : ℤ → Prop) (i m : ℕ) : ℝ := EqualSpacing.meanMax fun j : Fin m => gapAt B (i+j)

theorem Pattern.gap_sum (h : Pattern k P G N B) :
    ∑ i ∈ Finset.range N, gapAt B i = (k*P : ℕ) := by
  have h1 (n : ℕ) : ∑ i ∈ Finset.range n, gapAt B i = (plc B n : ℝ) - plc B 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, gapAt, Nat.cast_sub (h.mono (Nat.lt_succ_self n)).le]; ring
  rw [h1]
  have := h.shift 0
  rw [zero_add] at this
  rw [this]; push_cast; ring

/-- **Equal gaps, for one large number of steps.** -/
theorem gaps_best (h : Pattern k P G N B) {ε : ℝ} (hε : 0 < ε) (m₀ : ℕ) : ∃ m, m₀ ≤ m ∧
    (∑ i ∈ Finset.range N, fromAt B i m)/N ≤ √((k*P : ℕ)/N) * meanTop m + ε := by
  have hN := h.N_pos
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have h0 (i : ℕ) : 0 ≤ gapAt B i := Nat.cast_nonneg _
  have hp : Function.Periodic (gapAt B) N := fun l => by
    have h1 := h.shift l
    have h2 := h.shift (l+1)
    rw [gapAt, gapAt, h1, show l+N+1 = l+1+N by ring, h2, Nat.add_sub_add_right]
  let b : ℝ := (k*P : ℕ)/N
  have hs1 (q : ℝ) (h1 : 0 < q) (h2 : q < 1) (i : ℕ) :
      Summable fun m => (1-q)*q^m*fromAt B i m :=
    EqualSpacing.summable_meanMax (g := fun j => gapAt B (i+j))
      (fun j => EqualSpacing.exists_bound hN h0 hp _) h1 h2
  have hs2 (q : ℝ) (h1 : 0 < q) (h2 : q < 1) :
      Summable fun m => (1-q)*q^m*(√b*meanTop m) := by
    have := EqualSpacing.summable_meanMax (g := fun _ => b) (fun _ => le_rfl) h1 h2
    simpa only [meanMax_equal] using this
  have hs3 (q : ℝ) (h1 : 0 < q) (h2 : q < 1) :
      Summable fun m => ∑ i ∈ Finset.range N, (1-q)*q^m*fromAt B i m :=
    summable_sum fun i _ => hs1 q h1 h2 i
  have e (q : ℝ) (m : ℕ) : (1-q)*q^m*((∑ i ∈ Finset.range N, fromAt B i m)/N - √b*meanTop m) =
      (∑ i ∈ Finset.range N, (1-q)*q^m*fromAt B i m)/N - (1-q)*q^m*(√b*meanTop m) := by
    rw [← Finset.mul_sum]; ring
  obtain ⟨m, hm, h1⟩ := tauber (c := fun m => (∑ i ∈ Finset.range N, fromAt B i m)/N -
    √b*meanTop m) (fun q h1 h2 => by
      simp only [e]; exact ((hs3 q h1 h2).div_const _).sub (hs2 q h1 h2)) (fun q h1 h2 => by
      simp only [e]
      rw [((hs3 q h1 h2).div_const _).tsum_sub (hs2 q h1 h2), tsum_div_const,
        Summable.tsum_finsetSum fun i _ => hs1 q h1 h2 i, sub_nonpos]
      have h3 := EqualSpacing.equal_spacing hN h0 hp h1 h2
      rw [h.gap_sum] at h3
      simp only [meanMax_equal] at h3
      exact h3) hε m₀
  exact ⟨m, hm, by simp only [b] at h1; linarith⟩

/-- The places after z and up to z + r. -/
def seg (B : ℤ → Prop) (z r : ℕ) : Finset ℕ :=
  open scoped Classical in (Finset.range (r+1)).filter fun x : ℕ => B ((z:ℤ)+x)

theorem mem_seg {z r x : ℕ} : x ∈ seg B z r ↔ x ≤ r ∧ B ((z:ℤ)+x) := by
  classical
  rw [seg, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem psum_int (x : ℕ) : Integrable (fun f => MeshExcess.psum f x) gaussLaw :=
  PhiFinite.psum_integrable x

theorem psum_mean (x : ℕ) : ∫ f, MeshExcess.psum f x ∂gaussLaw = 0 := setSum_mean _

theorem best'_int (k : ℕ) (X : Finset ℕ) (hX : X.Nonempty) : Integrable (best' k X hX) gaussLaw := by
  have h : Integrable (fun f => ∑ x ∈ X, |(√(k:ℝ))⁻¹ * MeshExcess.psum f x|) gaussLaw :=
    integrable_finsetSum _ fun x _ => ((psum_int x).const_mul _).abs
  refine h.mono' (best'_measurable k X hX).aestronglyMeasurable (.of_forall fun f => ?_)
  have h1 (x : ℕ) (hx : x ∈ X) : |(√(k:ℝ))⁻¹ * MeshExcess.psum f x| ≤
      ∑ x ∈ X, |(√(k:ℝ))⁻¹ * MeshExcess.psum f x| :=
    Finset.single_le_sum (f := fun x => |(√(k:ℝ))⁻¹ * MeshExcess.psum f x|)
      (fun _ _ => abs_nonneg _) hx
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨x, hx⟩ := hX
  constructor
  · have h2 : (√(k:ℝ))⁻¹ * MeshExcess.psum f x ≤ best' k X ⟨x, hx⟩ f :=
      Finset.le_sup' (fun x => (√(k:ℝ))⁻¹ * MeshExcess.psum f x) hx
    linarith [h1 x hx, neg_abs_le ((√(k:ℝ))⁻¹ * MeshExcess.psum f x)]
  · exact Finset.sup'_le _ _ fun y hy => (le_abs_self _).trans (h1 y hy)

/-- The mean maximum over the allowed places after a start z between the places i and i+m. -/
theorem best_from (h : Pattern k P G N B) {i m z r : ℕ} (h1 : plc B i ≤ z)
    (h2 : z + r = plc B (i+m)) (hX : (seg B z r).Nonempty) :
    ∫ f, best' k (seg B z r) hX f ∂gaussLaw ≤ (√(k:ℝ))⁻¹ * fromAt B i m := by
  have hk : 0 ≤ (√(k:ℝ))⁻¹ := by positivity
  have hq : StrictMono fun l => plc B (i+l) := fun a b hab => h.mono (by omega)
  let D : (ℕ → ℝ) → ℕ → ℝ := fun f l =>
    MeshExcess.psum f (plc B (i+(l+1))) - MeshExcess.psum f (plc B (i+l))
  have e1 : fromAt B i m = ∫ f, top 0 (D f) m ∂gaussLaw := meanMax_places hq m
  have hD (f : ℕ → ℝ) (l : ℕ) : MeshExcess.psum (D f) l =
      MeshExcess.psum f (plc B (i+l)) - MeshExcess.psum f (plc B i) := by
    exact Finset.sum_range_sub (fun l => MeshExcess.psum f (plc B (i+l))) l
  have hz (f : ℕ → ℝ) (x : ℕ) : MeshExcess.psum (fun l => f (z+l)) x =
      MeshExcess.psum f (z+x) - MeshExcess.psum f z := by
    rw [PhiFinite.psum_add]; ring
  have key (f : ℕ → ℝ) : best' k (seg B z r) hX (fun l => f (z+l)) ≤ (√(k:ℝ))⁻¹ *
      (top 0 (D f) m + (MeshExcess.psum f (plc B i) - MeshExcess.psum f z)) := by
    refine Finset.sup'_le _ _ fun x hx => mul_le_mul_of_nonneg_left ?_ hk
    obtain ⟨hx1, hx2⟩ := mem_seg.1 hx
    obtain ⟨l, hl⟩ := h.surj (x := z+x) (by rw [Nat.cast_add]; exact hx2)
    have h3 : i ≤ l := h.mono.le_iff_le.1 (by omega)
    have h4 : l ≤ i+m := h.mono.le_iff_le.1 (by omega)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h3
    have h5 : MeshExcess.psum (D f) a ≤ top 0 (D f) m := le_top (by omega)
    rw [hD, hl] at h5
    rw [hz]; linarith
  have hDm : Measurable D := measurable_pi_iff.2 fun l => (psum_measurable _).sub (psum_measurable _)
  have iT : Integrable (fun f => top 0 (D f) m) gaussLaw := by
    have h3 : Integrable (fun f => ∑ l ∈ Finset.range (m+1), |MeshExcess.psum (D f) l|) gaussLaw := by
      refine integrable_finsetSum _ fun l _ => ?_
      simp only [hD]
      exact ((psum_int _).sub (psum_int _)).abs
    refine h3.mono' ((top_measurable 0 m).comp hDm).aestronglyMeasurable (.of_forall fun f => ?_)
    rw [Real.norm_of_nonneg (top_nonneg _ _)]
    exact top_le fun l hl => (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |MeshExcess.psum (D f) l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
  have h3 := SharpCount.Mesh.comp_moment (add_right_injective z) (best'_measurable k _ hX)
    (best'_int k _ hX)
  rw [← h3.2, e1]
  refine (integral_mono h3.1 ((iT.add ((psum_int _).sub (psum_int _))).const_mul _) key).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  have h4 := integral_add iT ((psum_int (plc B i)).sub (psum_int z))
  have h5 := integral_sub (psum_int (plc B i)) (psum_int z)
  rw [psum_mean, psum_mean, sub_zero] at h5
  simp only [Pi.sub_apply] at h4
  exact h4.trans (by rw [h5, add_zero])

end OracleCount.MenuSharp
