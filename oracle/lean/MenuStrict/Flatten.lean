module

public import MenuStrict.Gain
public import MenuStrict.Shift
import Mathlib.Tactic

/-! # Making a path flat with one of finitely many shifts

`Cheap r φ`: the function φ is a combination of finitely many functions min(t,x), with |t| ≤ r and
total weight zero. Adding φ(x-c) to a Brownian path has a cost that does not depend on c
(`Cheap.shift`). `flatten`: a path that is tame around c becomes flat when the interpolation of its
rounded values on a mesh is taken away, and there are finitely many such interpolations. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

def Cheap (r : ℝ) (φ : ℝ → ℝ) : Prop := ∃ l : List (ℝ × ℝ), (∀ q ∈ l, |q.2| ≤ r) ∧
  (l.map Prod.fst).sum = 0 ∧ ∀ x, φ x = (l.map fun q => q.1 * min q.2 x).sum

variable {r b c d η : ℝ} {φ ψ : ℝ → ℝ}

theorem Cheap.zero : Cheap r fun _ => 0 := ⟨[], by simp, by simp, by simp⟩

theorem Cheap.add (h : Cheap r φ) (h' : Cheap r ψ) : Cheap r fun x => φ x + ψ x := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  refine ⟨l ++ l', fun q hq => ?_, by simp [h2, h2'], fun x => by simp [h3, h3']⟩
  rcases List.mem_append.1 hq with hq | hq
  exacts [h1 q hq, h1' q hq]

theorem Cheap.mul (h : Cheap r φ) (α : ℝ) : Cheap r fun x => α * φ x := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map fun q => (α*q.1, q.2), ?_, ?_, fun x => ?_⟩
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact h1 q' hq'
  · have := List.sum_map_mul_left (l := l) (f := Prod.fst) (r := α)
    rw [h2, mul_zero] at this
    simpa [Function.comp_def] using this
  · change α * φ x = _
    rw [h3, ← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply]; ring

theorem Cheap.sum {ι : Type*} (I : Finset ι) {φ : ι → ℝ → ℝ} (h : ∀ i ∈ I, Cheap r (φ i)) :
    Cheap r fun x => ∑ i ∈ I, φ i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Cheap.zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Cheap.tent {x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) : Cheap r (tent x y) := by
  rcases le_total y x with h | h
  · convert Cheap.zero (r := r) using 2 with t
    rcases le_total t x with h1 | h1
    · exact tent_left h1
    · exact tent_right (h.trans h1)
  · refine ⟨[(-1, x), (2, (x+y)/2), (-1, y)], ?_, by norm_num, fun t => ?_⟩
    · have := abs_le.1 hx
      have := abs_le.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hx, abs_le.2 ⟨by linarith, by linarith⟩, hy⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      unfold MenuStrict.tent
      rcases le_total t x with a | a <;> rcases le_total t ((x+y)/2) with b | b <;>
        rcases le_total t y with e | e <;>
        simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem Cheap.tents {H x0 x1 x2 x3 x4 : ℝ} (h0 : |x0| ≤ r) (h1 : |x1| ≤ r) (h2 : |x2| ≤ r)
    (h3 : |x3| ≤ r) (h4 : |x4| ≤ r) : Cheap r (tents H x0 x1 x2 x3 x4) :=
  ((((Cheap.tent h0 h1).add (Cheap.tent h1 h2)).add (Cheap.tent h2 h3)).add (Cheap.tent h3 h4)).mul H

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The cost of a shift** does not depend on its place. -/
theorem Cheap.shift (h : Cheap r φ) : ∃ v : ℝ, ∀ (X : ℝ → Ω → ℝ) (A : ℝ → ℝ) (L c : ℝ),
    GaussianClock μ X A → (∀ t ∈ Icc 0 L, A t = t) → r ≤ c → c+r ≤ L →
    ∃ f : ℝ → ℝ, (∀ x ∈ Icc 0 L, f x = φ (x-c)) ∧ ∀ s > 0, ∀ E, MeasurableSet E →
      μ {ω | (fun x => X x ω + f x) ∈ E} ≤ ENNReal.ofReal s * μ {ω | (fun x => X x ω) ∈ E} +
        ENNReal.ofReal (Real.exp v/s) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  let α (i : Fin l.length) : ℝ := (l.get i).1
  let t (i : Fin l.length) : ℝ := (l.get i).2
  have e0 : ∑ i, α i = 0 := by
    rw [← h2, ← Fin.sum_univ_fun_getElem l Prod.fst]; rfl
  have e1 (x : ℝ) : φ x = ∑ i, α i * min (t i) x := by
    rw [h3, ← Fin.sum_univ_fun_getElem l fun q => q.1 * min q.2 x]; rfl
  refine ⟨∑ i, α i * φ (t i), fun X A L c hX hA hc hL => ?_⟩
  have ht (i) : t i + c ∈ Icc 0 L := by
    have := abs_le.1 (h1 _ (List.get_mem l i))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  let f (x : ℝ) : ℝ := ∑ i, α i * A (min (t i + c) x)
  have hf : ∀ x ∈ Icc 0 L, f x = φ (x-c) := fun x hx => by
    have e2 : ∑ i, α i * (min (t i) (x-c) + c) = φ (x-c) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, e0, zero_mul, add_zero, e1]
    rw [← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA _ ⟨le_min (ht i).1 hx.1, (min_le_right _ _).trans hx.2⟩, ← min_add_add_right,
      sub_add_cancel]
  refine ⟨f, hf, fun s hs E hE => ?_⟩
  have := shift_le hX Finset.univ α (fun i => t i + c) (f := f) (fun x => rfl) hs hE
  have e3 : ∑ i, α i * f (t i + c) = ∑ i, α i * φ (t i) :=
    Finset.sum_congr rfl fun i _ => by rw [hf _ (ht i), add_sub_cancel_right]
  rwa [e3] at this

/-! ### Interpolation -/

/-- The mesh points around 0. -/
def node (d : ℝ) (N i : ℕ) : ℝ := ((i:ℝ)-N)*d

theorem node_succ (d : ℝ) (N i : ℕ) : node d N (i+1) = node d N i + d := by
  unfold node; push_cast; ring

private def ramp (d y t : ℝ) : ℝ := max 0 (min d (t-y))

private theorem tent_ramp (hd : 0 ≤ d) (y t : ℝ) :
    tent (y-d) (y+d) t = ramp d (y-d) t - ramp d y t := by
  unfold tent ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem weight_sum (hd : 0 ≤ d) (N : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (2*N+1), tent (node d N i - d) (node d N i + d) t =
      ramp d (-(N*d)-d) t - ramp d (N*d) t := by
  have h (i : ℕ) : tent (node d N i - d) (node d N i + d) t =
      ramp d (node d N i - d) t - ramp d (node d N (i+1) - d) t := by
    rw [tent_ramp hd, node_succ, add_sub_cancel_right]
  rw [Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_range_sub' fun i => ramp d (node d N i - d) t]
  congr 2
  · unfold node; push_cast; ring
  · unfold node; push_cast; ring

/-- The interpolation of the values δ (n i), with the opposite sign. -/
def interp (d δ : ℝ) (N : ℕ) (n : Fin (2*N+1) → ℤ) (t : ℝ) : ℝ :=
  ∑ i, -(δ*n i)/d * tent (node d N i - d) (node d N i + d) t

theorem interp_cheap (hd : 0 ≤ d) (δ : ℝ) (N : ℕ) (n : Fin (2*N+1) → ℤ) :
    Cheap (N*d+d) (interp d δ N n) := by
  refine Cheap.sum _ fun i _ => (Cheap.tent ?_ ?_).mul _
  all_goals
    have h1 : (i:ℝ) ≤ 2*N := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h2 : (0:ℝ) ≤ i := by positivity
    unfold node
    rw [abs_le]
    constructor <;> nlinarith

/-- A path that is tame around c. -/
structure Tame (G : Set ℝ) (B : ℝ → ℝ) (c d η R : ℝ) (N : ℕ) : Prop where
  fine : ∀ i < 2*N, ∀ x ∈ G ∩ Icc (c + node d N i) (c + node d N (i+1)),
    |B x - B (c + node d N i)| ≤ η
  size : ∀ i ≤ 2*N, |B (c + node d N i) - B c| ≤ R
  grow : ∀ x ∈ G, N*d ≤ |x-c| → |B x - B c| ≤ |x-c|/4

/-- **Flattening.** -/
theorem flatten (hd : 0 < d) {N : ℕ} (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ N*d) (R : ℝ) :
    ∃ V : Finset (ℝ → ℝ), (∀ φ ∈ V, Cheap (N*d+d) φ) ∧
      ∀ (G : Set ℝ) (B : ℝ → ℝ) (c : ℝ), c ∈ G → (∀ i ≤ 2*N, c + node d N i ∈ G) →
        Tame G B c d (η/4) R N → ∃ φ ∈ V, ∀ B₀ : ℝ → ℝ, (∀ x ∈ G, B₀ x = B x + φ (x-c)) →
          (∀ x ∉ G, B₀ x = B₀ c) → Flat B₀ c (N*d) η := by
  classical
  set δ := η/4 with hδ
  have δ0 : 0 < δ := by positivity
  set Q := ⌈R/δ⌉ + 1
  refine ⟨(Fintype.piFinset fun _ : Fin (2*N+1) => Finset.Icc (-Q) Q).image (interp d δ N),
    fun φ hφ => ?_, fun G B c hcG hG hB => ?_⟩
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hφ
    exact interp_cheap hd.le δ N n
  let n (i : Fin (2*N+1)) : ℤ := ⌊(B (c + node d N i) - B c)/δ⌋
  have hi (i : Fin (2*N+1)) : (i:ℕ) ≤ 2*N := Nat.lt_succ_iff.1 i.2
  have n1 (i : Fin (2*N+1)) : |B (c + node d N i) - B c - δ*n i| ≤ δ := by
    have a1 := Int.floor_le ((B (c + node d N i) - B c)/δ)
    have a2 := Int.lt_floor_add_one ((B (c + node d N i) - B c)/δ)
    rw [le_div_iff₀ δ0] at a1
    rw [div_lt_iff₀ δ0] at a2
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨interp d δ N n, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_), ?_⟩
  · have a0 := abs_le.1 (hB.size i (hi i))
    have a1 : (B (c + node d N i) - B c)/δ ≤ ⌈R/δ⌉ :=
      (div_le_div_of_nonneg_right a0.2 δ0.le).trans (Int.le_ceil _)
    have a2 : -(⌈R/δ⌉:ℝ) ≤ (B (c + node d N i) - B c)/δ := by
      have := Int.le_ceil (R/δ)
      have h3 : -(R/δ) ≤ (B (c + node d N i) - B c)/δ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right a0.1 δ0.le
      linarith
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : -⌈R/δ⌉ ≤ n i := Int.le_floor.2 (by push_cast; exact a2)
      omega
    · have : (n i:ℝ) ≤ ⌈R/δ⌉ := (Int.floor_le _).trans a1
      have : n i ≤ ⌈R/δ⌉ := by exact_mod_cast this
      omega
  intro B₀ hB₀ hB₀'
  have hb : 0 < N*d := by positivity
  let θ (i : Fin (2*N+1)) (t : ℝ) : ℝ := tent (node d N i - d) (node d N i + d) t / d
  have θ0 (i : Fin (2*N+1)) (t : ℝ) : 0 ≤ θ i t := div_nonneg (tent_nonneg _ _ _) hd.le
  have θs (t : ℝ) : ∑ i, θ i t = (ramp d (-(N*d)-d) t - ramp d (N*d) t)/d := by
    rw [← weight_sum hd.le N t, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range fun i => tent (node d N i - d) (node d N i + d) t / d]
  have θ1 (t : ℝ) : ∑ i, θ i t ≤ 1 := by
    rw [θs, div_le_one hd]
    have a1 : ramp d (-(N*d)-d) t ≤ d := max_le hd.le (min_le_left _ _)
    have a2 : 0 ≤ ramp d (N*d) t := le_max_left _ _
    linarith
  have θ1' (t : ℝ) (ht : |t| ≤ N*d) : ∑ i, θ i t = 1 := by
    have ht := abs_le.1 ht
    rw [θs, div_eq_one_iff_eq hd.ne']
    have a1 : ramp d (-(N*d)-d) t = d := by
      unfold ramp; rw [min_eq_left (by linarith), max_eq_right hd.le]
    have a2 : ramp d (N*d) t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [a1, a2, sub_zero]
  have θz (i : Fin (2*N+1)) (t : ℝ) (h : d ≤ |t - node d N i|) : θ i t = 0 := by
    have : tent (node d N i - d) (node d N i + d) t = 0 := by
      rcases le_abs'.1 h with h | h
      · exact tent_left (by linarith)
      · exact tent_right (by linarith)
    change _/d = 0
    rw [this, zero_div]
  have ei (t : ℝ) : interp d δ N n t = -∑ i, θ i t * (δ*n i) := by
    rw [interp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by change _ = -(_/d*_); ring
  -- the centre does not move
  have hcen : B₀ c = B c := by
    rw [hB₀ c hcG, sub_self, ei]
    have : ∑ i, θ i 0 * (δ*n i) = 0 := Finset.sum_eq_zero fun i _ => by
      rcases eq_or_ne (i:ℕ) N with h | h
      · have h1 : node d N i = 0 := by unfold node; rw [h]; ring
        have : n i = 0 := by
          change ⌊_⌋ = 0
          rw [h1, add_zero, sub_self, zero_div, Int.floor_zero]
        rw [this]; simp
      · rw [θz i 0, zero_mul]
        unfold node
        rw [zero_sub, abs_neg, abs_mul, abs_of_pos hd]
        refine le_mul_of_one_le_left hd.le ?_
        have : (1:ℤ) ≤ |(i:ℤ)-N| := Int.one_le_abs (by omega)
        exact_mod_cast this
    rw [this, neg_zero, add_zero]
  constructor
  · intro x hx
    by_cases hxG : x ∈ G
    swap
    · rw [hB₀' x hxG, sub_self, abs_zero]; exact hη.le
    rw [hB₀ x hxG, hcen, ei]
    have e : B x + -∑ i, θ i (x-c) * (δ*n i) - B c = ∑ i, θ i (x-c) * (B x - B c - δ*n i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, θ1' _ hx]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, θ i (x-c) * η := Finset.sum_le_sum fun i _ => ?_
      _ = η := by rw [← Finset.sum_mul, θ1' _ hx, one_mul]
    rw [abs_mul, abs_of_nonneg (θ0 _ _)]
    rcases le_or_gt d |x-c - node d N i| with h | h
    · rw [θz i _ h]; simp
    refine mul_le_mul_of_nonneg_left ?_ (θ0 _ _)
    have h := abs_lt.1 h
    have hx := abs_le.1 hx
    have key : |B x - B (c + node d N i)| ≤ 2*δ := by
      rcases le_total (c + node d N i) x with h1 | h1
      · rcases (hi i).lt_or_eq with h2 | h2
        · have := hB.fine i h2 x ⟨hxG, h1, by rw [node_succ]; linarith⟩
          linarith
        · have h3 : node d N i = N*d := by unfold node; rw [h2]; push_cast; ring
          have : x = c + node d N i := by linarith
          rw [← this, sub_self, abs_zero]; positivity
      · rcases Nat.eq_zero_or_pos (i:ℕ) with h2 | h2
        · have h3 : node d N i = -(N*d) := by unfold node; rw [h2]; push_cast; ring
          have : x = c + node d N i := by linarith
          rw [← this, sub_self, abs_zero]; positivity
        · obtain ⟨j, hj⟩ : ∃ j, (i:ℕ) = j+1 := ⟨i-1, by omega⟩
          have h4 := node_succ d N j
          rw [← hj] at h4
          have hj2 : j < 2*N := by have := hi i; omega
          have a1 := hB.fine j hj2 x ⟨hxG, by linarith, by rw [← hj]; exact h1⟩
          have a2 := hB.fine j hj2 (c + node d N i) ⟨hG i (hi i), by linarith, by rw [← hj]⟩
          have := abs_sub_le (B x) (B (c + node d N j)) (B (c + node d N i))
          rw [abs_sub_comm (B (c + node d N j))] at this
          linarith
    have := abs_sub_le (B x - B (c + node d N i)) 0 (-(B (c + node d N i) - B c - δ*n i))
    rw [sub_zero, zero_sub, neg_neg] at this
    have e2 : B x - B c - δ*n i =
      (B x - B (c + node d N i)) - -(B (c + node d N i) - B c - δ*n i) := by ring
    rw [e2]
    linarith [n1 i]
  · intro x hx
    by_cases hxG : x ∈ G
    swap
    · rw [hB₀' x hxG, sub_self, abs_zero]; exact abs_nonneg _
    rw [hB₀ x hxG, hcen, ei]
    have h1 := hB.grow x hxG hx
    have h2 : |∑ i, θ i (x-c) * (δ*n i)| ≤ N*d/4 + δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, θ i (x-c) * (N*d/4 + δ) := Finset.sum_le_sum fun i _ => ?_
        _ = (∑ i, θ i (x-c)) * (N*d/4 + δ) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (θ1 _)
      rw [abs_mul, abs_of_nonneg (θ0 _ _)]
      rcases le_or_gt d |x-c - node d N i| with h | h
      · rw [θz i _ h]; simp
      refine mul_le_mul_of_nonneg_left ?_ (θ0 _ _)
      have hn : |node d N i| = N*d := by
        have h := abs_lt.1 h
        have hiN := hi i
        unfold node at h ⊢
        rcases le_abs'.1 hx with hx | hx
        · have : (i:ℝ)-N < -N+1 := by
            by_contra hc
            have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hd.le
            linarith
          have : (i:ℝ) < 1 := by linarith
          have h0 : (i:ℕ) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast this)
          rw [h0, Nat.cast_zero, zero_sub, neg_mul, abs_neg, abs_of_pos hb]
        · have : (N:ℝ)-1 < i-N := by
            by_contra hc
            have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hd.le
            linarith
          have : (2*N:ℝ) < i+1 := by linarith
          have h0 : 2*N < (i:ℕ)+1 := by exact_mod_cast this
          have h0 : (i:ℕ) = 2*N := by omega
          rw [h0]
          push_cast
          rw [show (2*(N:ℝ)-N)*d = N*d by ring, abs_of_pos hb]
      have h3 := hB.grow _ (hG i (hi i)) (by rw [add_sub_cancel_left, hn])
      rw [add_sub_cancel_left, hn] at h3
      have := abs_sub_le (B (c + node d N i) - B c) 0 (B (c + node d N i) - B c - δ*n i)
      rw [sub_zero, zero_sub, abs_neg, sub_sub_cancel] at this
      linarith [n1 i]
    have e : B x + -∑ i, θ i (x-c) * (δ*n i) - B c = (B x - B c) - ∑ i, θ i (x-c) * (δ*n i) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith

end OracleCount.MenuStrict
