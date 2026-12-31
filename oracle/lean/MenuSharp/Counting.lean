module

public import MenuSharp.PathSum
import Mathlib.Tactic

/-! # The number of bad knots on one path

The mild knots are far apart. So the number of those with a large increment, with a long bin near them
or with a large oscillation of the path near them is at most a sum over the whole path. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst lo hi wid cellSlope tot_cst Slp)

variable {ι : Type*} {I : Finset ι} {P : ι → ℕ} {D : ℕ}

/-- The places are at least D apart. -/
def Apart (I : Finset ι) (P : ι → ℕ) (D : ℕ) : Prop :=
  ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → P y + D ≤ P y' ∨ P y' + D ≤ P y

theorem weight_sum {S : ι → Finset ℕ} {S₀ : Finset ℕ} {w : ℕ → ℝ} {v : ℝ}
    (h0 : ∀ x ∈ S₀, 0 ≤ w x) (hS : ∀ y ∈ I, S y ⊆ S₀)
    (hd : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (S y) (S y'))
    (hv : ∀ y ∈ I, v ≤ ∑ x ∈ S y, w x) : I.card*v ≤ ∑ x ∈ S₀, w x := by
  classical
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ _ hv).trans ?_
  rw [← Finset.sum_biUnion fun y hy y' hy' h => hd y hy y' hy' h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hS) fun x hx _ => h0 x hx

/-- The knots with a large sum of a function of the cells near them. -/
theorem count_near {H R J : ℕ} {η : ℝ} (hH : 0 < H) (hA : Apart I P (2*R)) {w : ℕ → ℝ}
    (h0 : ∀ c, 0 ≤ w c) (h : ∀ y ∈ I, η ≤ ∑ c ∈ nearCells H R J (P y), w c) :
    I.card*η ≤ ∑ c ∈ Finset.range J, w c := by
  refine weight_sum (S := fun y => nearCells H R J (P y)) (fun c _ => h0 c)
    (fun y _ => Finset.filter_subset _ _) (fun y hy y' hy' hne => ?_) h
  rw [Finset.disjoint_left]
  intro c h1 h2
  obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 h2
  rw [add_mul, one_mul] at a2 b2
  rcases hA y hy y' hy' hne with h3 | h3 <;> omega

/-- The knots with a long bin near them. -/
theorem count_long {R m : ℕ} {d Λ : ℝ} (hd : 0 < d) (hR : 0 < R) (hΛ : 2*(R*d) ≤ Λ) {W : ℕ → ℝ}
    {K : Finset ℕ} (hK : Part K m) (hA : Apart I P (4*R)) (hP : ∀ y ∈ I, P y + R ≤ m)
    (h : ∀ y ∈ I, ∃ x, P y ≤ x + R ∧ x < P y + R ∧ Λ < wid d (lo K x) (hi K x)) :
    I.card*(R*d*Λ^2) ≤ 12*tot (cst d W) K 0 m := by
  classical
  have hRd : 0 < R*d := by positivity
  have hΛ0 : 0 < Λ := by linarith
  let S (y : ι) : Finset ℕ := (Finset.range m).filter fun x => P y ≤ x + 2*R ∧ x < P y + 2*R
  let w (x : ℕ) : ℝ := d*wid d (lo K x) (hi K x)^2
  have h1 : I.card*(R*d*Λ^2) ≤ ∑ x ∈ Finset.range m, w x := by
    refine weight_sum (S := S) (fun x _ => by positivity) (fun y _ => Finset.filter_subset _ _)
      (fun y hy y' hy' hne => ?_) fun y hy => ?_
    · rw [Finset.disjoint_left]
      intro c h1 h2
      obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 h2
      rcases hA y hy y' hy' hne with h3 | h3 <;> omega
    · obtain ⟨x, x1, x2, x3⟩ := h y hy
      have hxm : x < m := by have := hP y hy; omega
      have g1 := SharpCount.Mesh.lo_mem hK.1 (Nat.zero_le x)
      have g2 := SharpCount.Mesh.lo_le K x
      obtain ⟨q1, q2⟩ := SharpCount.Mesh.hi_spec hK.2.1 hxm
      have hbm : hi K x ≤ m := SharpCount.Mesh.hi_le hK.2.1 hxm
      have q3 : ∀ k ∈ K, lo K x < k → hi K x ≤ k := fun k hk h8 => by
        by_contra h9
        exact SharpCount.Mesh.no_knot hk h8 (not_le.1 h9)
      set a := lo K x
      set b := hi K x
      have hlen : 2*R < b - a := by
        have h4 : (2*R:ℝ)*d < ((b:ℝ)-a)*d := by
          have : wid d a b = ((b:ℝ)-a)*d := rfl
          rw [← this]; linarith
        have h5 := lt_of_mul_lt_mul_right h4 hd.le
        have h6 : a ≤ b := by omega
        have : ((2*R:ℕ):ℝ) < ((b-a:ℕ):ℝ) := by rw [Nat.cast_sub h6]; push_cast; linarith
        exact_mod_cast this
      -- R cells of this bin near the knot
      obtain ⟨u, u1, u2, u3⟩ : ∃ u, a ≤ u ∧ u + R ≤ b ∧ P y ≤ u + 2*R ∧ u + R ≤ P y + 2*R := by
        by_cases h4 : x + R ≤ b
        · exact ⟨x, g2, h4, by omega, by omega⟩
        · exact ⟨b - R, by omega, by omega, by omega, by omega⟩
      have sub : Finset.Ico u (u+R) ⊆ S y := by
        intro v hv
        have := Finset.mem_Ico.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ => by positivity)
      have h7 : ∀ v ∈ Finset.Ico u (u+R), d*Λ^2 ≤ w v := by
        intro v hv
        have hv := Finset.mem_Ico.1 hv
        have e1 : lo K v = a := SharpCount.Mesh.lo_eq g1 (by omega) (show v < b by omega) q3
        have e2 : hi K v = b := SharpCount.Mesh.hi_eq q1 (show a ≤ v by omega) (by omega) q3
        simp only [w, e1, e2]
        gcongr
      refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ _ h7)
      rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring
  refine h1.trans ?_
  rw [tot_cst, Finset.mul_sum, Finset.range_eq_Ico]
  refine Finset.sum_le_sum fun x _ => ?_
  have : 0 ≤ d*Slp d W K x^2 := by positivity
  simp only [w]; linarith

/-- The knots with a large oscillation near them, by blocks of 2H cells. -/
theorem count_osc {R H m : ℕ} {η : ℝ} (hH : 0 < H) (hHR : 2*H ≤ R) (hA : Apart I P (4*R))
    (hP : ∀ y ∈ I, P y + R ≤ m) {W : ℕ → ℝ} {Z : ℕ → ℝ} (hZ : ∀ c, 0 ≤ Z c)
    (hb : ∀ c x y, 2*H*c ≤ x → x ≤ y → y ≤ 2*H*c + 4*H → |W x - W y| ≤ Z c) (hη : 0 ≤ η)
    (h : ∀ y ∈ I, ∃ x x', P y ≤ x + R ∧ x ≤ x' ∧ x' ≤ P y + R ∧ x' ≤ x + 2*H ∧ η < |W x - W x'|) :
    I.card*η^4 ≤ ∑ c ∈ Finset.range (m/(2*H)+1), Z c^4 := by
  classical
  choose! x x' h1 h2 h3 h4 h5 using h
  have hH2 : 0 < 2*H := by omega
  have hdiv (y : ι) := Nat.div_add_mod (x y) (2*H)
  have hmod (y : ι) := Nat.mod_lt (x y) hH2
  refine weight_sum (S := fun y => {x y/(2*H)}) (fun c _ => by have := hZ c; positivity) (fun y hy => ?_)
    (fun y hy y' hy' hne => ?_) fun y hy => ?_
  · rw [Finset.singleton_subset_iff, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by have := hP y hy; have := h2 y hy; have := h3 y hy; omega)
  · rw [Finset.disjoint_singleton]
    intro he
    have a1 := hdiv y; have a2 := hdiv y'; have a3 := hmod y; have a4 := hmod y'
    rw [he] at a1
    have b1 := h1 y hy; have b2 := h1 y' hy'
    have b3 := h2 y hy; have b4 := h2 y' hy'
    have b5 := h3 y hy; have b6 := h3 y' hy'
    rcases hA y hy y' hy' hne with h6 | h6 <;> omega
  · rw [Finset.sum_singleton]
    have h6 := hb (x y/(2*H)) (x y) (x' y) (by have := hdiv y; omega) (h2 y hy)
      (by have := hdiv y; have := hmod y; have := h4 y hy; omega)
    exact pow_le_pow_left₀ hη ((h5 y hy).le.trans h6) 4

end OracleCount.MenuSharp
