import SampleTree.Defs

/-! # A class with both conditions: the ball V_p ≤ v with dyadic intervals only -/

open scoped ENNReal
noncomputable section
namespace SampleTree

/-- The energy in I: the sum of b_J² over all dyadic J inside I. -/
def inside (b : Coeff) (I : Node) : ℝ≥0∞ := ∑' J, if I <+: J then ENNReal.ofReal (b J ^ 2) else 0

/-- The dyadic ball: ∑_{I ∈ F} B_I^p |I|^(1 - 3p/2) ≤ v for every finite family F of disjoint dyadic intervals. Here
B_I² = `inside b I`, and |I| = 2^(-k) for a word with k letters. -/
def dyadicBall (p v : ℝ) : Set Coeff :=
  {b | ∀ F : Finset Node, (∀ I ∈ F, ∀ J ∈ F, I <+: J → I = J) →
    ∑ I ∈ F, inside b I ^ (p/2) * ENNReal.ofReal (((1/2)^I.length)^(1 - 3*p/2)) ≤ ENNReal.ofReal v}

lemma swap_swap (K J : Node) : swapHalves K (swapHalves K J) = J := by
  induction K generalizing J with
  | nil => cases J <;> simp [swapHalves]
  | cons a K ih =>
    cases J with
    | nil => rfl
    | cons c J => by_cases h : a = c <;> simp [swapHalves, h, ih]

lemma length_swap (K J : Node) : (swapHalves K J).length = J.length := by
  induction K generalizing J with
  | nil => cases J <;> simp [swapHalves]
  | cons a K ih =>
    cases J with
    | nil => rfl
    | cons c J => by_cases h : a = c <;> simp [swapHalves, h, ih]

lemma swap_prefix (K : Node) {I J : Node} (h : I <+: J) : swapHalves K I <+: swapHalves K J := by
  induction K generalizing I J with
  | nil => rcases I with _ | ⟨c, I⟩ <;> rcases J with _ | ⟨d, J⟩ <;> simp_all [swapHalves]
  | cons a K ih =>
    rcases I with _ | ⟨c, I⟩
    · simp [swapHalves]
    rcases J with _ | ⟨d, J⟩
    · simp at h
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
    by_cases hc : a = c
    · simpa [swapHalves, hc] using ih h'
    · simpa [swapHalves, hc] using h'

lemma swap_prefix_iff (K I J : Node) : swapHalves K I <+: swapHalves K J ↔ I <+: J :=
  ⟨fun h => by simpa only [swap_swap] using swap_prefix K h, swap_prefix K⟩

/-- The swap as a bijection. -/
def swapEquiv (K : Node) : Node ≃ Node := ⟨swapHalves K, swapHalves K, swap_swap K, swap_swap K⟩

lemma inside_swap (b : Coeff) (K I : Node) : inside (fun J => b (swapHalves K J)) I = inside b (swapHalves K I) := by
  rw [inside, inside, ← (swapEquiv K).tsum_eq]
  refine tsum_congr fun J => ?_
  change (if I <+: swapHalves K J then ENNReal.ofReal (b (swapHalves K (swapHalves K J)) ^ 2) else 0) = _
  have h : I <+: swapHalves K J ↔ swapHalves K I <+: J := by rw [← swap_prefix_iff K I, swap_swap]
  simp only [swap_swap, h]

theorem closed_dyadicBall {p v : ℝ} (hp : 0 ≤ p) : Closed (dyadicBall p v) where
  shrink b hb b' h F hF := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans (hb F hF)
    gcongr
    refine tsum_le_tsum fun J => ?_
    dsimp only
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (h J))
    · exact le_rfl
  swap b hb K F hF := by
    classical
    have h := hb (F.image (swapHalves K)) (by
      simp only [Finset.forall_mem_image, swap_prefix_iff]
      exact fun I hI J hJ hIJ => by rw [hF I hI J hJ hIJ])
    rw [Finset.sum_image (g := swapHalves K) fun I _ J _ hIJ => (swapEquiv K).injective hIJ] at h
    simpa only [inside_swap, length_swap] using h

/-- For p > 0 and v > 0 the ball contains a b that is not zero: one coefficient on [0,1]. -/
theorem dyadicBall_nontrivial {p v : ℝ} (hp : 0 < p) (hv : 0 < v) :
    (fun I => if I = [] then v ^ (1/p) else 0) ∈ dyadicBall p v := by
  intro F hF
  have h0 : ∀ I, inside (fun I => if I = [] then v ^ (1/p) else 0) I =
      if I = [] then ENNReal.ofReal ((v ^ (1/p))^2) else 0 := fun I => by
    rw [inside, tsum_eq_single []]
    · simp
    · intro J hJ; simp [hJ]
  have h1 : ∀ I ∈ F, inside (fun I => if I = [] then v ^ (1/p) else 0) I ^ (p/2) *
      ENNReal.ofReal (((1/2)^I.length)^(1 - 3*p/2)) = if I = [] then ENNReal.ofReal v else 0 := fun I _ => by
    rw [h0]
    split_ifs with h
    · subst h
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hv.le,
        ← Real.rpow_mul hv.le]
      have : 1 / p * ((2:ℕ):ℝ) * (p / 2) = 1 := by push_cast; field_simp
      rw [this]; simp
    · rw [ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs <;> simp

end SampleTree
