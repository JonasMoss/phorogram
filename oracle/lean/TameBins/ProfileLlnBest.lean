module

public import TameBins.ProfileLlnBlock
public import TameBins.ProfileStable
public import TameBins.ProfileBlock
public import TameBins.ProfileTieMain
import Mathlib.Tactic

/-!
# The law of large numbers: the best list of a stretch

A site is local if it lies in the stretch `(0, L]`, not close to the ends, with guards up to the
ends of the stretch. `Best` is the best list of the model between the first and the last local
site. `Z` counts its entries. `Z` is a measurable function of the gaps, and it is at most the
number of points.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)
open TameBins.Sparse (num)

variable {S : ℝ → ℝ} {Ξ Ξ' : Set ℝ} {σ σ' : ℝ} {cs cs' : List ℕ} {N N' K : ℕ} {x x' : ℕ → ℝ}
  {G s L : ℕ} {lam : ℝ}

/-! ### The best list is unique -/

theorem pack_congr (h : ∀ k ≤ N, x k = x' k) : ∀ {P : List (ℕ × ℝ × ℝ)} {K : ℕ} {t s : ℝ},
    Pack x N s K t P → Pack x' N s K t P
  | [], _, _, _, hP => hP
  | (c, l, r) :: P, K, t, s, hP => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
    refine ⟨h1, h2, h3, h4, ?_, ?_, fun hc => ?_, pack_congr h h8⟩
    · rwa [← h _ (by omega)]
    · rwa [← h _ (by omega)]
    · rw [← h _ (by omega)]; exact h7 hc

theorem pack₀_congr (h : ∀ k ≤ N, x k = x' k) {P : List (ℕ × ℝ × ℝ)} (hP : Pack₀ x N P) :
    Pack₀ x' N P := by
  have := pack_congr h hP
  rwa [h 0 (Nat.zero_le _), h N le_rfl] at this

theorem onlyBest_congr (h : ∀ k ≤ N, x k = x' k) (hx : OnlyBest S x N cs) : OnlyBest S x' N cs := by
  obtain ⟨P, g, hg, h1, h2, h3⟩ := hx
  exact ⟨P, g, hg, pack₀_congr h h1, h2, fun Q hQ =>
    h3 Q (pack₀_congr (fun k hk => (h k hk).symm) hQ)⟩

theorem onlyBest_unique (h : OnlyBest S x N cs) (h' : OnlyBest S x N cs') : cs = cs' := by
  obtain ⟨P, g, hg, h1, h2, h3⟩ := h
  obtain ⟨P', g', hg', h1', h2', h3'⟩ := h'
  by_contra hne
  have a := h3 P' h1' (by rw [h2']; exact fun e => hne e.symm)
  have b := h3' P h1 (by rw [h2]; exact hne)
  linarith

theorem points_ncard (h : Points Ξ σ σ' N x) : (Ξ ∩ Icc σ σ').ncard = N + 1 := by
  rw [← h.image, h.strict.injOn.ncard_image, ← Finset.coe_Iic, ncard_coe_finset, Nat.card_Iic]

theorem points_unique (h : Points Ξ σ σ' N x) (h' : Points Ξ σ σ' N' x') :
    N = N' ∧ ∀ k ≤ N, x k = x' k := by
  have e : N = N' := by have := points_ncard h; have := points_ncard h'; omega
  subst e
  refine ⟨rfl, ?_⟩
  have hf : (Ξ ∩ Icc σ σ').Finite := finite_of_ncard_pos (by rw [points_ncard h]; omega)
  have hc : hf.toFinset.card = N + 1 := by rw [← ncard_eq_toFinset_card _ hf, points_ncard h]
  have key : ∀ y, Points Ξ σ σ' N y → (fun i : Fin (N + 1) => y i) = hf.toFinset.orderEmbOfFin hc :=
    fun y hy => Finset.orderEmbOfFin_unique hc
      (fun i => hf.mem_toFinset.2 (hy.image.subset ⟨i, by simp; omega, rfl⟩))
      fun i j hij => hy.strict (by simp; omega) (by simp; omega) hij
  intro k hk
  exact congrFun ((key x h).trans (key x' h').symm) ⟨k, by omega⟩

theorem between_iff (h : Points Ξ σ σ' N x) :
    Between S Ξ σ σ' cs ↔ 1 ≤ N ∧ OnlyBest S x N cs := by
  constructor
  · rintro ⟨N', x', h1, h2, h3⟩
    obtain ⟨rfl, e⟩ := points_unique h2 h
    exact ⟨h1, onlyBest_congr e h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨N, x, h1, h, h2⟩

theorem between_unique (h : Between S Ξ σ σ' cs) (h' : Between S Ξ σ σ' cs') : cs = cs' := by
  obtain ⟨N, x, h1, h2, h3⟩ := h
  exact onlyBest_unique h3 ((between_iff h2).1 h').2

theorem points_congr (e : Ξ ∩ Icc σ σ' = Ξ' ∩ Icc σ σ') (h : Points Ξ σ σ' N x) :
    Points Ξ' σ σ' N x := ⟨h.strict, h.image.trans e, h.first, h.last⟩

theorem between_congr (e : Ξ ∩ Icc σ σ' = Ξ' ∩ Icc σ σ') (h : Between S Ξ σ σ' cs) :
    Between S Ξ' σ σ' cs := by
  obtain ⟨N, x, h1, h2, h3⟩ := h
  exact ⟨N, x, h1, points_congr e h2, h3⟩

/-- The entries of the best list. -/
theorem between_sum (h : Between S Ξ σ σ' cs) :
    1 ≤ cs.sum ∧ cs.sum + 1 = (Ξ ∩ Icc σ σ').ncard ∧ ∀ c ∈ cs, 1 ≤ c := by
  obtain ⟨N, x, h1, h2, P, g, hg, h3, rfl, -⟩ := h
  obtain ⟨h4, h5⟩ := Blk.pack_sum h3
  rw [points_ncard h2]
  exact ⟨by omega, by omega, h5⟩

/-! ### Counts of a list -/

/-- All entries for `k = 0`, and the entries `k` for `k ≥ 1`. -/
def size (k : ℕ) (cs : List ℕ) : ℕ := if k = 0 then cs.length else cs.count k

theorem size_le (h : ∀ c ∈ cs, 1 ≤ c) (k : ℕ) : size k cs ≤ cs.sum := by
  have h1 : cs.length ≤ cs.sum := by
    simpa using List.length_nsmul_le_sum cs 1 h
  unfold size
  split_ifs
  · exact h1
  · exact List.count_le_length.trans h1

/-- Few entries are larger than `K`. -/
theorem size_sum (h : ∀ c ∈ cs, 1 ≤ c) (K : ℕ) :
    ∑ k ∈ Finset.range K, size (k + 1) cs ≤ size 0 cs ∧
    (K + 1) * (size 0 cs - ∑ k ∈ Finset.range K, size (k + 1) cs) ≤ cs.sum := by
  simp only [size, Nat.succ_ne_zero, ite_false, ite_true]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons, List.sum_cons, beq_iff_eq]
    have e : ∑ k ∈ Finset.range K, (if c = k + 1 then 1 else 0) = if c ≤ K then 1 else 0 := by
      split_ifs with hK
      · rw [Finset.sum_eq_single (c - 1) (fun k _ hk => ite_eq_right (by omega))
          (fun hk => absurd (Finset.mem_range.2 (by omega)) hk)]
        exact ite_eq_left (by omega)
      · exact Finset.sum_eq_zero fun k hk => ite_eq_right (by have := Finset.mem_range.1 hk; omega)
    rw [e]
    set a := ∑ k ∈ Finset.range K, List.count (k + 1) cs
    split_ifs with hK
    · refine ⟨by omega, ?_⟩
      rw [show cs.length + 1 - (a + 1) = cs.length - a by omega]; omega
    · refine ⟨by omega, ?_⟩
      rw [show cs.length + 1 - (a + 0) = cs.length - a + 1 by omega, mul_add]; omega

/-! ### Local sites -/

/-- A local site of the stretch `(0, L]`, at the distance `s` from the ends at least. -/
def Loc (G s L : ℕ) (Ξ : Set ℝ) (b : ℕ) : Prop :=
  s ≤ b ∧ b + 2 * G + 1 + s ≤ L ∧ Site G b (L - (b + 2 * G + 1)) Ξ b

/-- `b` and `b'` are the first and the last local site. -/
def Ends (G s L : ℕ) (Ξ : Set ℝ) (b b' : ℕ) : Prop :=
  Loc G s L Ξ b ∧ (∀ c < b, ¬Loc G s L Ξ c) ∧ Loc G s L Ξ b' ∧ (∀ c, b' < c → ¬Loc G s L Ξ c) ∧
    b + 2 * G + 1 ≤ b'

/-- `cs` is the best list between the points of the first and the last local site. -/
def Best (G s L : ℕ) (lam : ℝ) (Ξ : Set ℝ) (cs : List ℕ) : Prop :=
  ∃ b b' : ℕ, Ends G s L Ξ b b' ∧ ∃ σ ∈ Ξ ∩ Ioc (b + G : ℝ) (b + G + 1),
    ∃ σ' ∈ Ξ ∩ Ioc (b' + G : ℝ) (b' + G + 1), Between (model lam) Ξ σ σ' cs

theorem ends_unique {b b' c c' : ℕ} (h : Ends G s L Ξ b b') (h' : Ends G s L Ξ c c') :
    b = c ∧ b' = c' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  obtain ⟨g1, g2, g3, g4, -⟩ := h'
  constructor
  · rcases Nat.lt_trichotomy b c with H | H | H
    · exact absurd h1 (g2 _ H)
    · exact H
    · exact absurd g1 (h2 _ H)
  · rcases Nat.lt_trichotomy b' c' with H | H | H
    · exact absurd g3 (h4 _ H)
    · exact H
    · exact absurd h3 (g4 _ H)

theorem site_unique {l r b : ℕ} (h : Site G l r Ξ b) (h1 : σ ∈ Ξ ∩ Ioc (b + G : ℝ) (b + G + 1))
    (h2 : σ' ∈ Ξ ∩ Ioc (b + G : ℝ) (b + G + 1)) : σ = σ' := by
  obtain ⟨a, ha⟩ := ncard_eq_one.1 h.one
  rw [ha] at h1 h2
  exact h1.trans h2.symm

theorem best_unique (h : Best G s L lam Ξ cs) (h' : Best G s L lam Ξ cs') : cs = cs' := by
  obtain ⟨b, b', he, σ, h1, σ', h2, h3⟩ := h
  obtain ⟨c, c', he', τ, g1, τ', g2, g3⟩ := h'
  obtain ⟨rfl, rfl⟩ := ends_unique he he'
  obtain rfl := site_unique he.1.2.2 h1 g1
  obtain rfl := site_unique he.2.2.1.2.2 h2 g2
  exact between_unique h3 g3

open Classical in
/-- The number of entries `k` of the best list. -/
def Z (G s L k : ℕ) (lam : ℝ) (Ξ : Set ℝ) : ℕ :=
  if h : ∃ cs, Best G s L lam Ξ cs then size k h.choose else 0

theorem Z_eq (h : Best G s L lam Ξ cs) (k : ℕ) : Z G s L k lam Ξ = size k cs := by
  have h' : ∃ cs, Best G s L lam Ξ cs := ⟨cs, h⟩
  rw [Z, dite_eq_left h', best_unique h'.choose_spec h]

theorem Z_zero (h : ¬∃ cs, Best G s L lam Ξ cs) (k : ℕ) : Z G s L k lam Ξ = 0 := dite_eq_right h

theorem best_sum (hf : Ξ.Finite) (h : Best G s L lam Ξ cs) :
    cs.sum ≤ Ξ.ncard ∧ ∀ c ∈ cs, 1 ≤ c := by
  obtain ⟨b, b', he, σ, h1, σ', h2, h3⟩ := h
  obtain ⟨-, h4, h5⟩ := between_sum h3
  have := ncard_le_ncard (inter_subset_left (s := Ξ) (t := Icc σ σ')) hf
  exact ⟨by omega, h5⟩

theorem Z_le (hf : Ξ.Finite) (k : ℕ) : Z G s L k lam Ξ ≤ Ξ.ncard := by
  by_cases h : ∃ cs, Best G s L lam Ξ cs
  · obtain ⟨cs, h⟩ := h
    obtain ⟨h1, h2⟩ := best_sum hf h
    rw [Z_eq h]
    exact (size_le h2 k).trans h1
  · rw [Z_zero h]; exact Nat.zero_le _

theorem Z_sum (hf : Ξ.Finite) (K : ℕ) :
    |(Z G s L 0 lam Ξ : ℝ) - ∑ k ∈ Finset.range K, (Z G s L (k + 1) lam Ξ : ℝ)| ≤
      Ξ.ncard / (K + 1) := by
  by_cases h : ∃ cs, Best G s L lam Ξ cs
  · obtain ⟨cs, h⟩ := h
    obtain ⟨h1, h2⟩ := best_sum hf h
    obtain ⟨h3, h4⟩ := size_sum h2 K
    simp only [Z_eq h]
    rw [← Nat.cast_sum, ← Nat.cast_sub h3, Nat.abs_cast, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h4.trans h1
  · simp only [Z_zero h]; simp; positivity

end TameBins.Profile.Lln
