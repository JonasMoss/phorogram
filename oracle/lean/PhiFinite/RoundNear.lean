module

public import PhiFinite.RoundSum
public import MeshExcess.UpperMean
import Mathlib.Tactic

/-! # One taxed knot against a second path, with the small tax

Lemma 2 of `oracle/notes/phi-law-finite.md`, the first step. This is `MeshExcess.compare_knot` for
the cost F_* with forbidden points. The path Z is `fresh k R g h`, and it has no tax at k.

* `fin_knot`: Lemma 1 for any three points at which the middle one is worth its price.
* `nearF`: the total length of the bins at the knots near k.
* `mass_compare`: the length of the bins at a taxed knot k of g is at most a constant times the
  length of the bins of Z near k. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e H : ℝ} {S : Set ℕ} {g Z : ℕ → ℝ} {i j k m p q R M : ℕ}

/-- The cost of a bin with the walls of S. -/
abbrev wallCost (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  finCost δ e (wall δ e S M g) g

theorem wallCost_measurable (δ e : ℝ) (S : Set ℕ) (M i j : ℕ) :
    Measurable fun g => wallCost δ e S M g i j :=
  finCost_measurable δ e (wall_measurable δ e S M) i j

/-- Lemma 1 at a point p between i and m. -/
theorem fin_knot (hδ : 0 < δ) (he : 0 < e) {b : ℕ → ℝ} (hb : 0 ≤ b p) (g : ℕ → ℝ) (h1 : i < p)
    (h2 : p < m) (h : finCost δ e b g i p + finCost δ e b g p m ≤ finCost δ e b g i m) :
    √e ≤ 2 * (δ * √δ) * (((p:ℝ) - i) * ((m:ℝ) - p)) ∧
    |MeshExcess.slope g p m - MeshExcess.slope g i p| ≤ 3/2 * (δ * √δ) * ((m:ℝ) - i) ∧
    1 / ((p:ℝ) - i) + 1 / ((m:ℝ) - p) ≤ 2 * (δ * √δ) * ((m:ℝ) - i) / √e := by
  have ha := len_pos h1
  have hB := len_pos h2
  have hη := unit_pos hδ
  have hs : 0 < √e := Real.sqrt_pos.2 he
  have hse : √e * √e = e := Real.mul_self_sqrt he.le
  unfold finCost baseCost at h
  unfold MeshExcess.slope
  set η := δ * √δ
  set w := √e
  have e1 : (m:ℝ) - i = ((p:ℝ) - i) + ((m:ℝ) - p) := by ring
  have e2 : psum g m - psum g i = (psum g p - psum g i) + (psum g m - psum g p) := by ring
  rw [e1, e2] at h
  rw [e1]
  set a := (p:ℝ) - i
  set c := (m:ℝ) - p
  set A := psum g p - psum g i
  set B := psum g m - psum g p
  have f1 := sub_nonneg.2 (flagF_le_one g i)
  have f2 := sub_nonneg.2 (flagF_le_one g m)
  have f3 := flagF_nonneg g p
  have f4 := flagF_nonneg g i
  have f5 := flagF_nonneg g m
  have h3 : a*c * ((B/c - A/a) / (a+c))^2 + e*(3/4 / (a*c)) ≤ η^2 * (a*c) / 4 + w*η := by
    refine knot_core he.le ha hB ?_
    have h4 : 0 ≤ w*η*(c*(1 - flagF g i) + a*(1 - flagF g m) + (a+c)*flagF g p) := by positivity
    linear_combination h + h4 + hb
  have hac : 0 < a*c := by positivity
  have hq : 0 ≤ a*c * ((B/c - A/a) / (a+c))^2 := by positivity
  have h5 : w ≤ 2*η*(a*c) := by
    by_contra hc
    push Not at hc
    have h6 : e*(3/4) ≤ (η^2 * (a*c) / 4 + w*η) * (a*c) := by
      rw [← div_le_iff₀ hac, mul_div_assoc]; linarith
    have h7 : 0 < η * (a*c) := by positivity
    nlinarith
  refine ⟨h5, ?_, ?_⟩
  · have h6 : ((B/c - A/a) / (a+c))^2 ≤ (3/2*η)^2 := by
      have h7 : a*c * ((B/c - A/a) / (a+c))^2 ≤ a*c * (3/2*η)^2 := by
        have h8 : 0 ≤ e*(3/4 / (a*c)) := by positivity
        have h9 : w*η ≤ 2*η*(a*c)*η := mul_le_mul_of_nonneg_right h5 hη.le
        linarith
      exact le_of_mul_le_mul_left h7 hac
    have h7 := abs_le_of_sq_le_sq h6 (by positivity)
    have h9 : 0 < a + c := by positivity
    rwa [abs_div, abs_of_pos h9, div_le_iff₀ h9] at h7
  · have h6 : 1/a + 1/c = (a+c)/(a*c) := by field_simp; ring
    rw [h6, div_le_div_iff₀ hac hs]
    have h7 : 0 < a + c := by positivity
    calc (a+c)*w ≤ (a+c)*(2*η*(a*c)) := by gcongr
      _ = _ := by ring

/-- Total length of the bins at the knots q with k - R < q ≤ k + R + 1. -/
def nearF (δ e : ℝ) (S : Set ℕ) (k R M : ℕ) (g : ℕ → ℝ) : ℝ :=
  MeshExcess.knotSum (wallCost δ e S M g)
    (fun i q j => if k < q + R ∧ q ≤ k + R + 1 then (j:ℝ) - i else 0) M

theorem nearF_nonneg (δ e : ℝ) (S : Set ℕ) (k R M : ℕ) (g : ℕ → ℝ) : 0 ≤ nearF δ e S k R M g := by
  refine MeshExcess.knotSum_nonneg fun i q j h1 h2 _ => ?_
  split_ifs
  · exact (len_pos (h1.trans h2)).le
  · exact le_rfl

theorem nearF_le (δ e : ℝ) (S : Set ℕ) (k R M : ℕ) (g : ℕ → ℝ) : nearF δ e S k R M g ≤ 2 * M := by
  refine le_trans (MeshExcess.knotSum_mono fun i q j h1 h2 _ => ?_)
    (knotSum_length (wallCost δ e S M g) M)
  split_ifs
  · exact le_rfl
  · exact (len_pos (h1.trans h2)).le

/-- The walls of two paths agree if the paths agree at both ends. -/
theorem wall_same (h1 : psum Z M = psum g M) (h2 : flagF Z 0 = flagF g 0)
    (h3 : flagF Z M = flagF g M) : wall δ e S M Z = wall δ e S M g := by
  funext l
  unfold wall finCost baseCost
  rw [h1, h2, h3, psum_zero, psum_zero]

/-- The numbers at one knot. -/
theorem near_const {w lam : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hl : 0 ≤ lam) :
    3*H*lam + 4*H^2*(lam/w) + w*lam ≤ w*(8/w^2*(1+H^2))*lam := by
  have h1 : w*(8/w^2*(1+H^2))*lam = 8*(1+H^2)*(lam/w) := by field_simp
  have h2 : lam ≤ lam/w := by rw [le_div_iff₀ hw]; nlinarith
  have h3 : w*lam ≤ lam := by nlinarith
  have h4 : 3*H ≤ 3*(1+H^2) := by nlinarith [sq_nonneg (H-1)]
  have h5 : 3*H*lam ≤ 3*(1+H^2)*(lam/w) :=
    (mul_le_mul_of_nonneg_right h4 hl).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h6 : 0 ≤ H^2*(lam/w) := by positivity
  rw [h1]
  linarith

/-- The chain of Z used for g. -/
theorem mass_up (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hR : R ≤ k) (hM : k + R + 1 < M)
    (hx : ∀ q, (q + R ≤ k ∨ k + R ≤ q) → psum Z q = psum g q)
    (hf : ∀ q, (q + R ≤ k ∨ k + R + 1 < q) → flagF Z q = flagF g q)
    (hd : ∀ q, |psum g q - psum Z q| ≤ H) :
    opt (wallCost δ e S M g) M ≤ opt (wallCost δ e S M Z) M +
      √e * (δ*√δ) * (8/e*(1+H^2) * nearF δ e S k R M Z) := by
  have hη := unit_pos hδ
  have hw : 0 < √e := Real.sqrt_pos.2 he
  have hw1 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have hwall : wall δ e S M Z = wall δ e S M g :=
    wall_same (hx M (.inr (by omega))) (hf 0 (.inl (by omega))) (hf M (.inr hM))
  let x (q : ℕ) : ℝ := psum g q - psum Z q
  let f (q : ℕ) : ℝ := flagF g q - flagF Z q
  let y (q : ℕ) : ℝ := 2 * x q ^ 2
  have x0 : x 0 = 0 := by simp only [x]; rw [hx 0 (Or.inl (by omega)), sub_self]
  have xM : x M = 0 := by simp only [x]; rw [hx M (Or.inr (by omega)), sub_self]
  have f0 : f 0 = 0 := by simp only [f]; rw [hf 0 (Or.inl (by omega)), sub_self]
  have fM : f M = 0 := by simp only [f]; rw [hf M (Or.inr hM), sub_self]
  have y0 : y 0 = 0 := by simp only [y, x0]; ring
  have yM : y M = 0 := by simp only [y, xM]; ring
  have hH : 0 ≤ H := (abs_nonneg _).trans (hd 0)
  set c := wallCost δ e S M Z with hc
  -- bin by bin
  have h1 : binSum c (wallCost δ e S M g) M ≤ binSum c (fun i j => c i j +
      (2 * (MeshExcess.slope Z i j * (x j - x i)) + (1 / ((j:ℝ) - i) * (y i + y j) +
        √e * (δ*√δ) * ((j:ℝ) - i) * (f i + f j)))) M := by
    refine binSum_mono fun i j h _ => ?_
    have h2 := len_pos h
    have e' : wallCost δ e S M g i j = c i j + (2 * (MeshExcess.slope Z i j * (x j - x i)) +
        ((x j - x i)^2 * (1 / ((j:ℝ) - i)) + √e * (δ*√δ) * ((j:ℝ) - i) * (f i + f j))) := by
      simp only [hc, wallCost, hwall, finCost, baseCost, MeshExcess.slope, x, f]
      field_simp; ring
    have h3 : (x j - x i)^2 ≤ y i + y j := by
      simp only [y]; nlinarith [sq_nonneg (x j + x i)]
    have h4 := mul_le_mul_of_nonneg_right h3 (one_div_pos.2 h2).le
    rw [e']; linarith
  rw [binSum_add, binSum_add, binSum_mul, binSum_add, binSum_self, sum_by_parts _ _ _ x0 xM,
    binSum_ends _ _ _ y0 yM, binSum_ends _ _ _ f0 fM] at h1
  -- knot by knot
  have h2 : MeshExcess.knotSum c (fun i q j =>
      (-2) * ((MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q) +
      (y q * (1 / ((q:ℝ) - i) + 1 / ((j:ℝ) - q)) +
        f q * (√e * (δ*√δ) * ((q:ℝ) - i) + √e * (δ*√δ) * ((j:ℝ) - q)))) M ≤
      MeshExcess.knotSum c (fun i q j => (√e * (δ*√δ) * (8/e*(1+H^2))) *
        (if k < q + R ∧ q ≤ k + R + 1 then (j:ℝ) - i else 0)) M := by
    refine MeshExcess.knotSum_mono' fun i q j hiq hqj _ ho => ?_
    obtain ⟨-, h4, h5⟩ := fin_knot hδ he (wall_nonneg hδ he Z q) Z hiq hqj ho
    have hl := len_pos (hiq.trans hqj)
    split_ifs with hw'
    · have hxq : |x q| ≤ H := hd q
      have h6 : -2 * ((MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q) ≤
          2 * (3/2*(δ*√δ)*((j:ℝ)-i) * H) := by
        have h7 : |(MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q| ≤
            3/2*(δ*√δ)*((j:ℝ)-i) * H := by
          rw [abs_mul]; exact mul_le_mul h4 hxq (abs_nonneg _) (by positivity)
        have := neg_abs_le ((MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q)
        linarith
      have h8 : y q ≤ 2*H^2 := by
        have : x q ^ 2 ≤ H^2 := by rw [← sq_abs (x q)]; exact pow_le_pow_left₀ (abs_nonneg _) hxq 2
        simp only [y]; linarith
      have h9 : y q * (1 / ((q:ℝ) - i) + 1 / ((j:ℝ) - q)) ≤
          2*H^2 * (2*(δ*√δ)*((j:ℝ)-i)/√e) := by
        refine mul_le_mul h8 h5 ?_ (by positivity)
        have := len_pos hiq; have := len_pos hqj; positivity
      have h10 : f q ≤ 1 := by
        have := flagF_le_one g q; have := flagF_nonneg Z q; simp only [f]; linarith
      have h11 : f q * (√e * (δ*√δ) * ((q:ℝ) - i) + √e * (δ*√δ) * ((j:ℝ) - q)) ≤
          √e * (δ*√δ) * ((j:ℝ) - i) := by
        have e' : √e * (δ*√δ) * ((q:ℝ) - i) + √e * (δ*√δ) * ((j:ℝ) - q) =
          √e * (δ*√δ) * ((j:ℝ) - i) := by ring
        rw [e']; exact mul_le_of_le_one_left (by positivity) h10
      have h12 := near_const (H := H) hw hw1 (show 0 ≤ δ*√δ*((j:ℝ)-i) by positivity)
      rw [Real.sq_sqrt he.le] at h12
      have e2 : 2*H^2 * (2*(δ*√δ)*((j:ℝ)-i)/√e) = 4*H^2*(δ*√δ*((j:ℝ)-i)/√e) := by ring
      rw [e2] at h9
      linarith
    · have hw'' : q + R ≤ k ∨ k + R + 1 < q := by omega
      have e1 : x q = 0 := by
        simp only [x]; rw [hx q (hw''.imp_right (by omega)), sub_self]
      have e2 : f q = 0 := by simp only [f]; rw [hf q hw'', sub_self]
      simp only [y, e1, e2]
      linarith
  rw [MeshExcess.knotSum_add, MeshExcess.knotSum_add, MeshExcess.knotSum_mul,
    MeshExcess.knotSum_mul] at h2
  have h3 := opt_le_binSum c (wallCost δ e S M g) M
  unfold nearF
  linarith

/-- A taxed knot k of g with neighbours i and j. -/
theorem mass_compare (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hR : R ≤ k)
    (hx : ∀ q, (q + R ≤ k ∨ k + R ≤ q ∨ q = k) → psum Z q = psum g q)
    (hf : ∀ q, (q + R ≤ k ∨ k + R + 1 < q) → flagF Z q = flagF g q)
    (hd : ∀ q, |psum g q - psum Z q| ≤ H) (h1 : flagF g k = 1) (h0 : flagF Z k = 0)
    {i j : ℕ} (hi : i + R ≤ k) (hj : k + R + 1 < j) (hjM : j ≤ M)
    (hb : ∀ f f' : ℕ → ℕ → ℝ, (∀ a b, a < b → b ≤ M → (b ≤ i ∨ j ≤ a) → f a b = f' a b) →
      binSum (wallCost δ e S M g) f M - binSum (wallCost δ e S M g) f' M =
        (f i k - f' i k) + (f k j - f' k j)) :
    (j:ℝ) - i ≤ 8/e*(1+H^2) * nearF δ e S k R M Z := by
  have hwall : wall δ e S M Z = wall δ e S M g :=
    wall_same (hx M (.inr (.inl (by omega)))) (hf 0 (.inl (by omega))) (hf M (.inr (by omega)))
  have h2 := mass_up (S := S) hδ he he1 hR (hj.trans_le hjM)
    (fun q hq => hx q (hq.imp_right Or.inl)) hf hd
  have h3 := opt_le_binSum (wallCost δ e S M g) (wallCost δ e S M Z) M
  have h4 := hb (wallCost δ e S M Z) (wallCost δ e S M g) fun a b hab _ h => by
    have ha : a + R ≤ k ∨ k + R + 1 < a := by omega
    have hb' : b + R ≤ k ∨ k + R + 1 < b := by omega
    unfold wallCost finCost baseCost
    rw [hwall, hx a (by omega), hx b (by omega), hf a ha, hf b hb']
  have e1 : wallCost δ e S M Z i k - wallCost δ e S M g i k =
      -(√e * (δ*√δ) * ((k:ℝ) - i)) := by
    unfold wallCost finCost baseCost
    rw [hwall, hx i (by omega), hx k (by omega), hf i (by omega), h1, h0]; ring
  have e2 : wallCost δ e S M Z k j - wallCost δ e S M g k j =
      -(√e * (δ*√δ) * ((j:ℝ) - k)) := by
    unfold wallCost finCost baseCost
    rw [hwall, hx j (by omega), hx k (by omega), hf j (by omega), h1, h0]; ring
  rw [e1, e2, binSum_self] at h4
  have hη : 0 < √e * (δ*√δ) := mul_pos (Real.sqrt_pos.2 he) (unit_pos hδ)
  refine le_of_mul_le_mul_left ?_ hη
  linarith

/-! ### The fresh path -/

theorem fresh_flagF {q : ℕ} (g h : ℕ → ℝ) (hq : q + R ≤ k ∨ k + R + 1 < q) :
    flagF (fresh k R g h) q = flagF g q := by
  have e1 : 1 ≤ q → fresh k R g h (q-1) = g (q-1) := fun h1 => by
    refine fresh_off _ _ ?_ ?_ <;> simp only [lblock, rblock, Finset.mem_Ico] <;> omega
  have e2 : 2 ≤ q → fresh k R g h (q-2) = g (q-2) := fun h1 => by
    refine fresh_off _ _ ?_ ?_ <;> simp only [lblock, rblock, Finset.mem_Ico] <;> omega
  have e3 : ((1 ≤ q ∧ 8 < |fresh k R g h (q-1)|) ∨
      (Odd q ∧ 2 ≤ q ∧ 8 < |fresh k R g h (q-2)|)) ↔
      ((1 ≤ q ∧ 8 < |g (q-1)|) ∨ (Odd q ∧ 2 ≤ q ∧ 8 < |g (q-2)|)) := by
    refine or_congr (and_congr_right fun h1 => by rw [e1 h1])
      (and_congr_right fun _ => and_congr_right fun h1 => by rw [e2 h1])
  unfold flagF
  simp only [e3]

/-- Length of the two bins at k, or 0. -/
def lenF (δ e : ℝ) (S : Set ℕ) (k M : ℕ) (g : ℕ → ℝ) : ℝ :=
  MeshExcess.knotSum (wallCost δ e S M g) (fun i q j => if q = k then (j:ℝ) - i else 0) M

theorem lenF_nonneg (δ e : ℝ) (S : Set ℕ) (k M : ℕ) (g : ℕ → ℝ) : 0 ≤ lenF δ e S k M g := by
  refine MeshExcess.knotSum_nonneg fun i q j h1 h2 _ => ?_
  split_ifs
  · exact (len_pos (h1.trans h2)).le
  · exact le_rfl

theorem lenF_le (δ e : ℝ) (S : Set ℕ) (k M : ℕ) (g : ℕ → ℝ) : lenF δ e S k M g ≤ 2 * M := by
  refine le_trans (MeshExcess.knotSum_mono fun i q j h1 h2 _ => ?_)
    (knotSum_length (wallCost δ e S M g) M)
  split_ifs
  · exact le_rfl
  · exact (len_pos (h1.trans h2)).le

/-- If the bins at k are not too long, they are not too short. -/
theorem fin_room {Λ : ℝ} (hδ : 0 < δ) (he : 0 < e) (hΛ : 2*(δ*√δ)*Λ*(R+2) ≤ √e) (g : ℕ → ℝ)
    {i j : ℕ} (h1 : i < k) (h2 : k < j) (hl : (j:ℝ) - i ≤ Λ)
    (ho : wallCost δ e S M g i k + wallCost δ e S M g k j ≤ wallCost δ e S M g i j) :
    i + R < k ∧ k + R + 1 < j := by
  obtain ⟨h3, -, -⟩ := fin_knot hδ he (wall_nonneg hδ he g k) g h1 h2 ho
  have hη := unit_pos hδ
  have ha := len_pos h1
  have hb := len_pos h2
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  set η := δ*√δ
  have key (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ Λ) (h : √e ≤ 2*η*(a*b)) :
      (R:ℝ) + 2 ≤ a := by
    by_contra hc
    push Not at hc
    have h4 : 2*η*(a*b) ≤ 2*η*(a*Λ) := by
      have : a*b ≤ a*Λ := mul_le_mul_of_nonneg_left (by linarith) ha.le
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h5 : a*(2*η*Λ) < (R+2)*(2*η*Λ) := by
      refine mul_lt_mul_of_pos_right hc ?_
      have : 0 < Λ := by linarith
      positivity
    linarith
  have h4 := key _ _ ha hb (by linarith) h3
  have h5 := key _ _ hb ha (by linarith) (by rw [mul_comm ((j:ℝ) - k)]; exact h3)
  constructor
  · have : (i:ℝ) + R < k := by linarith
    exact_mod_cast this
  · have : (k:ℝ) + R + 1 < j := by linarith
    exact_mod_cast this

/-- The comparison with the fresh path. -/
theorem mass_fresh {Λ : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : 2*(δ*√δ)*Λ*(R+2) ≤ √e) (hR : R ≤ k) (g h : ℕ → ℝ)
    (hl : lenF δ e S k M g ≤ Λ) (h1 : flagF g k = 1) (h0 : flagF (fresh k R g h) k = 0) :
    lenF δ e S k M g ≤ 8/e*(1 + 2*R * (wsq k R (fresh k R h g) + wsq k R h)) *
      nearF δ e S k R M (fresh k R g h) := by
  have hw : 0 ≤ 2*R * (wsq k R (fresh k R h g) + wsq k R h) := by
    have := wsq_nonneg k R (fresh k R h g)
    have := wsq_nonneg k R h
    positivity
  rcases knot_cases (wallCost δ e S M g) k M with h2 | ⟨i, j, h2, h3, h4, h5, h6, h7⟩
  · rw [lenF, h2 fun i _ j => (j:ℝ) - i]
    exact mul_nonneg (by positivity) (nearF_nonneg _ _ _ _ _ _ _)
  · have e' : lenF δ e S k M g = (j:ℝ) - i := h6 fun i _ j => (j:ℝ) - i
    rw [e'] at hl ⊢
    obtain ⟨h8, h9⟩ := fin_room hδ he hΛ g h2 h3 hl h5
    have h10 := mass_compare (S := S)
      (H := √(2*R * (wsq k R (fresh k R h g) + wsq k R h))) hδ he he1 hR
      (fun q hq => by
        rcases hq with hq | hq | rfl
        · exact fresh_psum_low g h hq
        · exact fresh_psum_high g h hR hq
        · exact fresh_psum_mid g h hR)
      (fun q hq => fresh_flagF g h hq)
      (fun q => Real.abs_le_sqrt (fresh_dist g h hR q)) h1 h0 h8.le h9 h4 h7
    rwa [Real.sq_sqrt hw] at h10

end OracleCount.PhiFinite
