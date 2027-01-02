import NoLog.Square
import NoLog.Tree
import Survey.RoughRate

/-! # The roughness of f² on the dyadic intervals

`rel g I` is the standard deviation of g on I, divided by |I|. With g = f² it bounds the step of f at I times the mean of f
over I (`step_height`), and the sum of |I| rel^p over disjoint dyadic intervals is at most V_p (`vsup_le`). The energy of f
below the intervals of length 2^(-N) is at most the sum of their |I|² rel (`rest_le`). -/

open MeasureTheory Set
noncomputable section
namespace NoLog
open SampleTree Survey

/-- The standard deviation of g on I, divided by |I|. -/
def rel (g : ℝ → ℝ) (I : Node) : ℝ := spread g (start I) (start I + len I) / len I

variable {f g : ℝ → ℝ}

lemma rel_nonneg (g : ℝ → ℝ) (I : Node) : 0 ≤ rel g I := div_nonneg (Real.sqrt_nonneg _) (len_pos I).le

lemma spread_cons (g : ℝ → ℝ) (c : Bool) (I : Node) : spread g (start (c :: I)) (start (c :: I) + len (c :: I)) =
    spread (half c g) (start I) (start I + len I) := by
  have h := (len_pos I).ne'
  have e : start (c :: I) + len (c :: I) = ((if c then 1 else 0) + (start I + len I))/2 := by rw [start, len_cons]; ring
  have em : mean (half c g) (start I) (start I + len I) = mean g (start (c :: I)) (start (c :: I) + len (c :: I)) := by
    rw [mean, mean, half_integral, e, start]; field_simp; ring_nf
  rw [spread, spread, em]
  set M := mean g (start (c :: I)) (start (c :: I) + len (c :: I))
  have e2 : ∀ x, (half c g x - M)^2 = half c (fun x => (g x - M)^2) x := fun x => by cases c <;> rfl
  simp only [e2]
  generalize (fun x => (g x - M)^2) = φ
  rw [half_integral, e, start]; congr 1; field_simp; ring_nf

lemma spread_nil (g : ℝ → ℝ) : spread g (start []) (start [] + len []) = √(res 0 g) := by
  simp [spread, mean, res, avg_eq, start, len]

/-- f ≥ 0, and f and f² are square integrable. -/
structure Four (f : ℝ → ℝ) : Prop where
  two : Sq f
  four : Sq fun x => f x ^ 2
  nonneg : ∀ x, 0 ≤ f x

lemma Four.half (h : Four f) (c : Bool) : Four (half c f) := by
  refine ⟨h.two.half c, ?_, ?_⟩
  · have := h.four.half c; cases c <;> exact this
  · cases c <;> exact fun x => h.nonneg _

lemma res_step (h : Sq f) : step [] f ^ 2 ≤ res 0 f := by
  have h1 := loss_eq 1 h (avg f) 0
  have h2 := dev h (avg f)
  have h3 := res_nonneg 1 f
  have e : (fun x => (avg f + ∑ I ∈ words 1, (0 : Node → ℝ) I * wave I x - f x)^2) = fun x => (f x - avg f)^2 := by
    funext x; simp; ring
  rw [e, h2] at h1
  simp [words, len] at h1; linarith

/-- **Two bounds by the spread of f²**, on [0,1]. -/
lemma top_bounds (h : Four f) : |step [] f| * avg f ≤ √(res 0 fun x => f x ^ 2) ∧ res 0 f ≤ √(res 0 fun x => f x ^ 2) := by
  have hA : 0 ≤ avg f := avg_nonneg h.nonneg
  have h0 := res_nonneg 0 f
  have h1 := dev h.two 0
  simp only [sub_zero] at h1
  set a := √(avg fun x => f x ^ 2) with ha
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have a2 : a^2 = avg fun x => f x ^ 2 := Real.sq_sqrt (by rw [h1]; positivity)
  have h2 := dev h.two a
  have h3 : ∀ x, f x ^ 2 - a^2 = (f x - a) * (f x + a) := fun x => by ring
  have i4 : Integrable (fun x => (f x ^ 2 - a^2)^2) unit := (h.four.sub (.const (a^2))).int_sq
  have e : res 0 (fun x => f x ^ 2) = avg fun x => (f x ^ 2 - a^2)^2 := by rw [res, a2]
  have h4 : res 0 f ≤ avg fun x => (f x - a)^2 := by rw [h2]; linarith [sq_nonneg (avg f - a)]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs, e]
    have h5 : a^2 * avg (fun x => (f x - a)^2) ≤ avg fun x => (f x ^ 2 - a^2)^2 := by
      rw [← avg_smul]
      refine integral_mono ((h.two.sub (.const a)).int_sq.const_mul _) i4 fun x => ?_
      have hf := h.nonneg x
      change a^2 * (f x - a)^2 ≤ (f x ^ 2 - a^2)^2
      rw [h3, mul_pow, mul_comm]
      gcongr; linarith
    have h6 : avg f ^ 2 ≤ a^2 := by rw [a2, h1]; linarith
    have h7 := (res_step h.two).trans h4
    have h8 := (sq_nonneg _).trans h7
    calc step [] f ^ 2 * avg f ^ 2 ≤ avg (fun x => (f x - a)^2) * a^2 := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h5
  · refine Real.le_sqrt_of_sq_le ?_
    rw [e]
    have i3 : Integrable (fun x => |f x ^ 2 - a^2|) unit := (h.four.sub (.const (a^2))).int.abs
    have h5 : avg (fun x => (f x - a)^2) ≤ avg fun x => |f x ^ 2 - a^2| := by
      refine integral_mono (h.two.sub (.const a)).int_sq i3 fun x => ?_
      have hf := h.nonneg x
      change (f x - a)^2 ≤ |f x ^ 2 - a^2|
      rw [h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ f x + a), ← sq_abs, sq]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have s : Sq fun x => |f x ^ 2 - a^2| := ⟨(h.four.sub (.const (a^2))).1.abs, (h.four.sub (.const (a^2))).2.abs⟩
    have h6 := dev s 0
    simp only [sub_zero, sq_abs] at h6
    have h7 := res_nonneg 0 fun x => |f x ^ 2 - a^2|
    calc res 0 f ^ 2 ≤ avg (fun x => |f x ^ 2 - a^2|) ^ 2 := by gcongr; exact h4.trans h5
      _ ≤ _ := by rw [h6]; linarith

lemma half_sq (c : Bool) (f : ℝ → ℝ) : half c (fun x => f x ^ 2) = fun x => half c f x ^ 2 := by cases c <;> rfl

/-- The mean times the step is at most the spread of f². -/
theorem step_height (h : Four f) (I : Node) : |step I f| * height f I ≤ rel (fun x => f x ^ 2) I * len I := by
  rw [rel, div_mul_cancel₀ _ (len_pos I).ne']
  induction I generalizing f with
  | nil => rw [spread_nil, height_nil]; exact (top_bounds h).1
  | cons c I ih => rw [spread_cons, half_sq, height_cons, step]; exact ih (h.half c)

/-- The sum over the intervals of length 2^(-N). -/
def level : ℕ → (Node → ℝ) → ℝ
  | 0, φ => φ []
  | N + 1, φ => level N (fun I => φ (false :: I)) + level N fun I => φ (true :: I)

lemma level_mono (N : ℕ) {φ ψ : Node → ℝ} (h : ∀ I, I.length = N → φ I ≤ ψ I) : level N φ ≤ level N ψ := by
  induction N generalizing φ ψ with
  | zero => exact h _ rfl
  | succ N ih => exact add_le_add (ih fun I hI => h _ (by simp [hI])) (ih fun I hI => h _ (by simp [hI]))

lemma level_mul (N : ℕ) (c : ℝ) (φ : Node → ℝ) : level N (fun I => c * φ I) = c * level N φ := by
  induction N generalizing φ with
  | zero => rfl
  | succ N ih => rw [level, level, ih fun I => φ (false :: I), ih fun I => φ (true :: I)]; ring

lemma level_add (N : ℕ) (φ ψ : Node → ℝ) : level N (fun I => φ I + ψ I) = level N φ + level N ψ := by
  induction N generalizing φ ψ with
  | zero => rfl
  | succ N ih =>
    rw [level, level, level, ih (fun I => φ (false :: I)) fun I => ψ (false :: I), ih (fun I => φ (true :: I)) fun I => ψ (true :: I)]
    ring

lemma level_len (N : ℕ) : level N len = 1 := by
  induction N with
  | zero => simp [level, len]
  | succ N ih =>
    have e : ∀ c, (fun I => len (c :: I)) = fun I => 1/2 * len I := fun c => by funext I; rw [len_cons]; ring
    rw [level, e, e, level_mul, ih]; norm_num

lemma level_le_vsup (N : ℕ) (φ : Node → ℝ) : level N φ ≤ vsup (N+1) φ := by
  induction N generalizing φ with
  | zero => exact le_max_left _ _
  | succ N ih => exact (add_le_add (ih _) (ih _)).trans (le_max_right _ _)

/-- **The energy below a level.** -/
theorem rest_le (N : ℕ) (h : Four f) : res N f ≤ level N fun I => len I * (len I * rel (fun x => f x ^ 2) I) := by
  have e : ∀ (g : ℝ → ℝ) I, len I * rel g I = spread g (start I) (start I + len I) := fun g I => by
    rw [rel, mul_div_cancel₀ _ (len_pos I).ne']
  simp only [e]
  induction N generalizing f with
  | zero => rw [level, spread_nil]; simpa [len] using (top_bounds h).2
  | succ N ih =>
    have e : ∀ c, (fun I => len (c :: I) * spread (fun x => f x ^ 2) (start (c :: I)) (start (c :: I) + len (c :: I))) =
        fun I => 1/2 * (len I * spread (fun x => half c f x ^ 2) (start I) (start I + len I)) := fun c => by
      funext I; rw [spread_cons, half_sq, len_cons]; ring
    rw [res, level, e, e, level_mul, level_mul]
    linarith [ih (h.half false), ih (h.half true)]

lemma apart_le {I J : Node} (h : Apart I J) : start I + len I ≤ start J ∨ start J + len J ≤ start I := by
  induction I generalizing J with
  | nil => exact absurd List.nil_prefix h.1
  | cons c I ih =>
    rcases J with _ | ⟨d, J⟩
    · exact absurd List.nil_prefix h.2
    have a1 := start_mem I; have a2 := start_mem J
    rw [start, start, len_cons, len_cons]
    by_cases hcd : c = d
    · subst hcd
      have : Apart I J := by simpa [Apart, List.cons_prefix_cons] using h
      rcases ih this with h | h
      · left; linarith
      · right; linarith
    · cases c <;> cases d <;> simp at hcd ⊢
      · left; linarith
      · right; linarith

/-- **Disjoint dyadic intervals** have a sum of at most V. -/
theorem vsup_le {p V : ℝ} (hV : ∀ S, Disjoint01 S → roughSum p g S ≤ V) (N : ℕ) :
    vsup N (fun I => (1/2:ℝ)^I.length * rel g I ^ p) ≤ V := by
  classical
  obtain ⟨S, hS, e⟩ := vsup_eq N fun I => (1/2:ℝ)^I.length * rel g I ^ p
  rw [e]
  have sep : ∀ I ∈ S, ∀ J ∈ S, I ≠ J → Disjoint (Ioc (start I) (start I + len I)) (Ioc (start J) (start J + len J)) :=
    fun I hI J hJ hne => by
      rw [Ioc_disjoint_Ioc]
      rcases apart_le (hS hI hJ hne) with h | h
      · exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
      · exact (min_le_right _ _).trans (h.trans (le_max_left _ _))
  have inj : Set.InjOn (fun I => (start I, start I + len I)) (S : Set Node) := fun I hI J hJ hIJ => by
    by_contra hne
    have h1 := sep I hI J hJ hne
    obtain ⟨e1, e2⟩ := Prod.mk.inj hIJ
    rw [← e2, ← e1, disjoint_self] at h1
    have := len_pos I
    exact (Set.nonempty_Ioc.2 (by linarith)).ne_empty h1
  have h1 := hV (S.image fun I => (start I, start I + len I)) ⟨fun Q hQ => by
      obtain ⟨I, -, rfl⟩ := Finset.mem_image.1 hQ
      have := start_mem I; have := len_pos I
      exact ⟨by linarith, by simp; linarith, by linarith⟩, fun Q hQ Q' hQ' hne => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      exact sep I hI J hJ fun e => hne (by rw [e])⟩
  rw [roughSum, Finset.sum_image inj] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) h1
  simp only [add_sub_cancel_left]
  rw [mul_comm]; rfl

end NoLog
