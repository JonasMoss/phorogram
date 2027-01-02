import SampleTree.Ball
import SampleTree.Density.Lower

/-! # A class of densities with both conditions: f ≤ M and V_p(f) ≤ v, with dyadic intervals only -/

open MeasureTheory Set
noncomputable section
namespace SampleTree

variable {M p v : ℝ} {f : ℝ → ℝ}

/-- The densities f ≤ M with V_p(f) ≤ v. The sum runs over families of disjoint dyadic intervals, see `dyadicBall`. -/
def densityBall (M p v : ℝ) : Set (ℝ → ℝ) := {f | DensityLE M f ∧ haar f ∈ dyadicBall p v}

lemma swapAt_mem (I : Node) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : swapAt I x ∈ Ico (0:ℝ) 1 := by
  have h := len_pos I
  obtain ⟨h0, h1⟩ := start_mem I
  unfold swapAt
  split_ifs with c1 c2
  · exact ⟨by linarith [c1.1], by linarith [c1.2]⟩
  · exact ⟨by linarith [c2.1], by linarith [c2.2]⟩
  · exact hx

lemma join_halves (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : join 0 (half false f) (half true f) x = f x := by
  obtain ⟨h0, h1⟩ := hx
  unfold join half
  split_ifs with c1 c2
  · simp only [zero_add]; congr 1; ring
  · simp only [neg_zero, zero_add]; congr 1; ring
  · exact absurd ⟨by by_contra h; exact c1 ⟨h0, by linarith [not_le.1 h]⟩, h1⟩ c2

lemma avg_halves (hf : Bd f) : avg f = (avg (half false f) + avg (half true f)) / 2 := by
  obtain ⟨h1, h2⟩ := avg_half hf; linarith

/-- A swap keeps the mean, and permutes the steps up to their signs. -/
lemma swap_step (hf : Bd f) (I : Node) :
    avg (f ∘ swapAt I) = avg f ∧ ∀ J, |step J (f ∘ swapAt I)| = |step (swapHalves I J) f| := by
  induction I generalizing f with
  | nil =>
    have hs : Bd (f ∘ swapAt []) := hf.comp (swapAt_meas _)
    have e : ∀ x ∈ Ico (0:ℝ) 1, (f ∘ swapAt []) x = join 0 (half true f) (half false f) x := fun x hx => by
      rw [← join_swap_top]; exact (join_halves f (swapAt_mem [] hx)).symm
    have e1 : ∀ x ∈ Ico (0:ℝ) 1, half false (f ∘ swapAt []) x = 0 + half true f x := fun x hx => by
      rw [← join_left (t := 0) (c := half false f) hx]; exact e _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have e2 : ∀ x ∈ Ico (0:ℝ) 1, half true (f ∘ swapAt []) x = 0 + half false f x := fun x hx => by
      rw [← neg_zero, ← join_right (t := 0) (a := half true f) hx]; exact e _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have a1 : avg (half false (f ∘ swapAt [])) = avg (half true f) := avg_congr fun x hx => (e1 x hx).trans (zero_add _)
    have a2 : avg (half true (f ∘ swapAt [])) = avg (half false f) := avg_congr fun x hx => (e2 x hx).trans (zero_add _)
    refine ⟨by rw [avg_halves hs, avg_halves hf, a1, a2, add_comm], fun J => ?_⟩
    rcases J with _ | ⟨_ | _, J⟩
    · rw [swapHalves, step, step, a1, a2, ← abs_neg]; congr 1; ring
    · rw [swapHalves, step, step, step_congr e1 (hf.half _)]; rfl
    · rw [swapHalves, step, step, step_congr e2 (hf.half _)]; rfl
  | cons b I ih =>
    have hs : Bd (f ∘ swapAt (b :: I)) := hf.comp (swapAt_meas _)
    have key : ∀ b', ∀ x ∈ Ico (0:ℝ) 1, half b' (f ∘ swapAt (b :: I)) x =
        0 + (if b = b' then half b' f ∘ swapAt I else half b' f) x := fun b' x hx => by
      have hx1 : x/2 ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx2 : (x+1)/2 ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have e : ∀ y ∈ Ico (0:ℝ) 1, (f ∘ swapAt (b :: I)) y = (join 0 (half false f) (half true f) ∘ swapAt (b :: I)) y :=
        fun y hy => (join_halves f (swapAt_mem _ hy)).symm
      cases b <;> cases b' <;> simp only [half, reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      · rw [e _ hx1, join_swap_left, join_left hx]; rfl
      · rw [e _ hx2, join_swap_left, join_right hx, neg_zero]; rfl
      · rw [e _ hx1, join_swap_right, join_left hx]; rfl
      · rw [e _ hx2, join_swap_right, join_right hx, neg_zero]; rfl
    have hb : ∀ b', Bd (if b = b' then half b' f ∘ swapAt I else half b' f) := fun b' => by
      split_ifs
      · exact (hf.half _).comp (swapAt_meas _)
      · exact hf.half _
    have ha : ∀ b', avg (half b' (f ∘ swapAt (b :: I))) = avg (half b' f) := fun b' => by
      rw [avg_congr fun x hx => (key b' x hx).trans (zero_add _)]
      split_ifs
      · exact (ih (hf.half _)).1
      · rfl
    refine ⟨by rw [avg_halves hs, avg_halves hf, ha, ha], fun J => ?_⟩
    rcases J with _ | ⟨b', J⟩
    · rw [swapHalves, step, step, ha, ha]
    · rw [step, step_congr (key b') (hb b'), swapHalves]
      split_ifs
      · exact (ih (hf.half _)).2 J
      · rfl

lemma haar_swap (hf : Bd f) (I J : Node) : |haar (f ∘ swapAt I) J| = |haar f (swapHalves I J)| := by
  rw [haar_eq, haar_eq, abs_mul, abs_mul, (swap_step hf I).2, len, len, length_swap]

/-- The ball has both conditions. -/
theorem closed_densityBall (hM : 3/2 ≤ M) (hp : 0 ≤ p) : ClosedClass (densityBall M p v) where
  shrink f hf f' h1 _ h3 :=
    ⟨⟨h1.meas, h1.nonneg, fun x => (h1.le x).trans hM, h1.mass⟩, (closed_dyadicBall hp).shrink _ hf.2 _ h3⟩
  swap f hf I := by
    refine ⟨⟨hf.1.meas.comp (swapAt_meas I), fun x => hf.1.nonneg _, fun x => hf.1.le _, ?_⟩, ?_⟩
    · rw [← avg_eq, (swap_step hf.1.bd I).1, hf.1.avg]
    · exact (closed_dyadicBall hp).shrink _ ((closed_dyadicBall hp).swap _ hf.2 I) _ fun J => (haar_swap hf.1.bd I J).le

/-- All densities f ≤ M. -/
theorem closed_bounded (hM : 3/2 ≤ M) : ClosedClass {f | DensityLE M f} where
  shrink f _ f' h1 _ _ := ⟨h1.meas, h1.nonneg, fun x => (h1.le x).trans hM, h1.mass⟩
  swap f hf I := ⟨hf.meas.comp (swapAt_meas I), fun x => hf.nonneg _, fun x => hf.le _, by
    rw [← avg_eq, (swap_step hf.bd I).1, hf.avg]⟩

/-- The density that is 3/2 on [0,1/2) and 1/2 on [1/2,1). -/
def twoStep (x : ℝ) : ℝ := 1 + join (1/2) (fun _ => 0) (fun _ => 0) x

lemma twoStep_density (hM : 3/2 ≤ M) : DensityLE M twoStep ∧ ∀ x, 1/2 ≤ twoStep x := by
  have h : ∀ x, join (1/2) (fun _ => 0) (fun _ => 0) x ∈ Icc (-(1/2):ℝ) (1/2) :=
    join_mem (A := {0}) (C := {0}) ⟨by norm_num, by norm_num⟩ (fun _ => rfl) (fun _ => rfl)
      (by rintro _ rfl; constructor <;> norm_num) (by rintro _ rfl; constructor <;> norm_num)
  have hb : Bd (join (1/2) (fun _ => 0) (fun _ => 0)) := (Bd.const 0).join (.const 0) _
  refine ⟨⟨measurable_const.add hb.1, fun x => ?_, fun x => ?_, ?_⟩, fun x => ?_⟩
  · unfold twoStep; linarith [(h x).1]
  · unfold twoStep; linarith [(h x).2]
  · rw [← avg_eq]; unfold twoStep
    rw [avg_add (.const _) hb, avg_const, avg_join (.const 0) (.const 0) (avg_const 0) (avg_const 0), add_zero]
  · unfold twoStep; linarith [(h x).1]

lemma haar_twoStep : haar twoStep = fun I => if I = [] then 1/2 else 0 := by
  have hb : Bd (join (1/2) (fun _ => 0) (fun _ => 0)) := (Bd.const 0).join (.const 0) _
  have z : ∀ I, step I (fun _ => 0) = 0 := fun I => by simpa using step_smul 0 I fun _ => 0
  funext I
  rw [haar_eq, step_congr (f := twoStep) (t := 1) (fun _ _ => rfl) hb]
  rcases I with _ | ⟨_ | _, I⟩
  · rw [step_join_nil (.const 0) (.const 0) (avg_const 0) (avg_const 0)]; simp [len]
  · rw [step_join_left (.const 0), z]; simp
  · rw [step_join_right (.const 0), z]; simp

/-- The ball with p = 1 contains a density that is not uniform. -/
theorem twoStep_mem (hM : 3/2 ≤ M) : twoStep ∈ densityBall M 1 (1/2) :=
  ⟨(twoStep_density hM).1, by rw [haar_twoStep]; simpa using dyadicBall_nontrivial (p := 1) (v := 1/2) one_pos (by norm_num)⟩

end SampleTree
