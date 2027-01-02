import SampleTree.Density.Terms
import SampleTree.Density.Hide
import SampleTree.Density.Parseval

/-! # A lattice step function near the best one on a tree

Every step of f on a tree T is rounded to the lattice, and nodes of T at scales shorter than about 1/(nM) are dropped. This
costs at most 2M/n for each node. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SampleTree

/-- The part of a tree in one half. -/
def branch (c : Bool) (T : Finset Node) : Finset Node := T.preimage (c :: ·) (by simp)

lemma mem_branch {c : Bool} {T : Finset Node} {I : Node} : I ∈ branch c T ↔ c :: I ∈ T := by simp [branch]

lemma IsTree.branch {T : Finset Node} (hT : IsTree T) (c : Bool) : IsTree (branch c T) := fun I hI J hJ =>
  mem_branch.2 (hT _ (mem_branch.1 hI) _ (by simpa using hJ))

lemma IsTree.root {T : Finset Node} (hT : IsTree T) (h : T.Nonempty) : [] ∈ T := by
  obtain ⟨I, hI⟩ := h; exact hT I hI [] List.nil_prefix

lemma card_split {T : Finset Node} (h : [] ∈ T) : T.card = 1 + ((branch false T).card + (branch true T).card) := by
  have e : T = insert [] ((branch false T).image (false :: ·) ∪ (branch true T).image (true :: ·)) := by
    ext I; rcases I with _ | ⟨_ | _, I⟩ <;> simp [mem_branch, h]
  conv_lhs => rw [e]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
    Finset.card_image_of_injective _ fun _ _ => by simp, Finset.card_image_of_injective _ fun _ _ => by simp]
  ring

/-- The bias of the tree T. -/
def bias (f : ℝ → ℝ) (T : Finset Node) : ℝ≥0∞ := ∑' I, if I ∈ T then 0 else ENNReal.ofReal (haar f I ^ 2)

lemma bias_split {f : ℝ → ℝ} {T : Finset Node} (h : [] ∈ T) :
    bias f T = ENNReal.ofReal (1/2) * (bias (half false f) (branch false T) + bias (half true f) (branch true T)) := by
  have e : ∀ c I, (if (c :: I) ∈ T then 0 else ENNReal.ofReal (haar f (c :: I) ^ 2)) =
      ENNReal.ofReal (1/2) * if I ∈ branch c T then 0 else ENNReal.ofReal (haar (half c f) I ^ 2) := fun c I => by
    simp only [mem_branch, haar_cons]
    split_ifs
    · simp
    · rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [bias, tsum_node, ite_eq_left h, zero_add, mul_add]
  simp only [e, ENNReal.tsum_mul_left]; rfl

lemma bias_empty {f : ℝ → ℝ} (hf : Bd f) : bias f ∅ = ENNReal.ofReal (avg fun x => (f x - avg f)^2) := by
  simpa [bias] using parseval hf

lemma approx {M m : ℝ} {Z N : ℕ} {f : ℝ → ℝ} {T : Finset Node} (hM : 0 < M) (h1 : 2^N ≤ m) (h2 : m ≤ 2 * 2^N)
    (hZ : Real.sqrt m + 1 ≤ Z) (hf : Bd f) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ M) (hT : IsTree T) :
    ∃ t : Ter Z N, size N t ≤ T.card ∧
      (∀ x, val N (M / Real.sqrt m) t x ∈ Icc (-(M * slack m) - avg f) (M + M * slack m - avg f)) ∧
      ENNReal.ofReal (avg fun x => (f x - avg f - val N (M / Real.sqrt m) t x)^2) ≤
        bias f T + ENNReal.ofReal (2 * M^2 / m) * T.card := by
  have hm1 : 1 ≤ m := (one_le_pow₀ one_le_two).trans h1
  have hm0 : 0 < m := by linarith
  have hav := avg_mem hf f0 f1
  have hsl := mul_nonneg hM.le (slack_mem hm1).1
  have hz : ∀ x : ℝ, (0:ℝ) ∈ Icc (-(M * slack m) - avg f) (M + M * slack m - avg f) := fun _ =>
    ⟨by linarith [hav.1], by linarith [hav.2]⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨nil N, by simp, fun x => by rw [val_nil]; exact hz x, ?_⟩
    simp only [val_nil, sub_zero]; rw [bias_empty hf]; exact le_self_add
  have hroot := hT.root hne
  induction N generalizing m f T with
  | zero =>
    refine ⟨nil 0, by simp, fun x => by rw [val_nil]; exact hz x, le_add_left ?_⟩
    simp only [val_nil, sub_zero]
    have h3 : avg (fun x => (f x - avg f)^2) ≤ M^2 := (avg_mono (hf.sub (.const _)).sq (.const _) fun x =>
      sq_le_sq' (by linarith [f0 x]) (by linarith [f1 x])).trans_eq (avg_const _)
    refine (ENNReal.ofReal_le_ofReal (h3.trans ?_)).trans (le_mul_of_one_le_right' (by exact_mod_cast hne.card_pos))
    rw [le_div_iff₀ hm0]; nlinarith [sq_nonneg M]
  | succ N ih =>
    have hp2 : (1:ℝ) ≤ 2^N := one_le_pow₀ one_le_two
    rw [pow_succ] at h1 h2
    have g0 : ∀ b x, 0 ≤ half b f x := fun b x => by cases b <;> exact f0 _
    have g1 : ∀ b x, half b f x ≤ M := fun b x => by cases b <;> exact f1 _
    have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
    have hη : Real.sqrt 2 * (M / Real.sqrt m) = M / Real.sqrt (m/2) := by
      rw [Real.sqrt_div hm0.le]; field_simp
    set η := M / Real.sqrt m with hηd
    have hη0 : 0 < η := by positivity
    have hηm : η = M * (1 / Real.sqrt m) := by rw [hηd]; ring
    obtain ⟨e1, e2⟩ := avg_half hf
    have m1 := avg_mem (hf.half false) (g0 _) (g1 _)
    have m2 := avg_mem (hf.half true) (g0 _) (g1 _)
    have H : ∀ b, ∃ t : Ter Z N, size N t ≤ (branch b T).card ∧
        (∀ x, val N (Real.sqrt 2 * η) t x ∈ Icc (-(M * slack (m/2)) - avg (half b f)) (M + M * slack (m/2) - avg (half b f))) ∧
        ENNReal.ofReal (avg fun x => (half b f x - avg (half b f) - val N (Real.sqrt 2 * η) t x)^2) ≤
          bias (half b f) (branch b T) + ENNReal.ofReal (2 * M^2 / (m/2)) * (branch b T).card := fun b => by
      have a1 : 1 ≤ m/2 := by linarith
      have a2 := mul_nonneg hM.le (slack_mem a1).1
      have a3 := avg_mem (hf.half b) (g0 _) (g1 _)
      have a4 : ∀ x : ℝ, (0:ℝ) ∈ Icc (-(M * slack (m/2)) - avg (half b f)) (M + M * slack (m/2) - avg (half b f)) := fun _ =>
        ⟨by linarith [a3.1], by linarith [a3.2]⟩
      rw [hη]
      rcases (branch b T).eq_empty_or_nonempty with h | h
      · rw [h]
        refine ⟨nil N, by simp, fun x => by rw [val_nil]; exact a4 x, ?_⟩
        simp only [val_nil, sub_zero]; rw [bias_empty (hf.half b)]; exact le_self_add
      · exact ih (by linarith) (by linarith) ((add_le_add_left (Real.sqrt_le_sqrt (by linarith)) 1).trans hZ) (hf.half b) (g0 _)
          (g1 _) (hT.branch b) a1 (by linarith) a3 a2 a4 h ((hT.branch b).root h)
    obtain ⟨a, p1, p2, p3⟩ := H false
    obtain ⟨c, q1, q2, q3⟩ := H true
    set s := step [] f with hs
    have hsM : |s| ≤ M/2 := abs_le.2 ⟨by linarith [m1.1, m2.2], by linarith [m1.2, m2.1]⟩
    have k1 : |s - η * ⌊s/η⌋| ≤ η := by
      have b1 := Int.floor_le (s/η); have b2 := Int.lt_floor_add_one (s/η)
      rw [le_div_iff₀ hη0] at b1; rw [div_lt_iff₀ hη0] at b2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |⌊s/η⌋| ≤ (Z:ℤ) := by
      have b1 : |s/η| ≤ Real.sqrt m / 2 := by
        rw [abs_div, abs_of_pos hη0, div_le_iff₀ hη0, hηd]; refine hsM.trans (le_of_eq (by field_simp))
      obtain ⟨b2, b3⟩ := abs_le.1 b1
      have b4 := Int.floor_le (s/η); have b5 := Int.lt_floor_add_one (s/η)
      have : |((⌊s/η⌋:ℤ):ℝ)| ≤ (Z:ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
      exact_mod_cast this
    obtain ⟨d, hd⟩ := exists_digit k2
    have hdz : |s - η * d.z| ≤ η := by rw [hd]; exact k1
    obtain ⟨z1, z2⟩ := abs_le.1 hdz
    have sl := slack_half hm0 hM.le
    rw [← hηm] at sl
    refine ⟨some (d, a, c), by rw [card_split hroot]; change 1 + size N a + size N c ≤ _; omega, fun x => ?_, ?_⟩
    · refine join_mem (hz x) p2 q2 (fun y hy => ?_) (fun y hy => ?_) x
      · rw [e1] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rw [e2] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · have ba := bd_val (η := Real.sqrt 2 * η) a
      have bc := bd_val (η := Real.sqrt 2 * η) c
      have key : ∀ (g : ℝ → ℝ) (r : ℝ), Bd g → avg g = 0 → avg (fun x => (r + g x)^2) = r^2 + avg fun x => g x ^ 2 := fun g r hg h0 => by
        have : ∀ x, (r + g x)^2 = r^2 + (2 * r * g x + g x ^ 2) := fun x => by ring
        simp only [this]
        rw [avg_add (.const _) ((hg.smul _).add hg.sq), avg_add (hg.smul _) hg.sq, avg_const, avg_smul, h0]; ring
      have u1 : Bd fun x => half false f x - avg (half false f) - val N (Real.sqrt 2 * η) a x := ((hf.half _).sub (.const _)).sub ba
      have u2 : Bd fun x => half true f x - avg (half true f) - val N (Real.sqrt 2 * η) c x := ((hf.half _).sub (.const _)).sub bc
      have v1 : avg (fun x => half false f x - avg (half false f) - val N (Real.sqrt 2 * η) a x) = 0 := by
        rw [avg_sub ((hf.half _).sub (.const _)) ba, avg_sub (hf.half _) (.const _), avg_const, avg_val]; ring
      have v2 : avg (fun x => half true f x - avg (half true f) - val N (Real.sqrt 2 * η) c x) = 0 := by
        rw [avg_sub ((hf.half _).sub (.const _)) bc, avg_sub (hf.half _) (.const _), avg_const, avg_val]; ring
      have e3 := avg_split (g := fun x => (f x - avg f - join (η * d.z) (val N (Real.sqrt 2 * η) a) (val N (Real.sqrt 2 * η) c) x)^2)
        (p := fun x => ((s - η * d.z) + (half false f x - avg (half false f) - val N (Real.sqrt 2 * η) a x))^2)
        (q := fun x => (-(s - η * d.z) + (half true f x - avg (half true f) - val N (Real.sqrt 2 * η) c x))^2)
        ((hf.sub (.const _)).sub (ba.join bc _)).sq
        (fun x hx => by rw [join_left hx, e1]; simp only [half]; ring) (fun x hx => by rw [join_right hx, e2]; simp only [half]; ring)
      rw [key _ _ u1 v1, key _ _ u2 v2, neg_sq] at e3
      change ENNReal.ofReal (avg fun x => (f x - avg f - join (η * d.z) _ _ x)^2) ≤ _
      have hr : (s - η * d.z)^2 ≤ M^2/m := by
        refine (sq_le_sq' z1 z2).trans_eq ?_
        rw [hηd, div_pow, Real.sq_sqrt hm0.le]
      set A := avg fun x => (half false f x - avg (half false f) - val N (Real.sqrt 2 * η) a x)^2
      set C := avg fun x => (half true f x - avg (half true f) - val N (Real.sqrt 2 * η) c x)^2
      have A0 : 0 ≤ A := avg_nonneg fun _ => sq_nonneg _
      have C0 : 0 ≤ C := avg_nonneg fun _ => sq_nonneg _
      have h4 : ENNReal.ofReal (1/2) * ENNReal.ofReal (2*M^2/(m/2)) = ENNReal.ofReal (2*M^2/m) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp
      rw [e3, show ((s - η * d.z)^2 + A + ((s - η * d.z)^2 + C))/2 = (s - η * d.z)^2 + 1/2 * (A + C) by ring]
      calc _ ≤ ENNReal.ofReal (2*M^2/m) + ENNReal.ofReal (1/2) * (ENNReal.ofReal A + ENNReal.ofReal C) := by
            rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add A0 C0]
            gcongr
            refine hr.trans ?_
            gcongr; linarith [sq_nonneg M]
        _ ≤ ENNReal.ofReal (2*M^2/m) + ENNReal.ofReal (1/2) *
            ((bias (half false f) (branch false T) + ENNReal.ofReal (2 * M^2 / (m/2)) * (branch false T).card) +
              (bias (half true f) (branch true T) + ENNReal.ofReal (2 * M^2 / (m/2)) * (branch true T).card)) := by gcongr
        _ = ENNReal.ofReal (1/2) * (bias (half false f) (branch false T) + bias (half true f) (branch true T)) +
            (ENNReal.ofReal (2*M^2/m) + ENNReal.ofReal (1/2) * ENNReal.ofReal (2*M^2/(m/2)) *
              ((branch false T).card + (branch true T).card)) := by ring
        _ = _ := by rw [bias_split hroot, h4, card_split hroot]; push_cast; ring

end SampleTree
