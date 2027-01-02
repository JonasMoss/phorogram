import NoLog.Tree

/-! # A cheap tree when the density is known

R is the local height in units of |I| n^(1/3), and G the roughness of f². Cut as long as R ≤ g^(2/3), where g is the largest
G met so far up to a factor 2. In units of |I| n^(-2/3) a cut costs a multiple of R (1 + log⁺ R), and the mean of R over the
two halves is 2R, so the costs telescope. Once R ≥ g^(2/3), the energy below is at most G² / R², and no cut is needed. -/

noncomputable section
namespace NoLog
open SampleTree

/-- With each word the tree has the word without its last letter. -/
def Rooted (T : Finset Node) : Prop := ∀ I c, I ++ [c] ∈ T → I ∈ T

/-- What the lemma needs to know: local height R, roughness G, price P, squared step b and energy E. -/
structure Costs (q K : ℝ) (R G P b E : Node → ℝ) : Prop where
  R0 : ∀ I, 0 ≤ R I
  G0 : ∀ I, 0 ≤ G I
  E0 : ∀ I, 0 ≤ E I
  Rs : ∀ I, R (I ++ [false]) + R (I ++ [true]) = 4 * R I
  Es : ∀ I, E I = b I + (E (I ++ [false]) + E (I ++ [true])) / 2
  cut : ∀ I, ∀ g ≥ 1, R I / g^(2/3:ℝ) ≤ 1 → P I ≤ K * g^q * (R I / g^(2/3:ℝ))
  stay : ∀ I, ∀ g ≥ 1, G I ≤ 2 * g → 1 ≤ R I / g^(2/3:ℝ) → E I ≤ K * g^q

variable {p q K : ℝ} {R G P b E : Node → ℝ}

lemma Costs.tail (h : Costs q K R G P b E) (c : Bool) : Costs q K (fun I => R (c :: I)) (fun I => G (c :: I))
    (fun I => P (c :: I)) (fun I => b (c :: I)) (fun I => E (c :: I)) :=
  ⟨fun _ => h.R0 _, fun _ => h.G0 _, fun _ => h.E0 _, fun I => h.Rs (c :: I), fun I => h.Es (c :: I), fun _ => h.cut _,
    fun _ => h.stay _⟩

/-- The squared steps add up to at most the energy. -/
lemma Costs.energy (h : Costs q K R G P b E) (N : ℕ) : ∑ I ∈ words N, (1/2:ℝ)^I.length * b I ≤ E [] := by
  induction N generalizing R G P b E with
  | zero => simpa [words] using h.E0 []
  | succ N ih =>
    have e0 := ih (h.tail false); have e1 := ih (h.tail true)
    have e := h.Es []
    rw [sum_words]
    simp only [List.nil_append, List.length_nil, pow_zero, one_mul, List.length_cons, pow_succ, mul_assoc, mul_left_comm _ (1/2:ℝ),
      ← Finset.mul_sum] at *
    linarith

/-- Two trees below a cut. -/
def graft (S T : Finset Node) : Finset Node := insert [] (S.image (false :: ·) ∪ T.image (true :: ·))

lemma graft_rooted {S T : Finset Node} (hS : Rooted S) (hT : Rooted T) : Rooted (graft S T) := by
  intro I c h
  rcases I with _ | ⟨_ | _, I⟩
  · simp [graft]
  · have : I ++ [c] ∈ S := by simpa [graft] using h
    simpa [graft] using hS I c this
  · have : I ++ [c] ∈ T := by simpa [graft] using h
    simpa [graft] using hT I c this

/-- The cost of a tree. -/
def bill (P b : Node → ℝ) (N : ℕ) (T : Finset Node) : ℝ := ∑ I ∈ words N, (1/2:ℝ)^I.length * if I ∈ T then P I else b I

lemma bill_graft (N : ℕ) (S T : Finset Node) : bill P b (N+1) (graft S T) =
    P [] + (bill (fun I => P (false :: I)) (fun I => b (false :: I)) N S +
      bill (fun I => P (true :: I)) (fun I => b (true :: I)) N T) / 2 := by
  have h0 : ([] : Node) ∈ graft S T := by simp [graft]
  have h1 : ∀ I, (false :: I ∈ graft S T) ↔ I ∈ S := fun I => by simp [graft]
  have h2 : ∀ I, (true :: I ∈ graft S T) ↔ I ∈ T := fun I => by simp [graft]
  rw [bill, sum_words]
  simp only [h0, h1, h2, ite_true, List.length_nil, pow_zero, one_mul, List.length_cons, pow_succ, mul_assoc,
    mul_left_comm _ (1/2:ℝ), ← Finset.mul_sum, bill]
  ring

/-- The potential: it falls by r from an interval to the mean of its halves, as long as r ≤ 1. -/
def phi (r : ℝ) : ℝ := max (5 - r) 1

lemma phi_le (r : ℝ) (hr : 0 ≤ r) : phi r ≤ 5 := max_le (by linarith) (by norm_num)
lemma one_le_phi (r : ℝ) : 1 ≤ phi r := le_max_right _ _
lemma phi_step {r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 4 * r) (hr : r ≤ 1) : r + (phi s + phi t) / 2 ≤ phi r := by
  have h1 : phi s = 5 - s := max_eq_left (by linarith)
  have h2 : phi t = 5 - t := max_eq_left (by linarith)
  have h3 : 5 - r ≤ phi r := le_max_left _ _
  rw [h1, h2]; linarith

/-- **A cheap tree.** -/
theorem cheap_tree (hqp : q < p) (hK : 0 < K) (N : ℕ) (h : Costs q K R G P b E) {g : ℝ} (hg : 1 ≤ g) :
    ∃ T, Rooted T ∧ bill P b N T ≤ K * g^q * phi (R [] / g^(2/3:ℝ)) +
      5 * K / (2^(p-q) - 1) * g^(-(p-q)) * vsup N fun I => (1/2:ℝ)^I.length * G I^p := by
  have hL : 0 < (2:ℝ)^(p-q) - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two (sub_pos.2 hqp))
  set L := 5 * K / ((2:ℝ)^(p-q) - 1) with hLdef
  have hL0 : 0 < L := by positivity
  induction N generalizing R G P b E g with
  | zero =>
    have := one_le_phi (R [] / g^(2/3:ℝ))
    refine ⟨∅, fun _ _ h => by simp at h, ?_⟩
    simp only [bill, words, Finset.sum_empty, vsup, mul_zero, add_zero]; positivity
  | succ N ih =>
    set φ : Node → ℝ := fun I => (1/2:ℝ)^I.length * G I^p with hφ
    have hφ0 : ∀ I, 0 ≤ φ I := fun I => mul_nonneg (by positivity) (Real.rpow_nonneg (h.G0 I) _)
    have hV := vsup_nonneg (N+1) hφ0
    -- no jump
    have key : ∀ g : ℝ, 1 ≤ g → G [] ≤ 2 * g → ∃ T, Rooted T ∧ bill P b (N+1) T ≤
        K * g^q * phi (R [] / g^(2/3:ℝ)) + L * g^(-(p-q)) * vsup (N+1) φ := fun g hg hG => by
      have g0 : 0 < g := by linarith
      have hgq : 0 < K * g^q := by positivity
      have hc : 0 < g^(2/3:ℝ) := by positivity
      rcases le_total 1 (R [] / g^(2/3:ℝ)) with hr | hr
      · refine ⟨∅, fun _ _ h => by simp at h, ?_⟩
        have e1 : bill P b (N+1) ∅ ≤ E [] := by simpa [bill] using h.energy (N+1)
        have e2 := h.stay [] g hg hG hr
        have e3 := mul_le_mul_of_nonneg_left (one_le_phi (R [] / g^(2/3:ℝ))) hgq.le
        have e4 : 0 ≤ L * g^(-(p-q)) * vsup (N+1) φ := by positivity
        linarith
      obtain ⟨S, s1, s2⟩ := ih (h.tail false) hg
      obtain ⟨T, t1, t2⟩ := ih (h.tail true) hg
      refine ⟨graft S T, graft_rooted s1 t1, ?_⟩
      rw [bill_graft]
      have e : ∀ c, vsup N (fun I => φ (c :: I)) = 1/2 * vsup N fun I => (1/2:ℝ)^I.length * G (c :: I)^p := fun c => by
        rw [← vsup_mul N (by norm_num)]; congr 1; funext I; simp only [hφ, List.length_cons, pow_succ]; ring
      have a2 : vsup N (fun I => φ (false :: I)) + vsup N (fun I => φ (true :: I)) ≤ vsup (N+1) φ := le_max_right _ _
      rw [e, e] at a2
      have b1 := h.Rs []
      simp only [List.nil_append] at b1
      have a3 := phi_step (r := R [] / g^(2/3:ℝ)) (s := R [false] / g^(2/3:ℝ)) (t := R [true] / g^(2/3:ℝ))
        (div_nonneg (h.R0 _) hc.le) (div_nonneg (h.R0 _) hc.le) (by rw [← add_div, b1]; ring) hr
      have a4 := mul_le_mul_of_nonneg_left a3 hgq.le
      have a5 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ L * g^(-(p-q)))
      have a6 := h.cut [] g hg hr
      linarith
    rcases le_or_gt (G []) (2 * g) with hG | hG
    · exact key g hg hG
    -- a jump
    have g0 : 0 < g := by linarith
    have G1 : 1 ≤ G [] := by linarith
    have G0 : 0 < G [] := by linarith
    obtain ⟨T, hT, hb⟩ := key (G []) G1 (by linarith)
    refine ⟨T, hT, hb.trans ?_⟩
    have c1 : phi (R [] / (G [])^(2/3:ℝ)) ≤ 5 := phi_le _ (div_nonneg (h.R0 []) (by positivity))
    have c2 : (G [])^p ≤ vsup (N+1) φ := by
      refine le_trans (le_of_eq ?_) (le_max_left _ _); simp [hφ]
    have c3 : (G [])^q ≤ (G [])^(-(p-q)) * vsup (N+1) φ := by
      calc (G [])^q = (G [])^(-(p-q)) * (G [])^p := by rw [← Real.rpow_add G0]; congr 1; ring
        _ ≤ _ := by gcongr
    have c4 : (2:ℝ)^(p-q) * (G [])^(-(p-q)) ≤ g^(-(p-q)) := by
      have : (G [])^(-(p-q)) ≤ (2*g)^(-(p-q)) := Real.rpow_le_rpow_of_nonpos (by positivity) hG.le (by linarith)
      rw [Real.mul_rpow zero_le_two g0.le, Real.rpow_neg zero_le_two] at this
      have h2 : (0:ℝ) < 2^(p-q) := by positivity
      calc _ ≤ (2:ℝ)^(p-q) * ((2^(p-q))⁻¹ * g^(-(p-q))) := by gcongr
        _ = _ := by field_simp
    have c5 := one_le_phi (R [] / g^(2/3:ℝ))
    have c6 : 5 * K = L * ((2:ℝ)^(p-q) - 1) := by rw [hLdef]; field_simp
    calc _ ≤ K * (G [])^q * 5 + L * (G [])^(-(p-q)) * vsup (N+1) φ := by gcongr
      _ = 5 * K * (G [])^q + L * (G [])^(-(p-q)) * vsup (N+1) φ := by ring
      _ ≤ 5 * K * ((G [])^(-(p-q)) * vsup (N+1) φ) + L * (G [])^(-(p-q)) * vsup (N+1) φ := by gcongr
      _ = L * ((2:ℝ)^(p-q) * (G [])^(-(p-q))) * vsup (N+1) φ := by rw [c6]; ring
      _ ≤ L * g^(-(p-q)) * vsup (N+1) φ := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end NoLog
