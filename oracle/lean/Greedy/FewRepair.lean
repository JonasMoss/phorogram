import Greedy.FewGood
import Greedy.FewSplit

/-!
# A histogram that misses the high places can be improved

If all knots of a histogram near a good place are close to multiples of the spacings, there are few of
them, so the bins are long. New knots at the high places in between make short bins. They cost a climb
at both ends, but the stretch is long enough to pay for it (`Good.repair`).
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool
noncomputable section
namespace GreedyFew

variable {n κ M : ℕ} {b A x ζ : ℝ} {X : Fin n → ℝ} {Gs : Finset ℝ}

/-- The cut at a place in units of n^(-1/3). -/
def at' (X : Fin n → ℝ) (s : ℝ) : Cut (List.ofFn X) := GreedyStuck.cutAt _ (s/scale n)

theorem pos_at (hn : 0 < n) (s : ℝ) : pos (at' X s) = s := by
  have := scale_pos hn
  change scale n * (s/scale n) = s
  field_simp

theorem at_mem (hn : 0 < n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ scale n) : 0 ≤ (at' X s).x ∧ (at' X s).x ≤ 1 :=
  ⟨div_nonneg h0 (scale_pos hn).le, (div_le_one (scale_pos hn)).mpr h1⟩

/-- New knots, at most 39κ apart and at least 3 from all multiples. -/
theorem fine_points (hκ : Gs.card + 1 ≤ κ) (hG : ∀ g ∈ Gs, wid κ ≤ g) (x : ℝ) : ∃ s : ℕ → ℝ,
    ∀ j, x + 26*κ*j + 6*κ ≤ s j ∧ s j ≤ x + 26*κ*j + 19*κ ∧ ∀ g ∈ Gs, ∀ m : ℤ, 3 < |s j - g*m| := by
  have h1 : 1 ≤ κ := by omega
  have hw := (wid_big h1).2
  have hk : (1:ℝ) ≤ κ := (kap h1).1
  have hc : (Gs.card:ℝ) + 1 ≤ κ := by exact_mod_cast hκ
  have key (j : ℕ) := free_point (ρ := 3) (y := x + 26*κ*j + 6*κ) (L := 13*κ) (by linarith : 0 < wid κ) hG (by norm_num)
    (by linarith) (by linarith)
  choose s hs hs' using key
  exact ⟨s, fun j => ⟨(hs j).1, by linarith [(hs j).2], hs' j⟩⟩

/-- Long intervals without allowed knots, one in each stretch of length wid κ. -/
theorem long_gaps (hκ : Gs.card + 1 ≤ κ) (hG : ∀ g ∈ Gs, wid κ ≤ g) (x : ℝ) : ∃ Lf : ℕ → ℝ,
    (∀ i, x + (i+1)*wid κ ≤ Lf i ∧ Lf i + 273*κ^2 ≤ x + (i+2)*wid κ ∧ Lf i + 273*κ^2 ≤ Lf (i+1)) ∧
    ∀ i t, (∃ g ∈ Gs, ∃ m : ℤ, |t - g*m| < 2) → t ≤ Lf i ∨ Lf i + 273*κ^2 ≤ t := by
  have h1 : 1 ≤ κ := by omega
  obtain ⟨k1, k2, k3⟩ := kap h1
  have hw : wid κ = 2184*(κ:ℝ)^3 := rfl
  have hc : (Gs.card:ℝ) + 1 ≤ κ := by exact_mod_cast hκ
  have key (i : ℕ) := free_point (ρ := 2 + 273*(κ:ℝ)^2/2) (y := x + (i+1)*wid κ + wid κ/4) (L := wid κ/2)
    (by rw [hw]; positivity : 0 < wid κ) hG (by positivity) (by linarith) (by
      have h2 : (Gs.card:ℝ)*(2 + 273*(κ:ℝ)^2/2) ≤ (κ-1)*(2 + 273*(κ:ℝ)^2/2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : ((κ:ℝ)-1)*(2 + 273*(κ:ℝ)^2/2) = 2*κ + 273/2*(κ:ℝ)^3 - 2 - 273*(κ:ℝ)^2/2 := by ring
      linarith)
  choose p hp hp' using key
  have hb (i : ℕ) : x + (i+1)*wid κ + wid κ/4 ≤ p i ∧ p i ≤ x + (i+1)*wid κ + 3/4*wid κ :=
    ⟨(hp i).1, by linarith [(hp i).2]⟩
  refine ⟨fun i => p i - 273*κ^2/2, fun i => ⟨?_, ?_, ?_⟩, fun i t ht => ?_⟩
  · linarith [(hb i).1]
  · have := (hb i).2; linarith
  · have h2 := (hb i).2
    have h3 := (hb (i+1)).1
    push_cast at h3; linarith
  · obtain ⟨g, hg, m, hm⟩ := ht
    have h2 := hp' i g hg m
    have h3 : 273*(κ:ℝ)^2/2 < |p i - t| := by
      have := abs_sub_abs_le_abs_sub (p i - g*m) (t - g*m)
      rw [show p i - g*m - (t - g*m) = p i - t by ring] at this
      linarith
    rcases lt_abs.mp h3 with h | h
    · left; linarith
    · right; linarith

/-- The stretch is long enough. -/
def Long (b : ℝ) (κ M : ℕ) : Prop := 16*high b κ^2 + 1 + 900000*(b^2*(κ:ℝ)^5) ≤ M*(1000000*(b^2*(κ:ℝ)^5))

theorem Good.repair (h : Good b A κ M Gs x ζ X) (hb : 0 < b) (hn : 0 < n) (hκ : Gs.card + 1 ≤ κ)
    (hG : ∀ g ∈ Gs, wid κ ≤ g) (hA : len κ M + 4 ≤ A) (hM : Long b κ M) (h0 : 1 ≤ x)
    (h1 : x + len κ M + 1 ≤ scale n) {cs : List (Cut (List.ofFn X))} (hc : Cuts (left _) cs (right _))
    (hcs : ∀ c ∈ cs, x ≤ pos c → pos c ≤ x + len κ M → ∃ g ∈ Gs, ∃ m : ℤ, |pos c - g*m| < 2) :
    ∃ cs', Cuts (left _) cs' (right _) ∧
      n*loss (line b) (left _) cs' (right _) + 1 ≤ n*loss (line b) (left _) cs (right _) ∧
      ∀ c ∈ cs', c ∈ cs ∨ (x ≤ pos c ∧ pos c ≤ x + len κ M) := by
  have hκ1 : 1 ≤ κ := by omega
  obtain ⟨k1, k2, k3⟩ := kap hκ1
  have hT := scale_pos hn
  have hw : wid κ = 2184*(κ:ℝ)^3 := rfl
  obtain ⟨w1, w2⟩ := wid_big hκ1
  obtain ⟨s, hs⟩ := fine_points hκ hG x
  obtain ⟨Lf, hLf, hfree⟩ := long_gaps hκ hG x
  let N := (M+2)*(84*κ^2) - 1
  have hN1 : N + 1 = (M+2)*(84*κ^2) := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by positivity))
  have hN : 26*(κ:ℝ)*((N:ℝ)+1) = len κ M := by
    have : (N:ℝ)+1 = (M+2)*(84*(κ:ℝ)^2) := by exact_mod_cast hN1
    rw [this]; unfold len wid; ring
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  -- the new knots
  have sb (j : ℕ) (hj : j ≤ N) : x ≤ s j ∧ s j ≤ x + len κ M := by
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_left hj' (by positivity : (0:ℝ) ≤ 26*κ)
    have h3 : 0 ≤ 26*(κ:ℝ)*j := by positivity
    constructor <;> linarith [(hs j).1, (hs j).2.1]
  have q0 (j : ℕ) (hj : j ≤ N) := at_mem (X := X) hn (by linarith [(sb j hj).1] : 0 ≤ s j) (by linarith [(sb j hj).2])
  let q (j : ℕ) := at' X (s j)
  have qp (j : ℕ) : pos (q j) = s j := pos_at hn _
  have hA0 : 0 ≤ len κ M := by have := len_pos (M := M) hκ1; linarith
  have qz (j : ℕ) (hj : j ≤ N) : |noiseAt b (q j) - ζ - high b κ| ≤ tol b κ :=
    h.up _ (q0 j hj).1 (q0 j hj).2 (by rw [qp]; linarith [(sb j hj).1]) (by rw [qp]; linarith [(sb j hj).2])
      fun g hg m => by rw [qp]; linarith [(hs j).2.2 g hg m]
  have far (j : ℕ) {t : ℝ} (ht : ∃ g ∈ Gs, ∃ m : ℤ, |t - g*m| < 2) : 1 < |s j - t| := by
    obtain ⟨g, hg, m, hm⟩ := ht
    have h2 := (hs j).2.2 g hg m
    have := abs_sub_abs_le_abs_sub (s j - g*m) (t - g*m)
    rw [show s j - g*m - (t - g*m) = s j - t by ring] at this
    linarith
  have s0 := hs 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at s0
  have sN := hs N
  have pl : pos (left (List.ofFn X)) = 0 := by simp [pos, left, GreedyStuck.cutAt]
  have pr : pos (right (List.ofFn X)) = scale n := by simp [pos, right]
  -- the old bins
  obtain ⟨u, v, mid, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := exchange (b := b) (α := s 0) (β := s N) hn hc
    (by rw [pl]; linarith [s0.1]) (by rw [pr]; linarith [(sb N le_rfl).2])
  have hu0 : 0 ≤ u.x := a3
  have hv1 : v.x ≤ 1 := a4
  have huv := a7.lt
  have near0 {c : Cut (List.ofFn X)} (hcm : c ∈ cs) (h3 : x ≤ pos c) (h4 : pos c ≤ x + len κ M) (j : ℕ) :
      1 < |s j - pos c| := far j (hcs c hcm h3 h4)
  have hsl := (sb N le_rfl).2
  have du : 1 ≤ s 0 - pos u := by
    rcases lt_or_ge (pos u) x with h3 | h3
    · linarith [s0.1]
    · rcases a5 with rfl | h4
      · rw [pl] at h3; linarith
      · have := near0 h4 h3 (by linarith [(sb 0 (Nat.zero_le _)).2]) 0
        rw [abs_of_pos (by linarith)] at this; exact this.le
  have dv : 1 ≤ pos v - s N := by
    rcases lt_or_ge (x + len κ M) (pos v) with h3 | h3
    · have : 26*(κ:ℝ)*N + 26*κ = len κ M := by rw [← hN]; ring
      linarith [sN.2.1]
    · rcases a6 with rfl | h4
      · rw [pr] at h3; linarith
      · have := near0 h4 (by linarith [(sb N le_rfl).1]) h3 N
        rw [abs_of_neg (by linarith)] at this; linarith
  have hmid (c) (hcm : c ∈ mid) : s 0 + 1 ≤ pos c ∧ pos c + 1 ≤ s N ∧ ∀ i < M, pos c ≤ Lf i ∨ Lf i + 273*κ^2 ≤ pos c := by
    obtain ⟨h3, h4, h5⟩ := a8 c hcm
    have h6 : x ≤ pos c := by linarith [s0.1]
    have h7 : pos c ≤ x + len κ M := by linarith
    have h8 := near0 h5 h6 h7 0
    have h9 := near0 h5 h6 h7 N
    rw [abs_of_nonpos (by linarith)] at h8
    rw [abs_of_nonneg (by linarith)] at h9
    exact ⟨by linarith, by linarith, fun i _ => hfree i _ (hcs c h5 h6 h7)⟩
  have hsN : 26*(κ:ℝ)*N + 26*κ = (M+2)*wid κ := by rw [← len, ← hN]; ring
  have hs0N : s 0 + 1 ≤ s N := by
    have : 2*wid κ ≤ (M+2)*wid κ := by nlinarith
    linarith [s0.2.1, sN.1]
  have hinc : Increasing id (s 0) (mid.map pos) (pos v) := by
    have h3 := cuts_pos hn a7
    cases hm : mid with
    | nil => exact increasing_nil.mpr (by change s 0 < pos v; linarith)
    | cons c cs =>
      rw [hm, List.map_cons] at h3
      refine increasing_cons.mpr ⟨?_, (increasing_cons.mp h3).2⟩
      have := (hmid c (by simp [hm])).1
      change s 0 < pos c; linarith
  have low := bias_le (b := b) hn mid a7
  have c1 := cube_first (u := pos u) (s := s 0) (v := pos v) (by linarith) (mid.map pos) (by linarith) (by
    intro t ht; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht; exact (hmid c hc).1)
  have hLN (i : ℕ) (hi : i < M) : Lf i + 273*κ^2 ≤ s N := by
    have h3 := (hLf i).2.1
    have h4 : ((i:ℝ)+2)*wid κ ≤ (M+1)*wid κ := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : (i:ℝ)+1 ≤ M := by exact_mod_cast hi
      linarith
    linarith [sN.1]
  have c2 := cube_low (Lf := Lf) (a := 273*κ^2) (M := M) (by positivity) (fun i => (hLf i).2.2) (w := s N) (v := pos v) (by linarith)
    hLN (mid.map pos) (s 0) hs0N hinc
    (by intro t ht; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht; exact (hmid c hc).2.1)
    (by intro t ht; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht; exact (hmid c hc).2.2)
  have hlater : later Lf M (s 0) = M := by
    unfold later
    rw [Finset.filter_true_of_mem fun i _ => ?_, Finset.card_range]
    have h3 := (hLf i).1
    have : 0 ≤ (i:ℝ)*wid κ := by positivity
    linarith [s0.2.1]
  rw [hlater] at c2
  -- the new bins
  set B : ℝ := 5168*(b^2*(κ:ℝ)^3)
  have step (j : ℕ) (hj : j < N) : (q j).x < (q (j+1)).x ∧ (n:ℝ)*loss (line b) (q j) [] (q (j+1)) ≤ B := by
    have h3 := hs j
    have h4 := hs (j+1)
    push_cast at h4
    have d1 : 13*κ ≤ s (j+1) - s j := by linarith [h3.2.1, h4.1]
    have d2 : s (j+1) - s j ≤ 39*κ := by linarith [h3.1, h4.2.1]
    have h5 : (q j).x < (q (j+1)).x := (pos_lt hn).mp (by rw [qp, qp]; linarith)
    refine ⟨h5, ?_⟩
    rw [bin_loss hn h5, qp, qp, binCost]
    have z1 := abs_le.mp (qz j hj.le)
    have z2 := abs_le.mp (qz (j+1) hj)
    have h6 : (noiseAt b (q (j+1)) - noiseAt b (q j))^2 ≤ (2*tol b κ)^2 :=
      sq_le_sq' (by linarith [z1.2, z2.1]) (by linarith [z1.1, z2.2])
    have h7 : (noiseAt b (q (j+1)) - noiseAt b (q j))^2/(s (j+1) - s j) ≤ (2*tol b κ)^2/(13*κ) :=
      div_le_div₀ (sq_nonneg _) h6 (by positivity) d1
    have h8 : (s (j+1) - s j)^3 ≤ (39*κ)^3 := pow_le_pow_left₀ (by linarith) d2 3
    have h9 : (2*tol b κ)^2/(13*κ) = 2916/13*(b^2*(κ:ℝ)^3) := by unfold tol; field_simp; ring
    have h10 := mul_le_mul_of_nonneg_left h8 (sq_nonneg b)
    have h11 : 0 ≤ b^2*(κ:ℝ)^3 := by positivity
    rw [h9] at h7
    simp only [B]; linarith
  have uq : u.x < (q 0).x := (pos_lt hn).mp (by rw [qp]; linarith)
  have qv : (q N).x < v.x := (pos_lt hn).mp (by rw [qp]; linarith)
  have ch := chain_up (b := b) (q := q) (r := v) (B := B) N 0 (fun j _ hj => step j (by omega)) (by rw [zero_add]; exact qv)
  simp only [zero_add] at ch
  obtain ⟨ch1, ch2⟩ := ch
  have new1 : Cuts u (q 0 :: (List.range' 1 N).map q) v := increasing_cons.mpr ⟨uq, ch1⟩
  have e1 := cons_loss (b := b) uq ch1
  have r1 := h.reach hb hκ1 hA (s := q 0) (u := u) (q0 0 (Nat.zero_le _)).1 (q0 0 (Nat.zero_le _)).2 (by rw [qp]; linarith [s0.1])
    (by rw [qp]; exact (sb 0 (Nat.zero_le _)).2) hu0 (huv.le.trans hv1) (by rw [qp, abs_of_pos (by linarith)]; exact du)
  have r2 := h.reach hb hκ1 hA (s := q N) (u := v) (q0 N le_rfl).1 (q0 N le_rfl).2 (by rw [qp]; exact (sb N le_rfl).1)
    (by rw [qp]; exact hsl) (hu0.trans huv.le) hv1 (by rw [qp, abs_of_neg (by linarith)]; linarith)
  rw [qp, abs_of_pos (by linarith)] at r1
  rw [qp, abs_of_neg (by linarith), neg_sub] at r2
  have b1 := bin_loss (b := b) hn uq
  have b2 := bin_loss (b := b) hn qv
  rw [qp, binCost] at b1 b2
  rw [sub_sq_comm] at r2
  obtain ⟨cs', f1, f2, f3⟩ := a9 _ new1
  refine ⟨cs', f1, ?_, fun c hcm => ?_⟩
  · have hNB : (N:ℝ)*B ≤ (M+2)*(434112*(b^2*(κ:ℝ)^5)) := by
      have h3 : (N:ℝ)+1 = (M+2)*(84*(κ:ℝ)^2) := by exact_mod_cast hN1
      have h4 : (0:ℝ) ≤ B := by positivity
      have h5 : (N:ℝ)*B ≤ (N+1)*B := mul_le_mul_of_nonneg_right (by linarith) h4
      rw [h3] at h5
      refine h5.trans_eq ?_
      simp only [B]; ring
    have hgain : (1600000:ℝ)*(b^2*(κ:ℝ)^5) ≤ b^2/12*(273*(κ:ℝ)^2)^3 := by
      have h3 : (κ:ℝ)^5 ≤ (κ:ℝ)^6 := pow_le_pow_right₀ k1 (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
      have h5 : b^2/12*(273*(κ:ℝ)^2)^3 = 20346417/12*(b^2*(κ:ℝ)^6) := by ring
      have h6 : 0 ≤ b^2*(κ:ℝ)^6 := by positivity
      rw [h5]; linarith
    have hgM := mul_le_mul_of_nonneg_left hgain hM0
    have hlow2 := mul_le_mul_of_nonneg_left (c1.trans' (add_le_add le_rfl c2)) (by positivity : 0 ≤ b^2/12)
    have h5 : 0 ≤ (M:ℝ)*(b^2*(κ:ℝ)^5) := by positivity
    have h6 : 0 ≤ b^2*(κ:ℝ)^5 := by positivity
    unfold Long at hM
    rw [f3, mul_add, mul_sub, e1, mul_add]
    have e3 : b^2/12*((s 0 - pos u)^3 + 3*(s 0 - pos u)^2 + ((273*(κ:ℝ)^2)^3*M + ((pos v - s N)^3 + 3*(pos v - s N)^2))) =
      M*(b^2/12*(273*(κ:ℝ)^2)^3) + (b^2*(s 0 - pos u)^3/12 + b^2*(s 0 - pos u)^2/4) +
        (b^2*(pos v - s N)^3/12 + b^2*(pos v - s N)^2/4) := by ring
    rw [e3] at hlow2
    linarith
  · rcases f2 c hcm with h3 | h3
    · exact Or.inl h3
    · right
      rcases List.mem_cons.mp h3 with rfl | h3
      · rw [qp]; exact sb 0 (Nat.zero_le _)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h3
        rw [qp]; exact sb j (by have := (List.mem_range'_1.mp hj); omega)

/-- **Every good place saves one unit.** The stretches of different places are disjoint. -/
theorem repair_all (hb : 0 < b) (hn : 0 < n) (hκ : Gs.card + 1 ≤ κ) (hG : ∀ g ∈ Gs, wid κ ≤ g)
    (hA : len κ M + 4 ≤ A) (hM : Long b κ M) (xs : ℕ → ℝ) (F : Finset ℕ)
    (hF : ∀ i ∈ F, 1 ≤ xs i ∧ xs i + len κ M + 1 ≤ scale n ∧ ∃ ζ, Good b A κ M Gs (xs i) ζ X)
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → xs i + len κ M < xs j ∨ xs j + len κ M < xs i)
    {cs : List (Cut (List.ofFn X))} (hc : Cuts (left _) cs (right _))
    (hcs : ∀ i ∈ F, ∀ c ∈ cs, xs i ≤ pos c → pos c ≤ xs i + len κ M → ∃ g ∈ Gs, ∃ m : ℤ, |pos c - g*m| < 2) :
    ∃ cs', Cuts (left _) cs' (right _) ∧
      n*loss (line b) (left _) cs' (right _) + F.card ≤ n*loss (line b) (left _) cs (right _) ∧
      ∀ c ∈ cs', c ∈ cs ∨ ∃ i ∈ F, xs i ≤ pos c ∧ pos c ≤ xs i + len κ M := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨cs, hc, by simp, fun c h => Or.inl h⟩
  | insert i F hi ih =>
    obtain ⟨cs', a1, a2, a3⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (fun j hj => hcs j (Finset.mem_insert_of_mem hj))
    obtain ⟨h1, h2, ζ, h3⟩ := hF i (Finset.mem_insert_self _ _)
    obtain ⟨cs2, b1, b2, b3⟩ := h3.repair hb hn hκ hG hA hM h1 h2 a1 fun c hc h4 h5 => by
      rcases a3 c hc with h6 | ⟨j, hj, h6, h7⟩
      · exact hcs i (Finset.mem_insert_self _ _) c h6 h4 h5
      · rcases hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (by rintro rfl; exact hi hj) with h8 | h8 <;> linarith
    refine ⟨cs2, b1, ?_, fun c hc => ?_⟩
    · rw [Finset.card_insert_of_notMem hi]; push_cast; linarith
    · rcases b3 c hc with h6 | h6
      · rcases a3 c h6 with h7 | ⟨j, hj, h7⟩
        · exact Or.inl h7
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h7⟩
      · exact Or.inr ⟨i, Finset.mem_insert_self _ _, h6⟩

end GreedyFew
