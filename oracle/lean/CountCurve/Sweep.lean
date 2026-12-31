import CountCurve.Signed

/-! # Tilings with a prescribed number of bins

Lower the price step by step and change one block at a time from its best tiling at the old price
to its best tiling at the new price. The number of bins goes up in steps of less than J, and at
each stage the total cost is close to the least cost at the current price. The last stage goes to
bins of length one. -/

open Set
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

variable {g J : ℕ}

theorem tiles_length {l : List Bin} (h : Tiles 0 J l) (hJ : 1 ≤ J) :
    1 ≤ l.length ∧ l.length ≤ J := by
  have key : ∀ (a b : ℝ) (l : List Bin), Tiles a b l → a + l.length ≤ b := by
    intro a b l h
    induction h with
    | nil => simp
    | cons hab _ ih => push_cast [List.length_cons]; linarith
  have h1 := key _ _ l h
  rw [zero_add] at h1
  refine ⟨?_, by exact_mod_cast h1⟩
  by_contra h0
  have h2 : l = [] := List.length_eq_zero_iff.mp (by omega)
  rw [h2] at h
  have : ∀ (a b : ℝ), Tiles a b [] → a = b := fun a b h => by cases h; rfl
  have := this _ _ h
  have : (1:ℝ) ≤ J := by exact_mod_cast hJ
  linarith

/-- The grid of unit bins on [0,J]. -/
def ones (J : ℕ) : List Bin := (List.range J).map fun i : ℕ => ((i:ℝ), (i:ℝ)+1)

theorem ones_tiles (J : ℕ) : Tiles 0 J (ones J) := by
  have key : ∀ (k a : ℕ), Tiles (a:ℝ) ((a+k:ℕ):ℝ)
      ((List.range' a k).map fun i : ℕ => ((i:ℝ), (i:ℝ)+1)) := by
    intro k
    induction k with
    | zero => intro a; simpa using Tiles.nil (a:ℝ)
    | succ k ih =>
      intro a
      have := ih (a+1)
      rw [List.range'_succ, List.map_cons]
      refine Tiles.cons le_rfl ?_
      convert this using 2 <;> push_cast <;> ring
  have := key J 0
  simpa [ones, List.range_eq_range'] using this

theorem ones_length (J : ℕ) : (ones J).length = J := by simp [ones]

theorem ones_total (J : ℕ) (F : Bin → ℝ) :
    total F (ones J) = ∑ i ∈ Finset.range J, F ((i:ℝ), (i:ℝ)+1) := by
  induction J with
  | zero => simp [total, ones]
  | succ J ih =>
    have : ones (J+1) = ones J ++ [((J:ℝ), (J:ℝ)+1)] := by simp [ones, List.range_succ]
    rw [this, total_append, ih, Finset.sum_range_succ]
    simp [total]

/-- One stage. -/
theorem stage {a b : Fin g → List Bin} (ha : ∀ i, 1 ≤ (a i).length)
    (hb : ∀ i, (b i).length ≤ J) {M : ℕ} (h1 : ∑ i, (a i).length < M)
    (h2 : M ≤ ∑ i, (b i).length) :
    ∃ c : Fin g → List Bin, (∀ i, c i = a i ∨ c i = b i) ∧ M ≤ ∑ i, (c i).length ∧
      ∑ i, (c i).length < M + J := by
  classical
  let mix := fun (S : Finset (Fin g)) i => if i ∈ S then b i else a i
  have key : ∀ S : Finset (Fin g), (∑ i, (mix S i).length < M) ∨
      ∃ c : Fin g → List Bin, (∀ i, c i = a i ∨ c i = b i) ∧ M ≤ ∑ i, (c i).length ∧
      ∑ i, (c i).length < M + J := by
    intro S
    induction S using Finset.induction_on with
    | empty => left; simpa [mix] using h1
    | @insert j S hj ih =>
      rcases ih with ih | ih
      swap
      · exact Or.inr ih
      have e : ∑ i, (mix (insert j S) i).length + (a j).length =
          ∑ i, (mix S i).length + (b j).length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ (fun i => (mix S i).length) (Finset.mem_univ j)]
        have e1 : ∑ i ∈ Finset.univ.erase j, (mix (insert j S) i).length =
            ∑ i ∈ Finset.univ.erase j, (mix S i).length := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have := Finset.ne_of_mem_erase hi
          simp [mix, this]
        rw [e1]
        simp only [mix, Finset.mem_insert_self, ite_true, hj, ite_false]
        omega
      by_cases hM : ∑ i, (mix (insert j S) i).length < M
      · exact Or.inl hM
      · refine Or.inr ⟨mix (insert j S), fun i => ?_, by omega, ?_⟩
        · simp only [mix]; split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · have := ha j; have := hb j; omega
  rcases key Finset.univ with h | h
  · simp only [mix, Finset.mem_univ, ite_true] at h; omega
  · exact h

/-- Many stages. -/
theorem stages {a : ℕ → Fin g → List Bin} (ha : ∀ t i, 1 ≤ (a t i).length)
    (hb : ∀ t i, (a t i).length ≤ J) {M K m : ℕ} (hM : M + J ≤ K + 1) (hm : 0 < m)
    (h1 : ∑ i, (a 0 i).length ≤ K) (h2 : M ≤ ∑ i, (a m i).length) :
    ∃ c : Fin g → List Bin, ∃ t < m, (∀ i, c i = a t i ∨ c i = a (t+1) i) ∧
      M ≤ ∑ i, (c i).length ∧ ∑ i, (c i).length ≤ K := by
  by_cases h0 : M ≤ ∑ i, (a 0 i).length
  · exact ⟨a 0, 0, hm, fun i => Or.inl rfl, h0, h1⟩
  have : ∃ t, M ≤ ∑ i, (a t i).length := ⟨m, h2⟩
  classical
  let t := Nat.find this
  have ht := Nat.find_spec this
  have ht0 : t ≠ 0 := fun h => h0 (by rw [← h]; exact ht)
  have htm : t ≤ m := Nat.find_min' this h2
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  have hlt : ∑ i, (a s i).length < M := not_le.mp (Nat.find_min this (by omega))
  obtain ⟨c, c1, c2, c3⟩ := stage (ha s) (hb (s+1)) hlt (by rw [← Nat.succ_eq_add_one, ← hs]; exact ht)
  exact ⟨c, s, by omega, c1, c2, by omega⟩

variable (θ F : Fin g → ℝ) (W : Fin g → Path) (w : ℝ)

/-- The total cost of a choice of tilings, and the least cost at price p. -/
def spend (c : Fin g → List Bin) : ℝ := w * ∑ i, F i * total (cost (W i) (θ i) 0 0) (c i)

def least (J : ℕ) (p : ℝ) : ℝ := w * ∑ i, F i * value (θ i) (p / F i) 0 J (W i)

variable {θ F W w}

theorem priced (hF : ∀ i, 0 < F i) (i : Fin g) (p : ℝ) (l : List Bin) :
    F i * total (cost (W i) (θ i) (p/F i) 0) l =
      F i * total (cost (W i) (θ i) 0 0) l + p*l.length := by
  rw [total_price]; have := (hF i).ne'; field_simp

theorem least_le (hF : ∀ i, 0 < F i) (hw : 0 < w) {c : Fin g → List Bin}
    (hc : ∀ i, Tiles 0 J (c i)) (p : ℝ) :
    least θ F W w J p ≤ spend θ F W w c + p*(w*(∑ i, (c i).length : ℕ)) := by
  have : spend θ F W w c + p*(w*(∑ i, (c i).length : ℕ)) =
      w * ∑ i, F i * total (cost (W i) (θ i) (p/F i) 0) (c i) := by
    simp only [priced hF, Finset.sum_add_distrib, spend]
    push_cast; rw [← Finset.mul_sum]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (value_le _ _ _ _ (hc i)) (hF i).le) hw.le

/-- **Tilings with a prescribed number of bins.** The prices are A, A - r, ..., A - m r. -/
theorem sweep (hF : ∀ i, 0 < F i) (hw : 0 < w) (hJ : 1 ≤ J) (hgJ : w*(g*J) ≤ 1) {A r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hA : 0 < A) {s k m : ℕ} (hs : J ≤ s) (hk : 1 ≤ k)
    (h1 : least θ F W w J A - least θ F W w J 0 ≤ A*(w*((k:ℝ)-1))) (h2 : k ≤ g*J + s)
    (h3 : spend θ F W w (fun _ => ones J) + (A-m*r)*(w*(g*J)) ≤ least θ F W w J (A-m*r) + ε) :
    ∃ c : Fin g → List Bin, (∀ i, Tiles 0 J (c i)) ∧ ∑ i, (c i).length + 1 ≤ k ∧
      k ≤ ∑ i, (c i).length + s ∧ ∃ t ≤ m,
        spend θ F W w c + (A-t*r)*(w*(∑ i, (c i).length : ℕ)) ≤
          least θ F W w J (A-t*r) + r + ε := by
  choose L hL hLe using fun (t : ℕ) (i : Fin g) => attained (θ i) ((A-t*r)/F i) 0 J (W i)
  let a : ℕ → Fin g → List Bin := fun t i => if t ≤ m then L t i else ones J
  have hat : ∀ t i, Tiles 0 J (a t i) := fun t i => by
    simp only [a]; split
    · exact hL t i
    · exact ones_tiles J
  have hN : ∀ {c : Fin g → List Bin}, (∀ i, Tiles 0 J (c i)) → w*(∑ i, (c i).length : ℕ) ≤ 1 := by
    intro c hc
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) hgJ
    have : ∑ i, (c i).length ≤ g*J :=
      (Finset.sum_le_sum fun i _ => (tiles_length (hc i) hJ).2).trans (by simp)
    exact_mod_cast this
  have hbest : ∀ t, spend θ F W w (L t) + (A-t*r)*(w*(∑ i, (L t i).length : ℕ)) =
      least θ F W w J (A-t*r) := by
    intro t
    simp only [least, hLe, priced hF, Finset.sum_add_distrib, spend]
    push_cast; rw [← Finset.mul_sum]; ring
  -- the first count
  have hstart : ∑ i, (a 0 i).length ≤ k-1 := by
    have b1 := hbest 0
    have b2 := least_le (θ := θ) (W := W) hF hw (hL 0) 0
    rw [zero_mul, add_zero] at b2
    simp only [Nat.cast_zero, zero_mul, sub_zero] at b1
    have b3 : A*(w*(∑ i, (L 0 i).length : ℕ)) ≤ A*(w*((k:ℝ)-1)) := by linarith
    have b4 := le_of_mul_le_mul_left (le_of_mul_le_mul_left b3 hA) hw
    simp only [a, Nat.zero_le, ite_true]
    have b5 : ((∑ i, (L 0 i).length : ℕ):ℝ) + 1 ≤ k := by linarith
    have : ∑ i, (L 0 i).length + 1 ≤ k := by exact_mod_cast b5
    omega
  have hend : k - s ≤ ∑ i, (a (m+1) i).length := by
    simp only [a, show ¬ (m+1 ≤ m) by omega, ite_false, ones_length, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨c, t, ht, hc, c1, c2⟩ : ∃ c : Fin g → List Bin, ∃ t < m+1,
      (∀ i, c i = a t i ∨ c i = a (t+1) i) ∧ k - s ≤ ∑ i, (c i).length ∧
      ∑ i, (c i).length ≤ k-1 := by
    by_cases hks : k ≤ s
    · exact ⟨a 0, 0, by omega, fun i => Or.inl rfl, by omega, hstart⟩
    exact stages (fun t i => (tiles_length (hat t i) hJ).1)
      (fun t i => (tiles_length (hat t i) hJ).2) (by omega) (by omega) hstart hend
  have hct : ∀ i, Tiles 0 J (c i) := fun i => by rcases hc i with h | h <;> rw [h] <;> exact hat _ _
  refine ⟨c, hct, by omega, by omega, t, by omega, ?_⟩
  have htm : t ≤ m := by omega
  set p := A - t*r with hp
  have total_eq : ∀ d : Fin g → List Bin, spend θ F W w d + p*(w*(∑ i, (d i).length : ℕ)) =
      w * ∑ i, F i * total (cost (W i) (θ i) (p/F i) 0) (d i) := fun d => by
    simp only [priced hF, Finset.sum_add_distrib, spend]
    push_cast; rw [← Finset.mul_sum]; ring
  have low : ∀ i l, Tiles 0 J l → F i * value (θ i) (p/F i) 0 J (W i) ≤
      F i * total (cost (W i) (θ i) (p/F i) 0) l := fun i l hl =>
    mul_le_mul_of_nonneg_left (value_le _ _ _ _ hl) (hF i).le
  have hLt : ∀ i, F i * total (cost (W i) (θ i) (p/F i) 0) (L t i) =
      F i * value (θ i) (p/F i) 0 J (W i) := fun i => by rw [hLe]
  rcases htm.eq_or_lt with e | hlt
  · -- the last stage
    subst e
    have h4 : w * ∑ i, F i * total (cost (W i) (θ i) (p/F i) 0) (c i) ≤
        w * ∑ i, F i * total (cost (W i) (θ i) (p/F i) 0) (ones J) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hw.le
      rcases hc i with h | h <;> rw [h]
      · simp only [a, le_refl, ite_true]
        rw [hLt]; exact low i _ (ones_tiles J)
      · simp [a]
    rw [total_eq]
    refine h4.trans ?_
    rw [← total_eq fun _ => ones J]
    simp only [ones_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; linarith
  · have h4 : w * ∑ i, F i * total (cost (W i) (θ i) (p/F i) 0) (c i) ≤
        w * ∑ i, (F i * value (θ i) (p/F i) 0 J (W i) + r*(c i).length) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hw.le
      rcases hc i with h | h <;> rw [h]
      · simp only [a, htm, ite_true]
        rw [hLt]; exact le_add_of_nonneg_right (by positivity)
      · simp only [a, show t+1 ≤ m by omega, ite_true]
        have e1 := priced (θ := θ) (W := W) hF i p (L (t+1) i)
        have e2 := priced (θ := θ) (W := W) hF i (A-((t+1:ℕ):ℝ)*r) (L (t+1) i)
        have e3 : F i * total (cost (W i) (θ i) ((A-((t+1:ℕ):ℝ)*r)/F i) 0) (L (t+1) i) ≤
            F i * total (cost (W i) (θ i) ((A-((t+1:ℕ):ℝ)*r)/F i) 0) (L t i) := by
          rw [← hLe (t+1) i]
          exact mul_le_mul_of_nonneg_left (value_le _ _ _ _ (hL t i)) (hF i).le
        have e4 := priced (θ := θ) (W := W) hF i (A-((t+1:ℕ):ℝ)*r) (L t i)
        have e5 := priced (θ := θ) (W := W) hF i p (L t i)
        rw [← hLt i]
        push_cast at *
        have : 0 ≤ r*((L t i).length:ℝ) := by positivity
        simp only [hp] at *
        linarith
    rw [total_eq]
    refine h4.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h5 := mul_le_mul_of_nonneg_left (hN hct) hr
    push_cast at h5
    unfold least
    linarith

end OracleCount.CountCurve
