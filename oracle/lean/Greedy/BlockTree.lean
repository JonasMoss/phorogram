import Greedy.BlockChance

/-!
# Greedy trees in a block

`treeOn` is the set of cuts of greedy splitting from j equal parts of a block. For every place y and
every width h of the repeated halving, the tree has a cut near the middle of the cell of y, outside an
event whose probability decays like the 16th power of the signal-to-noise ratio (`block_cut`). So the
tree has a cut within u of y (`near_cut`). The events do not depend on the line, on the ties or on j.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

variable {X : List ℝ}

/-- The end number s of j equal parts of [P,Q]. -/
def node (X : List ℝ) (P Q : ℝ) (j s : ℕ) : Cut X := cutAt X (P + (Q-P)*s/j)

theorem node_x (P Q : ℝ) (j s : ℕ) : (node X P Q j s).x = P + (Q-P)*s/j := rfl

/-- All cuts of a rule that starts from j equal parts of [P,Q]. -/
def treeOn (pick : Rule X) (P Q : ℝ) (j : ℕ) : Set (Cut X) :=
  {c | ∃ s < j, ∃ d, c ∈ cuts pick d (node X P Q j s) (node X P Q j (s+1))}

theorem node_mem {P Q : ℝ} (h : P < Q) {j s : ℕ} (hs : s < j) : P ≤ (node X P Q j s).x ∧
    (node X P Q j s).x < (node X P Q j (s+1)).x ∧ (node X P Q j (s+1)).x ≤ Q := by
  have hj : (0:ℝ) < j := by exact_mod_cast (Nat.zero_le s).trans_lt hs
  have h1 : ((s+1:ℕ):ℝ) ≤ j := by exact_mod_cast hs
  have h2 : 0 < Q-P := sub_pos.mpr h
  simp only [node_x]
  refine ⟨by have : 0 ≤ (Q-P)*s/j := by positivity
             linarith, ?_, ?_⟩
  · have : (Q-P)*s/j < (Q-P)*(s+1:ℕ)/j := by
      apply div_lt_div_of_pos_right _ hj
      push_cast; nlinarith
    linarith
  · have : (Q-P)*(s+1:ℕ)/j ≤ Q-P := by
      rw [div_le_iff₀ hj]; exact mul_le_mul_of_nonneg_left h1 h2.le
    linarith

theorem treeOn_mem {a β P Q : ℝ} (hP : 0 ≤ P) (h : P < Q) (hQ : Q ≤ 1) {pick : Rule X}
    (hp : Greedy (lineAt a β) pick) {j : ℕ} {c : Cut X} (hc : c ∈ treeOn pick P Q j) : P < c.x ∧ c.x < Q := by
  obtain ⟨s, hs, d, hd⟩ := hc
  obtain ⟨h1, h2, h3⟩ := node_mem (X := X) h hs
  have := (hp.cuts_ok d (hP.trans h1) h2 (h3.trans hQ)).mem c hd
  exact ⟨h1.trans_lt this.1, this.2.trans_le h3⟩

/-- **A cut near the middle of the cell that contains y**, for all lines, rules and starts at once. -/
theorem block_cut : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b h ρ y : ℝ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < b → 0 < h → 0 < ρ → ρ ≤ h/4 → 1 ≤ n*v*h →
    y ∈ Icc P Q →
    ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ C*(v/(n*b^2*h*ρ^2))^16 ∧
      ∀ X ∉ Bad, ∀ a β : ℝ, b ≤ |β| → 25600*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*h*ρ^2 →
        ∀ pick : Rule (List.ofFn X), Greedy (lineAt a β) pick → ∀ j i : ℕ, 0 < j → h*(j*2^i) = Q-P →
          ∃ m < j*2^i, P+h*m ≤ y ∧ y ≤ P+h*(m+1) ∧
            ∃ c ∈ treeOn pick P Q j, |c.x - (P+h*(m+1/2))| ≤ 2*ρ := by
  obtain ⟨C, hC, H⟩ := quiet_prob
  refine ⟨C, hC, fun f g hD n hn P Q v b h ρ y hP hPQ hQ hv hb hh hρ hρ' hnv hy => ?_⟩
  obtain ⟨Bad, hB, hX⟩ := H f g hD n hn P Q v b h ρ y hP hPQ hQ hv hb hh hρ hnv
  refine ⟨Bad, hB, fun X hXB a β hβ hdr pick hp j i hj hji => ?_⟩
  have hq := hX X hXB a β hdr
  have hβ0 : β ≠ 0 := abs_pos.mp (hb.trans_le hβ)
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  set H1 : ℝ := h*2^i with hH1
  have hH0 : 0 < H1 := by positivity
  have hw : (Q-P)/j = H1 := by rw [← hji, hH1]; field_simp
  -- the starting part that contains y
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s < j, P + H1*s ≤ y ∧ y ≤ P+H1*(s+1) := by
    rcases hy.2.eq_or_lt with he | hlt
    · have hc : ((j-1:ℕ):ℝ) = j-1 := by rw [Nat.cast_sub hj]; simp
      have hjH : H1*j = Q-P := by rw [← hji, hH1]; ring
      refine ⟨j-1, by omega, ?_, ?_⟩ <;> rw [hc, he] <;> nlinarith
    · have h0 : 0 ≤ (y-P)/H1 := div_nonneg (sub_nonneg.mpr hy.1) hH0.le
      refine ⟨⌊(y-P)/H1⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt h0, div_lt_iff₀ hH0]
        have : (j:ℝ)*H1 = Q-P := by rw [← hji, hH1]; ring
        linarith
      · have := Nat.floor_le h0
        rw [le_div_iff₀ hH0] at this; linarith
      · have := (Nat.lt_floor_add_one ((y-P)/H1)).le
        rw [div_le_iff₀ hH0] at this; linarith
  have e : ∀ t : ℕ, (node (List.ofFn X) P Q j t).x = P + H1*t := by
    intro t; rw [node_x, ← hw]; ring
  obtain ⟨hn1, hn2, hn3⟩ := node_mem (X := List.ofFn X) hPQ hs
  have k1 : P + h*((s*2^i : ℕ):ℝ) = P+H1*s := by rw [hH1]; push_cast; ring
  have k2 : P + h*(((s*2^i : ℕ):ℝ)+2^i) = P+H1*(s+1) := by rw [hH1]; push_cast; ring
  have hz : 0 ≤ ρ*(5/6:ℝ)^i := by positivity
  obtain ⟨m, hm1, hm2, hm3, hm4, c, hc, hc2⟩ := chain_cut hβ0 hp hP hQ hh hρ hρ' (o := P) (ε := b*h*ρ/40) (by
      have := mul_le_mul_of_nonneg_right hβ (mul_pos hh hρ).le
      linarith) hq i (s*2^i) hn1 hn3 (by rw [k1, e]; simpa using hz)
      (by rw [k2, e]; push_cast; simpa using hz) (by rw [k1]; exact hs1) (by rw [k2]; exact hs2)
  refine ⟨m, ?_, hm3, hm4, c, ⟨s, hs, _, hc⟩, hc2⟩
  calc m < s*2^i+2^i := hm2
    _ = (s+1)*2^i := by ring
    _ ≤ j*2^i := Nat.mul_le_mul_right _ hs

/-- A width of the form w/2^i between u/2 and u. -/
theorem dyadic_width {w u : ℝ} (hu : 0 < u) (huw : u ≤ w) : ∃ i : ℕ, u/2 < w/2^i ∧ w/2^i ≤ u := by
  have hw := hu.trans_le huw
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near (x := w/u) (y := 2) (by rw [le_div_iff₀ hu]; linarith) (by norm_num)
  rw [le_div_iff₀ hu] at hi1
  rw [div_lt_iff₀ hu] at hi2
  rcases hi1.eq_or_lt with h | h
  · refine ⟨i, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; have : 0 < 2^i*u := by positivity
      linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · refine ⟨i+1, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity), pow_succ]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith

/-- **The tree from one bin has a cut within u of y.** -/
theorem near_cut : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v b u y : ℝ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 0 < b → 0 < u → u ≤ Q-P → 2 ≤ n*v*u →
    y ∈ Icc P Q →
    ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ C*(v/(n*b^2*u^3))^16 ∧
      ∀ X ∉ Bad, ∀ a β : ℝ, b ≤ |β| → 3276800*(∫ x in P..Q, (f x - lineAt a β x)^2) ≤ b^2*u^3 →
        ∀ pick : Rule (List.ofFn X), Greedy (lineAt a β) pick → ∃ c ∈ treeOn pick P Q 1, |c.x - y| ≤ u := by
  obtain ⟨C, hC, H⟩ := block_cut
  refine ⟨C*128^16, by positivity, fun f g hD n hn P Q v b u y hP hPQ hQ hv hb hu huw hnv hy => ?_⟩
  obtain ⟨i, hi1, hi2⟩ := dyadic_width hu huw
  set h := (Q-P)/2^i with hh
  have hh0 : 0 < h := (by positivity : 0 < u/2).trans hi1
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hu.le
    linarith
  have hnvh : 1 ≤ n*v*h := by
    have : n*v*(u/2) ≤ n*v*h := mul_le_mul_of_nonneg_left hi1.le (by positivity)
    linarith
  have h3 : u^3/128 ≤ h*(h/4)^2 := by
    have := pow_le_pow_left₀ (by positivity) hi1.le 3
    calc u^3/128 = (u/2)^3/16 := by ring
      _ ≤ h^3/16 := by linarith
      _ = _ := by ring
  obtain ⟨Bad, hB, hX⟩ := H f g hD n hn P Q v b h (h/4) y hP hPQ hQ hv hb hh0 (by positivity) le_rfl hnvh hy
  refine ⟨Bad, hB.trans ?_, fun X hXB a β hβ hdr pick hp => ?_⟩
  · rw [mul_assoc C, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 16) hC
    calc v/(n*b^2*h*(h/4)^2) ≤ v/(n*b^2*(u^3/128)) := by
          apply div_le_div_of_nonneg_left hv0.le (by positivity)
          have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ n*b^2)
          linarith
      _ = _ := by field_simp
  · obtain ⟨m, -, hm1, hm2, c, hc, hc2⟩ := hX X hXB a β hβ (by
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
      nlinarith) pick hp 1 i one_pos (by rw [hh]; push_cast; field_simp)
    refine ⟨c, hc, ?_⟩
    rw [abs_le] at *
    constructor <;> linarith [hc2.1, hc2.2]

end GreedyBlock
