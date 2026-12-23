module

public import PhiFinite.CellsDefs

/-! # The new bins on one side of a pin

One side of Lemma P in section 8 of `oracle/notes/phi-law-finite.md`. The space between the pin and
the next knot that stays is one bin if it is shorter than 2, and two bins if not. The middle point
is even. The estimates are those of `left_cost` and `right_cost` in `SharpCount.Pinning`. There they
are about least costs. Here the bins themselves are needed. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

variable {δ γ : ℝ} {W : ℕ → ℝ} {p q c : ℕ}

/-- An even point next to the middle. -/
def evenMid (p q : ℕ) : ℕ := 2 * ((p + q + 1) / 4)

theorem evenMid_even (p q : ℕ) : Even (evenMid p q) := even_two_mul _

theorem evenMid_diff (hδ : 0 < δ) (p q : ℕ) :
    |wid δ p (evenMid p q) - wid δ (evenMid p q) q| ≤ 2*δ := by
  have k3 : (2*(evenMid p q : ℕ) : ℝ) ≤ p + q + 2 := by
    exact_mod_cast (by unfold evenMid; omega)
  have k4 : (p + q : ℝ) ≤ 2*(evenMid p q : ℕ)+2 := by
    exact_mod_cast (by unfold evenMid; omega)
  have e : wid δ p (evenMid p q) - wid δ (evenMid p q) q =
      (2*(evenMid p q : ℕ) - (p+q))*δ := by unfold wid; ring
  rw [e, abs_mul, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hδ.le

/-- A bin of length at least 2 has many cells. -/
theorem cells_many (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (h : 2 ≤ wid δ p q) : p + 8 ≤ q := by
  have h1 : (8:ℝ) ≤ (q:ℝ) - p := by
    unfold wid at h
    nlinarith
  have : ((p+8 : ℕ):ℝ) ≤ q := by push_cast; linarith
  exact_mod_cast this

/-- The new bins to the left of the pin. -/
theorem left_bins (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (h : p < c)
    (hh : γ/2 ≤ wid δ p c) (hf : ∀ x, p ≤ x → x ≤ c → Flat δ W γ c x) :
    (wid δ p c ≤ 2 → stepOf (cst δ W) p c ≤ 2*γ + wid δ p c ^ 3/12) ∧
      (2 ≤ wid δ p c → stepOf (cst δ W) p (evenMid p c) + stepOf (cst δ W) (evenMid p c) c ≤
        3/100*wid δ p c ^ 3) := by
  have key (x : ℕ) (hx : x ≤ c) : |(x:ℝ) - c| * δ = wid δ x c := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hx))]; rfl
  have hw := wid_pos hδ h
  have hp := hf p le_rfl h.le
  constructor <;> intro h2
  · have h3 := hp.1 (by rwa [key p h.le])
    rw [stepOf_cst hδ h]
    have h5 : (W c - W p)^2 ≤ γ^2 := by rw [← sq_abs, abs_sub_comm]; gcongr
    have h6 : (W c - W p)^2/wid δ p c ≤ 2*γ := by
      rw [div_le_iff₀ hw]; nlinarith
    linarith
  · have hc := cells_many hδ hδ1 h2
    have k1 : p < evenMid p c := by unfold evenMid; omega
    have k2 : evenMid p c < c := by unfold evenMid; omega
    have hd := evenMid_diff hδ p c
    set k := evenMid p c
    have h3 := hp.2 (by rwa [key p h.le])
    have h4 := flat_mid (hf k k1.le k2.le)
    rw [key _ h.le] at h3
    rw [key _ k2.le] at h4
    have h5 := two_bins h2 hγ1 (wid_add δ p k c) (hd.trans (by linarith)) h3 h4
    rw [stepOf_cst hδ k1, stepOf_cst hδ k2]
    have e1 : (W k - W p)^2 = (W p - W c - (W k - W c))^2 := by ring
    have e2 : (W c - W k)^2 = (W k - W c)^2 := by ring
    rw [e1, e2]
    exact h5

/-- The mirror image of `left_bins`. -/
theorem right_bins (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (h : c < q)
    (hh : γ/2 ≤ wid δ c q) (hf : ∀ x, c ≤ x → x ≤ q → Flat δ W γ c x) :
    (wid δ c q ≤ 2 → stepOf (cst δ W) c q ≤ 2*γ + wid δ c q ^ 3/12) ∧
      (2 ≤ wid δ c q → stepOf (cst δ W) c (evenMid c q) + stepOf (cst δ W) (evenMid c q) q ≤
        3/100*wid δ c q ^ 3) := by
  have key (x : ℕ) (hx : c ≤ x) : |(x:ℝ) - c| * δ = wid δ c x := by
    rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hx))]; rfl
  have hw := wid_pos hδ h
  have hp := hf q h.le le_rfl
  constructor <;> intro h2
  · have h3 := hp.1 (by rwa [key q h.le])
    rw [stepOf_cst hδ h]
    have h5 : (W q - W c)^2 ≤ γ^2 := by rw [← sq_abs]; gcongr
    have h6 : (W q - W c)^2/wid δ c q ≤ 2*γ := by
      rw [div_le_iff₀ hw]; nlinarith
    linarith
  · have hc := cells_many hδ hδ1 h2
    have k1 : c < evenMid c q := by unfold evenMid; omega
    have k2 : evenMid c q < q := by unfold evenMid; omega
    have hd := evenMid_diff hδ c q
    set k := evenMid c q
    have h3 := hp.2 (by rwa [key q h.le])
    have h4 := flat_mid (hf k k1.le k2.le)
    rw [key _ h.le] at h3
    rw [key _ k1.le] at h4
    rw [abs_sub_comm] at hd
    have h5 := two_bins h2 hγ1 ((add_comm _ _).trans (wid_add δ c k q))
      (hd.trans (by linarith)) h3 h4
    rw [stepOf_cst hδ k1, stepOf_cst hδ k2]
    have e1 : (W q - W k)^2 = (W q - W c - (W k - W c))^2 := by ring
    rw [e1]
    linarith

/-- The new interior knots of one side, their cost and the lengths of the new bins. -/
theorem side_new (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ1 : γ ≤ 1/64) {G : ℕ} (hG0 : 0 < G*δ)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hg : G*δ ≤ wid δ p q)
    (h1 : wid δ p q ≤ 2 → stepOf (cst δ W) p q ≤ 2*γ + wid δ p q ^ 3/12)
    (h2 : 2 ≤ wid δ p q → stepOf (cst δ W) p (evenMid p q) + stepOf (cst δ W) (evenMid p q) q ≤
      3/100*wid δ p q ^ 3) :
    ∃ A : Finset ℕ, (∀ k ∈ A, Even k ∧ p < k ∧ k < q) ∧ ∀ π : Finset ℕ, p ∈ π → q ∈ π →
      (∀ k, p < k → k < q → (k ∈ π ↔ k ∈ A)) →
        tot (cst δ W) π p q ≤ (wid δ p q - G*δ)^3/12 + 3*γ ∧
          ∀ i j, Next π i j → p ≤ i → j ≤ q → γ/2 ≤ wid δ i j := by
  have key (U : ℝ) (u1 : wid δ p q ≤ 2 → U ≤ 2*γ + wid δ p q ^ 3/12)
      (u2 : 2 ≤ wid δ p q → U ≤ 3/100*wid δ p q ^ 3) : U ≤ (wid δ p q - G*δ)^3/12 + 3*γ := by
    have := side_compare hG0 hg hG1 hγ1 le_rfl (by norm_num) u1 u2
    linarith
  rcases lt_or_ge (wid δ p q) 2 with h3 | h3
  · refine ⟨∅, by simp, fun π hp hq hA => ?_⟩
    have hn : ∀ k ∈ π, p < k → q ≤ k := fun k hk h4 => by
      by_contra h5
      exact absurd ((hA k h4 (not_le.1 h5)).1 hk) (Finset.notMem_empty k)
    refine ⟨?_, fun i j hij h4 h5 => ?_⟩
    · rw [tot_bin hp hq hn]
      exact key _ h1 fun h4 => absurd h4 (not_le.2 h3)
    · have h0 := hij.2.2.1
      have h6 : i = p := by
        by_contra h6
        have := hn i hij.1 (by omega)
        omega
      have h7 := hn j hij.2.1 (by omega)
      rw [h6, show j = q by omega]
      linarith
  · have hc := cells_many hδ hδ1 h3
    have k1 : p < evenMid p q := by unfold evenMid; omega
    have k2 : evenMid p q < q := by unfold evenMid; omega
    have hd := evenMid_diff hδ p q
    have he := evenMid_even p q
    have hs := h2 h3
    have hw := wid_add δ p (evenMid p q) q
    set k := evenMid p q
    rw [abs_le] at hd
    refine ⟨{k}, by simpa using ⟨he, k1, k2⟩, fun π hp hq hA => ?_⟩
    have hk : k ∈ π := (hA k k1 k2).2 (Finset.mem_singleton_self k)
    have n1 : ∀ x ∈ π, p < x → k ≤ x := fun x hx h4 => by
      by_contra h5
      have := Finset.mem_singleton.1 ((hA x h4 (by omega)).1 hx)
      omega
    have n2 : ∀ x ∈ π, k < x → q ≤ x := fun x hx h4 => by
      by_contra h5
      have := Finset.mem_singleton.1 ((hA x (by omega) (by omega)).1 hx)
      omega
    refine ⟨?_, fun i j hij h4 h5 => ?_⟩
    · rw [tot_add _ π k1.le k2.le, tot_bin hp hk n1, tot_bin hk hq n2]
      exact key _ (fun h4 => by
        have h5 : wid δ p q = 2 := le_antisymm h4 h3
        rw [h5] at hs ⊢
        linarith) fun _ => hs
    · obtain ⟨hi, hj, hlt, hn⟩ := hij
      rcases le_or_gt k i with h6 | h6
      · have h7 : i = k := by
          by_contra h7
          have := n2 i hi (by omega)
          omega
        have h8 := n2 j hj (by omega)
        rw [h7, show j = q by omega]
        linarith
      · have h7 : i = p := by
          by_contra h7
          have := n1 i hi (by omega)
          omega
        have h8 := n1 j hj (by omega)
        have h9 := hn k hk
        rw [h7, show j = k by omega]
        linarith

end OracleCount.PhiFinite
