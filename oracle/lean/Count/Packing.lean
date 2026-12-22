module

public import Count.TubePath
public import Count.Success

/-! Place interlaced groups of guarded windows on a fixed interval.
The guards are disjoint within each group. The central windows are
disjoint even between groups. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount

theorem packing {W L d T : ℝ} {m : ℕ} (hL : 0 < L) (hd : 0 < d)
    (hW : 2*(8*L+2*d) ≤ W) (hm : 0 < m) (hT : W*(m:ℝ)^4 ≤ T) :
    ∃ p : Fin (m^3) → Fin m → ℝ,
      (∀ j i, 0 ≤ p j i-4*L-W*(m:ℝ)^3/4 ∧ p j i+2*d+4*L+W*(m:ℝ)^3/4 ≤ T) ∧
      (∀ j, Pairwise (fun i k => Disjoint
        (zone T (p j i-4*L-W*(m:ℝ)^3/4) (p j i+2*d+4*L+W*(m:ℝ)^3/4))
        (zone T (p j k-4*L-W*(m:ℝ)^3/4) (p j k+2*d+4*L+W*(m:ℝ)^3/4)))) ∧
      Pairwise (fun u v : Fin (m^3) × Fin m => Disjoint
        (Ioc (p u.1 u.2) (p u.1 u.2+d)) (Ioc (p v.1 v.2) (p v.1 v.2+d))) := by
  have hw : 0 < W := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  let M := W*(m:ℝ)^3
  let p (j : Fin (m^3)) (i : Fin m) := 4*L + M/4 + W/2*j.val + M*i.val
  have hM : W ≤ M := le_mul_of_one_le_right hw.le
    (one_le_pow₀ (by exact_mod_cast hm : (1:ℝ) ≤ m))
  have hM₀ := hw.trans_le hM
  have hj (j : Fin (m^3)) : W/2*j.val + W/2 ≤ M/2 := by
    have h : (j.val:ℝ) + 1 ≤ (m:ℝ)^3 := by exact_mod_cast j.isLt
    unfold M
    linarith only [mul_le_mul_of_nonneg_left h hw.le]
  have hi {i k : Fin m} (hik : i < k) : M*i.val + M ≤ M*k.val := by
    have h : (i.val:ℝ)+1 ≤ (k.val:ℝ) := by exact_mod_cast hik
    linarith only [mul_le_mul_of_nonneg_left h hM₀.le]
  have sep (j j' : Fin (m^3)) {i k : Fin m} (hik : i < k) : p j i + d ≤ p j' k := by
    unfold p
    linarith only [hi hik, hj j, hL, hd, hW, hM₀, show 0 ≤ W/2*j'.val by positivity]
  refine ⟨p,?_,?_,?_⟩
  · intro j i
    have h : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    have h' : M*m ≤ T := by unfold M; convert hT using 1; ring
    unfold p
    constructor
    · linarith only [show 0 ≤ W/2*j.val by positivity, show 0 ≤ M*i.val by positivity]
    · linarith only [hj j, hW, h', mul_le_mul_of_nonneg_left h hM₀.le]
  · intro j
    have hsep {i k : Fin m} (hik : i < k) :
        Disjoint (zone T (p j i-4*L-W*(m:ℝ)^3/4) (p j i+2*d+4*L+W*(m:ℝ)^3/4))
          (zone T (p j k-4*L-W*(m:ℝ)^3/4) (p j k+2*d+4*L+W*(m:ℝ)^3/4)) := by
      apply Ioc_disjoint_Ioc_of_le
      apply div_le_div_of_nonneg_right _ ht.le
      unfold p
      change _ + M/4 ≤ _ - M/4
      linarith only [hi hik,hM,hW]
    intro i k hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact hsep h
    · exact (hsep h).symm
  · rintro ⟨j,i⟩ ⟨j',k⟩ hne
    have hsep {s t : Fin (m^3)} (hst : s < t) : p s i + d ≤ p t i := by
      have h : (s.val:ℝ)+1 ≤ (t.val:ℝ) := by exact_mod_cast hst
      unfold p
      linarith only [mul_le_mul_of_nonneg_left h hw.le, hL, hd, hW]
    rcases lt_trichotomy i k with h | rfl | h
    · exact Ioc_disjoint_Ioc_of_le (sep j j' h)
    · rcases lt_or_gt_of_ne (show j ≠ j' from fun heq => hne (by rw [heq])) with h | h
      · exact Ioc_disjoint_Ioc_of_le (hsep h)
      · exact (Ioc_disjoint_Ioc_of_le (hsep h)).symm
    · exact (Ioc_disjoint_Ioc_of_le (sep j' j h)).symm

/-- Count all successful centers, preserving the disjoint central windows. -/
theorem packed_successes {m : ℕ} {d q : ℝ} {p : Fin (m^3) → Fin m → ℝ}
    {P : ℝ → Prop} (hd : 0 < d)
    (hdis : Pairwise (fun u v : Fin (m^3) × Fin m => Disjoint
      (Ioc (p u.1 u.2) (p u.1 u.2+d)) (Ioc (p v.1 v.2) (p v.1 v.2+d))))
    (S : Fin (m^3) → Finset (Fin m))
    (hc : ∀ j, q*m ≤ ((S j).card:ℝ)) (hp : ∀ j, ∀ i ∈ S j, P (p j i)) :
    ∃ s : Finset ℝ, (m:ℝ)^4*q ≤ (s.card:ℝ) ∧ (∀ x ∈ s, P x) ∧
      (↑s : Set ℝ).PairwiseDisjoint (fun x => Ioc x (x+d)) := by
  let f (u : Fin (m^3) × Fin m) := p u.1 u.2
  let A := Finset.univ.filter fun u : Fin (m^3) × Fin m => u.2 ∈ S u.1
  have hf : Function.Injective f := by
    intro u v h
    by_contra hne
    have hu : f u + d ∈ Ioc (f u) (f u + d) := ⟨by linarith,le_rfl⟩
    exact disjoint_left.mp (hdis hne) hu (h ▸ hu)
  refine ⟨A.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hf]
    have hA : (A.card:ℝ) = ∑ j, ((S j).card:ℝ) := by
      unfold A
      rw [← Finset.sum_boole, Fintype.sum_prod_type]
      simp
    rw [hA]
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact le_of_eq (by ring)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact hp _ _ (Finset.mem_filter.mp hu).2
  · intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact hdis (show u ≠ v from fun h => hxy (congrArg f h))

end OracleCount
