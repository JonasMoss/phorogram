module

public import Count.Replacement
public import Count.BufferBase

/-! Trim the two outer intervals one bin at a time. Every such bin has
time width at least ρ/2. The remaining interval bridges the central block. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount

theorem Patch.singleton {allowed : ℝ → Prop} {x y : ℝ} (hxy : x < y)
    (hx : allowed x) (hy : allowed y) : Patch allowed x y {(x,y)} := by
  constructor
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨le_rfl, hxy, le_rfl⟩
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨hx, hy⟩
  · intro e he f hf
    exact Or.inl ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hf).symm)
  · exact fun t ht => ⟨(x,y), Finset.mem_singleton_self _, ht⟩

theorem buffer_patch {n G : ℕ} {X : Fin n → ℝ} {allowed : ℝ → Prop}
    {T l r p d ρ R W : ℝ}
    (hall : ∀ x, OnGrid G x → allowed x) (hG : 0 < G) (hT : 0 < T)
    (hd : 0 < d) (hρ : 0 < ρ) (hρ' : 4*ρ ≤ d) (hmesh : 2*T/(G:ℝ) ≤ ρ/2)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (hal : allowed l) (har : allowed r)
    (hleft : T*cdf l ≤ p) (hright : p+2*d ≤ T*cdf r) (hR : 0 ≤ R)
    (hcost : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      ((ρ/2 ≤ T*cdf y - T*cdf x ∧ T*cdf y - T*cdf x ≤ 2*ρ ∧
        (T*cdf y ≤ p ∨ p+2*d ≤ T*cdf x)) →
          (n:ℝ)*sampleLoss X x y ≤ R*(T*cdf y - T*cdf x)) ∧
      ((T*cdf x ≤ p ∧ p+2*d ≤ T*cdf y ∧ T*cdf y - T*cdf x ≤ 3*d) →
        (n:ℝ)*sampleLoss X x y ≤ W)) :
    ∃ C, Patch allowed l r C ∧ (n:ℝ)*totalLoss X C ≤ W + R*(T*cdf r - T*cdf l) := by
  have ht : StrictMonoOn (fun x => T*cdf x) (Icc (0:ℝ) 1) :=
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (strictMonoOn_cdf hx hy hxy) hT
  have step {u v t : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
      (hlo : T*cdf u + ρ ≤ t) (hhi : t + ρ ≤ T*cdf v) :
      ∃ z ∈ Ioo u v, allowed z ∧ t - ρ/2 ≤ T*cdf z ∧ T*cdf z ≤ t := by
    have h0 : 0 ≤ T*cdf u := by
      simpa [cdf] using ht.monotoneOn (left_mem_Icc.mpr zero_le_one) hu hu.1
    have h1 : T*cdf v ≤ T := by
      simpa [cdf] using ht.monotoneOn hv (right_mem_Icc.mpr zero_le_one) hv.2
    obtain ⟨z,hz,hg,hzt,htz⟩ := time_grid hG hT (t := t) (by linarith) (by linarith)
    have hlz : T*cdf u < T*cdf z := by linarith
    have hzr : T*cdf z < T*cdf v := by linarith
    exact ⟨z, ⟨(ht.lt_iff_lt hu hz).mp hlz, (ht.lt_iff_lt hz hv).mp hzr⟩,
      hall z hg, by linarith, hzt⟩
  suffices H : ∀ j : ℕ, ∀ u ∈ Icc l r, ∀ v ∈ Icc l r, u < v →
      allowed u → allowed v → T*cdf u ≤ p → p+2*d ≤ T*cdf v →
      T*cdf v - T*cdf u < (j:ℝ)*(ρ/2) →
      ∃ C, Patch allowed u v C ∧ (n:ℝ)*totalLoss X C ≤ W + R*(T*cdf v - T*cdf u) by
    obtain ⟨j,hj⟩ := exists_nat_gt ((T*cdf r - T*cdf l)/(ρ/2))
    exact H j l (left_mem_Icc.mpr hlr.le) r (right_mem_Icc.mpr hlr.le) hlr hal har hleft hright
      ((div_lt_iff₀ (by positivity)).mp hj)
  intro j
  induction j with
  | zero =>
    intro u _ v _ _ _ _ h₁ h₂ hw
    rw [Nat.cast_zero, zero_mul] at hw
    linarith only [hd, h₁, h₂, hw]
  | succ j ih =>
    intro u hu v hv huv hau hav h₁ h₂ hw
    rw [Nat.cast_succ, add_mul, one_mul] at hw
    have hsub := Icc_subset_Icc hl hr
    have hu' := hsub hu
    have hv' := hsub hv
    by_cases hL : 2*ρ ≤ p - T*cdf u
    · obtain ⟨z,⟨huz,hzv⟩,haz,hlo,hhi⟩ := step hu' hv' (t := T*cdf u + ρ) le_rfl (by linarith)
      have hz : z ∈ Icc l r := ⟨hu.1.trans huz.le, hzv.le.trans hv.2⟩
      have hzp : T*cdf z ≤ p := by linarith
      have hpiece := (hcost u hu z hz huz).1 ⟨by linarith, by linarith, Or.inl hzp⟩
      obtain ⟨C,hC,hb⟩ := ih z hz v hv hzv haz hav hzp h₂ (by linarith)
      have hs := Patch.singleton huz hau haz
      refine ⟨_, hs.append hC huz.le hzv.le, ?_⟩
      rw [hs.loss_append hC X, mul_add, show totalLoss X {(u,z)} = sampleLoss X u z
        by simp [totalLoss]]
      linarith only [hpiece,hb]
    by_cases hR' : 2*ρ ≤ T*cdf v - (p+2*d)
    · obtain ⟨z,⟨huz,hzv⟩,haz,hlo,hhi⟩ := step hu' hv' (t := T*cdf v - ρ)
        (by linarith) (by linarith)
      have hz : z ∈ Icc l r := ⟨hu.1.trans huz.le, hzv.le.trans hv.2⟩
      have hpz : p+2*d ≤ T*cdf z := by linarith
      have hpiece := (hcost z hz v hv hzv).1 ⟨by linarith, by linarith, Or.inr hpz⟩
      obtain ⟨C,hC,hb⟩ := ih u hu z hz huz hau haz h₁ hpz (by linarith)
      have hs := Patch.singleton hzv haz hav
      refine ⟨_, hC.append hs huz.le hzv.le, ?_⟩
      rw [hC.loss_append hs X, mul_add, show totalLoss X {(z,v)} = sampleLoss X z v
        by simp [totalLoss]]
      linarith only [hpiece,hb]
    refine ⟨_, Patch.singleton huv hau hav, ?_⟩
    rw [show totalLoss X {(u,v)} = sampleLoss X u v by simp [totalLoss]]
    exact ((hcost u hu v hv huv).2 ⟨h₁,h₂,by linarith⟩).trans
      (le_add_of_nonneg_right (mul_nonneg hR (by linarith)))

end OracleCount
