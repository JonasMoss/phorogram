module

public import TameBins.ArmPlainCell
import Mathlib.Tactic

/-!
# The cells of a part of an arm

A compact part `[α,β]` of an arm is divided by the dyadic sizes of the distance `t`, of `f`, and of
`|f'|` (in units of the slope whose unit is the length of the shell). All three are monotone, so the
cells are intervals, and there are finitely many of them (`exists_cells`). A cell with an interior
is a cell in the sense of `IsCell` (`isCell`).
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Zone.Cell

variable {f t : ℝ → ℝ} {n : ℕ} {α β a b a' b' : ℝ} {γ : Type*}

/-! ## Monotone functions with discrete values -/

/-- Monotone in one of the two directions. -/
def Mon [Preorder γ] (v : ℝ → γ) (A : Set ℝ) : Prop := MonotoneOn v A ∨ AntitoneOn v A

theorem Mon.same [PartialOrder γ] {v : ℝ → γ} {A : Set ℝ} (h : Mon v A) {x y z : ℝ} (hx : x ∈ A)
    (hy : y ∈ A) (hz : z ∈ A) (h1 : x ≤ z) (h2 : z ≤ y) {c : γ} (e1 : v x = c) (e2 : v y = c) :
    v z = c := by
  rcases h with h | h
  · exact le_antisymm (e2 ▸ h hz hy h2) (e1 ▸ h hx hz h1)
  · exact le_antisymm (e1 ▸ h hx hz h1) (e2 ▸ h hz hy h2)

theorem Mon.finite [Lattice γ] [LocallyFiniteOrder γ] {v : ℝ → γ} (h : Mon v (Icc α β)) :
    (v '' Icc α β).Finite := by
  rcases le_or_gt α β with hab | hab
  · refine (Set.finite_Icc (v α ⊓ v β) (v α ⊔ v β)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := left_mem_Icc.2 hab
    have h2 := right_mem_Icc.2 hab
    rcases h with h | h
    · exact ⟨inf_le_left.trans (h h1 hx hx.1), (h hx h2 hx.2).trans le_sup_right⟩
    · exact ⟨inf_le_right.trans (h hx h2 hx.2), (h h1 hx hx.1).trans le_sup_left⟩
  · simp [Icc_eq_empty hab.not_ge]

theorem Mon.comp {γ' : Type*} [Preorder γ] [Preorder γ'] {v : ℝ → γ} {A : Set ℝ} (h : Mon v A)
    {g : γ → γ'} {s : Set γ} (hg : MonotoneOn g s) (hs : ∀ x ∈ A, v x ∈ s) :
    Mon (fun x => g (v x)) A :=
  h.imp (fun h x hx y hy hxy => hg (hs x hx) (hs y hy) (h hx hy hxy))
    fun h x hx y hy hxy => hg (hs y hy) (hs x hx) (h hx hy hxy)

/-- **The cells.** -/
theorem exists_cells {v₁ v₂ : ℝ → ℤ} {v₃ : ℤ → ℤ → ℝ → ℕ} (h₁ : Mon v₁ (Icc α β))
    (h₂ : Mon v₂ (Icc α β)) (h₃ : ∀ j i, Mon (v₃ j i) (Icc α β)) :
    ∃ (S : Finset (ℤ × ℤ × ℕ)) (a b : ℤ × ℤ × ℕ → ℝ),
      (∀ c ∈ S, Icc (a c) (b c) ⊆ Icc α β ∧
        ∀ x ∈ Ioo (a c) (b c), (v₁ x, v₂ x, v₃ (v₁ x) (v₂ x) x) = c) ∧
      ∀ x ∈ Icc α β, (v₁ x, v₂ x, v₃ (v₁ x) (v₂ x) x) ∈ S ∧
        x ∈ Icc (a (v₁ x, v₂ x, v₃ (v₁ x) (v₂ x) x)) (b (v₁ x, v₂ x, v₃ (v₁ x) (v₂ x) x)) := by
  set idx : ℝ → ℤ × ℤ × ℕ := fun x => (v₁ x, v₂ x, v₃ (v₁ x) (v₂ x) x)
  have hfin : (idx '' Icc α β).Finite := by
    refine ((h₁.finite.prod h₂.finite).biUnion (t := fun p : ℤ × ℤ =>
      (fun k : ℕ => (p.1, p.2, k)) '' (v₃ p.1 p.2 '' Icc α β)) fun p _ =>
        ((h₃ p.1 p.2).finite.image _)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_biUnion (x := (v₁ x, v₂ x)) ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
      ⟨_, mem_image_of_mem _ hx, rfl⟩
  let I (c : ℤ × ℤ × ℕ) : Set ℝ := {x ∈ Icc α β | idx x = c}
  have hlo (c) : BddBelow (I c) := ⟨α, fun x hx => hx.1.1⟩
  have hhi (c) : BddAbove (I c) := ⟨β, fun x hx => hx.1.2⟩
  refine ⟨hfin.toFinset, fun c => sInf (I c), fun c => sSup (I c), fun c hc => ⟨?_, ?_⟩,
    fun x hx => ⟨hfin.mem_toFinset.2 (mem_image_of_mem _ hx),
      csInf_le (hlo _) ⟨hx, rfl⟩, le_csSup (hhi _) ⟨hx, rfl⟩⟩⟩
  · obtain ⟨x, hx, hxc⟩ := hfin.mem_toFinset.1 hc
    have hne : (I c).Nonempty := ⟨x, hx, hxc⟩
    exact Icc_subset_Icc (le_csInf hne fun y hy => hy.1.1) (csSup_le hne fun y hy => hy.1.2)
  · intro z hz
    obtain ⟨x, hx, hxc⟩ := hfin.mem_toFinset.1 hc
    have hne : (I c).Nonempty := ⟨x, hx, hxc⟩
    obtain ⟨x, ⟨hx, ex⟩, h1⟩ := exists_lt_of_csInf_lt hne hz.1
    obtain ⟨y, ⟨hy, ey⟩, h2⟩ := exists_lt_of_lt_csSup hne hz.2
    have hz' : z ∈ Icc α β := ⟨hx.1.trans h1.le, h2.le.trans hy.2⟩
    obtain ⟨j, i, k⟩ := c
    simp only [idx, Prod.mk.injEq] at ex ey ⊢
    have e1 := h₁.same hx hy hz' h1.le h2.le ex.1 ey.1
    have e2 := h₂.same hx hy hz' h1.le h2.le ex.2.1 ey.2.1
    rw [ex.1, ex.2.1] at ex
    rw [ey.1, ey.2.1] at ey
    rw [e1, e2]
    exact ⟨rfl, rfl, (h₃ j i).same hx hy hz' h1.le h2.le ex.2.2 ey.2.2⟩

/-! ## Dyadic sizes -/

/-- The dyadic size of a number. -/
def dya (x : ℝ) : ℤ := Int.log 2 x

theorem dya_spec {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ dya x ≤ x ∧ x < 2 ^ (dya x + 1) := by
  have h1 := Int.zpow_log_le_self (b := 2) one_lt_two hx
  have h2 := Int.lt_zpow_succ_log_self (b := 2) one_lt_two x
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem dya_mono : MonotoneOn dya (Ioi 0) := fun _ hx _ _ hxy => Int.log_mono_right hx hxy

/-- The class of the slope: 0 for small slopes, and `κ + 1` for slopes of the size `2^κ`. -/
def cls (n : ℕ) (f : ℝ → ℝ) (j i : ℤ) (x : ℝ) : ℕ :=
  (dya (|deriv f x| / slo n (2 ^ (i + 1)) (2 ^ j) 0) + 1).toNat

theorem slo_two (n : ℕ) (φ T : ℝ) (κ : ℕ) : slo n φ T κ = 2 ^ κ * slo n φ T 0 := by simp [slo]

theorem cls_zero (hn : 0 < n) {j i : ℤ} {x : ℝ} (h : cls n f j i x = 0) (hx : deriv f x ≠ 0) :
    |deriv f x| ≤ slo n (2 ^ (i + 1)) (2 ^ j) 0 := by
  have h0 := slo_pos (φ := 2 ^ (i + 1)) (T := 2 ^ j) hn (by positivity) (by positivity) 0
  have h1 := (dya_spec (div_pos (abs_pos.2 hx) h0)).2
  have h2 : dya (|deriv f x| / slo n (2 ^ (i + 1)) (2 ^ j) 0) + 1 ≤ 0 := Int.toNat_eq_zero.1 h
  have h3 := h1.le.trans (zpow_le_zpow_right₀ one_le_two h2)
  rwa [zpow_zero, div_le_one h0] at h3

theorem cls_succ (hn : 0 < n) {j i : ℤ} {κ : ℕ} {x : ℝ} (h : cls n f j i x = κ + 1)
    (hx : deriv f x ≠ 0) : slo n (2 ^ (i + 1)) (2 ^ j) κ ≤ |deriv f x| ∧
      |deriv f x| ≤ 2 * slo n (2 ^ (i + 1)) (2 ^ j) κ := by
  have h0 := slo_pos (φ := 2 ^ (i + 1)) (T := 2 ^ j) hn (by positivity) (by positivity) 0
  obtain ⟨h1, h2⟩ := dya_spec (div_pos (abs_pos.2 hx) h0)
  have h3 : dya (|deriv f x| / slo n (2 ^ (i + 1)) (2 ^ j) 0) = κ := by unfold cls at h; omega
  rw [h3, zpow_natCast, le_div_iff₀ h0] at h1
  rw [h3, div_lt_iff₀ h0, zpow_add_one₀ (two_ne_zero' ℝ), zpow_natCast] at h2
  rw [slo_two]
  exact ⟨h1, by linarith⟩

/-! ## A cell -/

/-- The mean value theorem, for upper and lower bounds. -/
theorem slope_bounds (hc : Curved f a' b') (hs : Icc a b ⊆ Ioo a' b') {l u : ℝ}
    (h : ∀ x ∈ Ioo a b, l ≤ deriv f x ∧ deriv f x ≤ u) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      l * (y - x) ≤ f y - f x ∧ f y - f x ≤ u * (y - x) := by
  have h1 : ContinuousOn f (Icc a b) := hc.smooth.continuousOn.mono hs
  have h2 : DifferentiableOn ℝ f (interior (Icc a b)) :=
    (hc.smooth.differentiableOn two_ne_zero).mono (interior_subset.trans hs)
  exact fun x hx y hy hxy =>
    ⟨(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv h1 h2
      (fun z hz => (h z (by rwa [interior_Icc] at hz)).1) x hx y hy hxy,
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le h1 h2
      (fun z hz => (h z (by rwa [interior_Icc] at hz)).2) x hx y hy hxy⟩

/-- **A cell with an interior.** `t` is the distance. -/
theorem isCell (hn : 0 < n) (hc : Curved f a' b') (hs : Icc a b ⊆ Ioo a' b') (hab : a < b)
    (ht : ∀ x ∈ Icc a b, 0 < t x) (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |t x - t y| = |x - y|)
    {j i : ℤ} {k : ℕ} (h : ∀ x ∈ Ioo a b, dya (t x) = j ∧ dya (f x) = i ∧ cls n f j i x = k)
    (hq : (2 : ℝ) ^ (i + 1) * 2 ^ j ≤ 2) : IsCell f n (2 ^ (i + 1)) (2 ^ j) (k - 1) a b := by
  have sub := Ioo_subset_Icc_self (a := a) (b := b)
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have e : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [zpow_add_one₀ two_ne_zero]; ring
  have hf : ∀ x ∈ Icc a b, f x ∈ Icc ((2 : ℝ) ^ i) (2 ^ (i + 1)) := by
    have h1 : MapsTo f (Ioo a b) (Icc ((2 : ℝ) ^ i) (2 ^ (i + 1))) := fun x hx => by
      obtain ⟨k1, k2⟩ := dya_spec (hc.pos x (hs (sub hx)))
      rw [(h x hx).2.1] at k1 k2
      exact ⟨k1, k2.le⟩
    have h2 := h1.closure_of_continuousOn (by
      rw [hcl]; exact hc.smooth.continuousOn.mono hs)
    rw [hcl, isClosed_Icc.closure_eq] at h2
    exact h2
  have hne (x) (hx : x ∈ Ioo a b) : deriv f x ≠ 0 := hc.slope x (hs (sub hx))
  refine ⟨hab, ?_, by positivity, by positivity, hq, fun x hx => ?_, fun x hx => (hf x hx).2, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min (ε / 2) ((b - a) / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ (b - a) / 4 := min_le_right _ _
    have hx : a + δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hy : b - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have h1 := hd _ (sub hy) _ (sub hx)
    obtain ⟨k1, k2⟩ := dya_spec (ht _ (sub hx))
    obtain ⟨k3, k4⟩ := dya_spec (ht _ (sub hy))
    rw [(h _ hx).1] at k1 k2
    rw [(h _ hy).1] at k3 k4
    rw [zpow_add_one₀ two_ne_zero] at k2 k4
    have h2 := (le_abs_self _).trans (h1.symm.le.trans (abs_le.2
      ⟨by linarith, by linarith⟩ : _ ≤ (2 : ℝ) ^ j))
    linarith
  · have := (hf x hx).1; rw [e]; linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine .inl ⟨rfl, ?_⟩
      have h1 := slope_bounds hc hs (l := -slo n (2 ^ (i + 1)) (2 ^ j) 0)
        (u := slo n (2 ^ (i + 1)) (2 ^ j) 0) fun x hx =>
          abs_le.1 (cls_zero hn (h x hx).2.2 (hne x hx))
      intro x hx y hy
      rcases le_total x y with hxy | hxy
      · obtain ⟨k1, k2⟩ := h1 x hx y hy hxy
        rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
        constructor <;> linarith
      · obtain ⟨k1, k2⟩ := h1 y hy x hx hxy
        rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
        constructor <;> linarith
    · refine .inr ?_
      obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have h1 (x) (hx : x ∈ Ioo a b) := cls_succ hn (h x hx).2.2 (hne x hx)
      rcases (Gap.curved_deriv hc).2.2.2.1 with hp | hp
      · refine .inl (slope_bounds hc hs fun x hx => ?_)
        have := h1 x hx
        rwa [abs_of_pos (hp x (hs (sub hx)))] at this
      · refine .inr fun x hx y hy hxy => ?_
        obtain ⟨k1, k2⟩ := slope_bounds hc hs (l := -(2 * slo n (2 ^ (i + 1)) (2 ^ j) κ))
          (u := -slo n (2 ^ (i + 1)) (2 ^ j) κ) (fun x hx => by
            have := h1 x hx
            rw [abs_of_neg (hp x (hs (sub hx)))] at this
            constructor <;> linarith) x hx y hy hxy
        constructor <;> linarith

/-- The absolute slope is monotone on a curved piece. -/
theorem mon_slope (hc : Curved f a' b') (hs : Icc α β ⊆ Ioo a' b') :
    Mon (fun x => |deriv f x|) (Icc α β) := by
  obtain ⟨d1, -, -, hp, -⟩ := Gap.curved_deriv hc
  have h1 : MonotoneOn (deriv f) (Icc α β) ∨ AntitoneOn (deriv f) (Icc α β) :=
    hc.convex.imp (fun h => (h.monotoneOn_deriv fun x hx => (d1 x hx).differentiableAt).mono hs)
      fun h => (h.antitoneOn_deriv fun x hx => (d1 x hx).differentiableAt).mono hs
  rcases hp with hp | hp
  · refine h1.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_ <;>
    · simp only [abs_of_pos (hp x (hs hx)), abs_of_pos (hp y (hs hy))]
      exact h hx hy hxy
  · refine h1.symm.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_ <;>
    · simp only [abs_of_neg (hp x (hs hx)), abs_of_neg (hp y (hs hy))]
      exact neg_le_neg (h hx hy hxy)

/-- The division of `[α,β]`. -/
theorem exists_division (hn : 0 < n) (hc : Curved f a' b') (hs : Icc α β ⊆ Ioo a' b')
    (ht : ∀ x ∈ Icc α β, 0 < t x) (hm : Mon t (Icc α β)) :
    ∃ (S : Finset (ℤ × ℤ × ℕ)) (a b : ℤ × ℤ × ℕ → ℝ),
      (∀ c ∈ S, Icc (a c) (b c) ⊆ Icc α β ∧ ∀ x ∈ Ioo (a c) (b c),
        dya (t x) = c.1 ∧ dya (f x) = c.2.1 ∧ cls n f c.1 c.2.1 x = c.2.2) ∧
      ∀ x ∈ Icc α β, ∃ c ∈ S, x ∈ Icc (a c) (b c) := by
  have hne (x) (hx : x ∈ Icc α β) := abs_pos.2 (hc.slope x (hs hx))
  have h₂ : Mon f (Icc α β) :=
    (Gap.curved_mono hc).imp (·.monotoneOn.mono hs) (·.antitoneOn.mono hs)
  have h₃ (j i : ℤ) : Mon (cls n f j i) (Icc α β) := by
    have h0 := slo_pos (φ := 2 ^ (i + 1)) (T := 2 ^ j) hn (by positivity) (by positivity) 0
    refine (mon_slope hc hs).comp (s := Ioi 0)
      (g := fun x => (dya (x / slo n (2 ^ (i + 1)) (2 ^ j) 0) + 1).toNat) ?_ hne
    intro x hx y hy hxy
    refine Int.toNat_le_toNat (add_le_add_left (dya_mono (div_pos hx h0) (div_pos hy h0) ?_) 1)
    gcongr
  obtain ⟨S, a, b, h1, h2⟩ := exists_cells (hm.comp dya_mono ht)
    (h₂.comp dya_mono fun x hx => hc.pos x (hs hx)) h₃
  refine ⟨S, a, b, fun c hc => ⟨(h1 c hc).1, fun x hx => ?_⟩, fun x hx => ⟨_, h2 x hx⟩⟩
  obtain rfl := (h1 c hc).2 x hx
  exact ⟨rfl, rfl, rfl⟩

end TameBins.Zone.Cell
