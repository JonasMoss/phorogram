module

public import PhiFinite.ClusterSign
public import PhiFinite.ClusterGap

/-! # Few heights have a cluster

Stage 4 of `oracle/notes/phi-law-finite.md`, (7.4), for one path outside the bad event.

* `GoodPath`: the path is not in the bad event of J = [X, X+3n]. This does not depend on the height.
* `Gam`: the heights θ in [-1, 1] with a cluster and negative signs on both sides.
* `good_gap`: next to each point of `Gam` there is a gap, at each of the scales. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y τ d σ κ R Λ μ θ h : ℝ} {X w n m J N M i p q j : ℕ} {b g : ℕ → ℝ}

/-! ### The path on J under a change of the height -/

theorem lift_diff (hw : 0 < w) (hX : w ≤ X) {x y : ℕ} (h1 : X ≤ x) (h2 : x ≤ X + 3*n) (h3 : X ≤ y)
    (h4 : y ≤ X + 3*n) (θ : ℝ) (g : ℕ → ℝ) :
    psum (lift δ (X-w) w (X+3*n) θ g) x - psum (lift δ (X-w) w (X+3*n) θ g) y =
      psum g x - psum g y := by
  rw [psum_lift, psum_lift, hat_mid hw (by omega) h2, hat_mid hw (by omega) h4]; ring

theorem lift_osc (hw : 0 < w) (hX : w ≤ X) {u : ℕ} (h1 : X ≤ u) (h2 : u + 4*m ≤ X + 3*n) (θ : ℝ)
    (g : ℕ → ℝ) : cellOsc m u (lift δ (X-w) w (X+3*n) θ g) = cellOsc m u g := by
  unfold cellOsc
  congr 2
  refine Finset.sup'_congr _ rfl fun l hl => ?_
  rw [Finset.mem_Icc] at hl
  rw [lift_diff hw hX (by omega) (by omega) h1 (by omega)]

theorem lift_leftW (hw : 0 < w) (hX : w ≤ X) {u l : ℕ} (h1 : X + m*l ≤ u) (h2 : u ≤ X + 3*n)
    (θ : ℝ) (g : ℕ → ℝ) : leftW m u (lift δ (X-w) w (X+3*n) θ g) l = leftW m u g l := by
  unfold leftW
  rw [lift_diff hw hX (by omega) (by omega) (by omega) h2]

theorem lift_rightW (hw : 0 < w) (hX : w ≤ X) {u l : ℕ} (h1 : X ≤ u)
    (h2 : u + 4*m + m*l ≤ X + 3*n) (θ : ℝ) (g : ℕ → ℝ) :
    rightW m u (lift δ (X-w) w (X+3*n) θ g) l = rightW m u g l := by
  unfold rightW
  rw [lift_diff hw hX (by omega) h2 (by omega) (by omega)]

theorem lift_cell_iff (F : Frame δ e ρ Y τ d X w n m J) {k : ℕ} (hk : X + n ≤ m*k + 2*m)
    (hk' : m*k + m ≤ X + 2*n) (s t : ℝ) (θ : ℝ) (g : ℕ → ℝ) :
    lift δ (X-w) w (X+3*n) θ g ∈ Cell m (m*k) J μ s t ↔ g ∈ Cell m (m*k) J μ s t := by
  have h1 := room_left F hk le_rfl
  have h2 := room_right F hk' le_rfl
  unfold Cell
  simp only [mem_ofPred_eq]
  refine forall₂_congr fun l hl => ?_
  rw [Finset.mem_Icc] at hl
  have h3 := room_left F hk hl.2
  have h4 := room_right F hk' hl.2
  rw [lift_osc F.hw F.hX (by omega) (by omega), lift_leftW F.hw F.hX h3 (by omega),
    lift_rightW F.hw F.hX (by omega) h4]

theorem lift_irr_iff (F : Frame δ e ρ Y τ d X w n m J) {k J₁ J₂ : ℕ} (hk : X + n ≤ m*k + 2*m)
    (hk' : m*k + m ≤ X + 2*n) (hJ1 : J₁ ≤ J) (hJ2 : J₂ ≤ J) (H : ℝ) (θ : ℝ) (g : ℕ → ℝ) :
    lift δ (X-w) w (X+3*n) θ g ∈ Irr m (m*k) J J₁ J₂ μ H ↔ g ∈ Irr m (m*k) J J₁ J₂ μ H := by
  have h1 := room_left F hk le_rfl
  have h2 := room_right F hk' le_rfl
  have o := lift_osc (δ := δ) (m := m) (n := n) F.hw F.hX (u := m*k) (by omega) (by omega) θ g
  have l1 := lift_leftW (δ := δ) F.hw F.hX (room_left F hk hJ1) (n := n) (by omega) θ g
  have l2 := lift_leftW (δ := δ) F.hw F.hX (room_left F hk hJ2) (n := n) (by omega) θ g
  have r1 := lift_rightW (δ := δ) F.hw F.hX (by omega) (room_right F hk' hJ1) θ g
  have r2 := lift_rightW (δ := δ) F.hw F.hX (by omega) (room_right F hk' hJ2) θ g
  have c := lift_cell_iff (μ := μ) F hk hk' (-1) (-1) θ g
  unfold Irr
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, c, o, l1, l2, r1, r2]

/-! ### Good paths -/

/-- One scale h, with the times J₁ and J₂, and what is small against it. -/
structure Scale (δ ρ Y τ d σ κ R Λ : ℝ) (m J N J₁ J₂ : ℕ) (h : ℝ) : Prop where
  h0 : 0 < h
  h3 : h ≤ 1/3
  hH : √(δ*m) ≤ h
  hJ1 : J₁ ≤ J₂
  hJ2 : J₂ ≤ J
  hμ : Y*√(δ*m)*J₂ ≤ h/√(δ*m)
  hβJ : κ*h^2 ≤ δ*(m*(J₁+1))
  hdβ : d ≤ κ*h^2
  hN : δ*(m*(2*J₂+4)) ≤ ρ/4
  err : √δ*(4+4*Λ) + ((4*Y*(2*τ + 2*(Y*δ)) + 2*(2*τ + 2*(Y*δ))*(Y+R)/(κ*h^2) +
    4*(2*τ + 2*(Y*δ))^2/(κ*h^2)) + (3*δ/(κ*h^2) + 2*√δ*(2*Λ+1))) ≤ ρ^2*κ/16*h^2
  kink : 2*σ ≤ ρ^2*κ/16*h/8
  gap : √δ*(4+4*Λ) < ρ^2*κ/16*h*(min (1/(N:ℝ)) (ρ*(ρ^2*κ/16)/16)*h)/4

/-- The path outside the bad event. -/
structure GoodPath (δ Y τ R Λ : ℝ) (X w n m J M : ℕ) (S : Finset ℝ) (J₁ J₂ : ℝ → ℕ) (g : ℕ → ℝ) :
    Prop where
  smooth : Smooth δ τ X n g
  osc : ∀ l, X ≤ l → l ≤ X + 3*n → √δ*|psum g l - psum g X| ≤ R/2
  opp : ∀ k, X + n ≤ m*k + 2*m → m*k + m ≤ X + 2*n →
    g ∉ Cell m (m*k) J (Y*√(δ*m)) (-1) 1 ∧ g ∉ Cell m (m*k) J (Y*√(δ*m)) 1 (-1)
  reg : ∀ k, X + n ≤ m*k + 2*m → m*k + m ≤ X + 2*n → ∀ h ∈ S,
    g ∉ Irr m (m*k) J (J₁ h) (J₂ h) (Y*√(δ*m)) (h/√(δ*m))
  long : ∀ f : ℕ → ℝ, (∀ k ≤ M, |f k - √δ*psum g k| ≤ 2) → ∀ i j, i < j → j ≤ M →
    i ≤ X + 3*n + w + 2 → X - w ≤ j → Λ ≤ δ*((j:ℝ)-i) →
      ∃ q, Even q ∧ i < q ∧ q < j ∧ 1 + δ*((j:ℝ)-i) < saving δ f i q j

/-- Heights in [-1, 1] with a cluster in the middle part and negative signs on both sides. -/
def Gam (δ e ρ d σ Y : ℝ) (b : ℕ → ℝ) (X w n m M : ℕ) (g : ℕ → ℝ) : Set ℝ :=
  {θ | θ ∈ Icc (-1:ℝ) 1 ∧ ∃ i p q j, Clu δ e ρ d σ Y b X n M (lift δ (X-w) w (X+3*n) θ g) i p q j ∧
    (∀ y, Even y → X ≤ y → y + m ≤ p → dL δ (lift δ (X-w) w (X+3*n) θ g) i p y < 0) ∧
    (∀ z, Even z → q + m ≤ z → z ≤ X + 3*n → dR δ (lift δ (X-w) w (X+3*n) θ g) q j z < 0)}

theorem lift_near (hδ : 0 < δ) (hX : w ≤ X) (hθ : |θ| ≤ 2) (g : ℕ → ℝ) (k : ℕ) :
    |√δ*psum (lift δ (X-w) w (X+3*n) θ g) k - √δ*psum g k| ≤ 2 := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have h1 := hat_nonneg (δ := δ) (A := X-w) (w := w) (B := X+3*n) (k := k) (by omega)
  have h2 := hat_le δ (X-w) w (X+3*n) k
  rw [psum_lift, show √δ*(psum g k + θ*hat δ (X-w) w (X+3*n) k) - √δ*psum g k =
    θ*(√δ*hat δ (X-w) w (X+3*n) k) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg hs.le h1)]
  have h3 : √δ*hat δ (X-w) w (X+3*n) k ≤ 1 := by
    calc _ ≤ √δ*(1/√δ) := by gcongr
      _ = 1 := by field_simp
  calc |θ| * (√δ*hat δ (X-w) w (X+3*n) k) ≤ 2*1 := by gcongr
    _ = 2 := by norm_num

/-- The bins of an optimal chain near J are short, with any flags. -/
theorem GoodPath.len {S : Finset ℝ} {J₁ J₂ : ℝ → ℕ} (G : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (hX : w ≤ X)
    (hΛ : 2 ≤ Λ) (hθ : |θ| ≤ 2) {φ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ φ k) (h1 : ∀ k, φ k ≤ 1) (hj : 0 < j)
    (hjM : j ≤ M) (hi : i = prev (genCost δ e b φ (lift δ (X-w) w (X+3*n) θ g)) j)
    (h2 : i ≤ X + 3*n + w + 2) (h3 : X - w ≤ j) : δ*((j:ℝ)-i) < Λ :=
  gen_len hδ hδ1 he he1 hb h0 h1 hΛ hj hi fun hL =>
    G.long _ (fun k _ => lift_near hδ hX hθ g k) i j (by rw [hi]; exact prev_lt _ hj) hjM h2 h3 hL

/-- (7.1): both sides. -/
theorem good_cut {S : Finset ℝ} {J₁ J₂ : ℝ → ℕ} (F : Frame δ e ρ Y τ d X w n m J)
    (G : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g) (hδ1 : δ ≤ 1/16) (hb : Site b) (hΛ : 2 ≤ Λ)
    (hθ : |θ| ≤ 2) :
    opt (finCost δ e b (lift δ (X-w) w (X+3*n) θ g)) M ≤
      opt (genCost δ e b (cutFlag (X-w) (X+3*n+w+1) (lift δ (X-w) w (X+3*n) θ g))
        (lift δ (X-w) w (X+3*n) θ g)) M + √δ*(4+4*Λ) := by
  have hδ := F.hδ
  have hX := F.hX
  refine (fin_le_cut (A := X-w) (C := X+3*n+w+1) (R := Λ/δ) hδ F.he1 (by positivity) (by omega)
    fun j h1 h2 i hi h3 => ?_).trans ?_
  · have hij := prev_lt (genCost δ e b (cutFlag (X-w) (X+3*n+w+1) (lift δ (X-w) w (X+3*n) θ g))
      (lift δ (X-w) w (X+3*n) θ g)) h1
    rw [← hi] at hij
    have := G.len hδ hδ1 F.he F.he1 hb hX hΛ hθ (cutFlag_nonneg _ _ _)
      (fun k => (cutFlag_le _ _ _ k).trans (flagF_le_one _ _)) h1 h2 hi (by omega) (by omega)
    rw [le_div_iff₀ hδ]; linarith
  · have h1 : ((X+3*n+w+1 : ℕ):ℝ) - ((X-w : ℕ):ℝ) ≤ 2*(2*n+w+2) := by
      have : ((X+3*n+w+1 : ℕ):ℝ) ≤ ((X-w+2*(2*n+w+2) : ℕ):ℝ) := Nat.cast_le.2 (by omega)
      rw [Nat.cast_add (X-w)] at this
      push_cast at this ⊢; linarith
    have h2 : δ*(((X+3*n+w+1 : ℕ):ℝ) - ((X-w : ℕ):ℝ)) ≤ 2 := by
      calc _ ≤ δ*(2*(2*n+w+2)) := by gcongr
        _ = 2*(δ*(2*n+w+2)) := by ring
        _ ≤ 2 := by linarith [F.room, F.hρ1]
    have h3 : 2*(δ*√δ)*((((X+3*n+w+1 : ℕ):ℝ) - ((X-w : ℕ):ℝ)) + 2*(Λ/δ)) =
        √δ*(2*(δ*(((X+3*n+w+1 : ℕ):ℝ) - ((X-w : ℕ):ℝ))) + 4*Λ) := by field_simp; ring
    rw [h3]
    gcongr; linarith

/-- **(7.4)** at each scale. -/
theorem good_gap {S : Finset ℝ} {J₁ J₂ : ℝ → ℕ} (F : Frame δ e ρ Y τ d X w n m J)
    (G : GoodPath δ Y τ R Λ X w n m J M S J₁ J₂ g) (hδ1 : δ ≤ 1/16) (hb : Site b) (hΛ : 2 ≤ Λ)
    (hR : 0 ≤ R) (hκ : 0 < κ) (hN : 0 < N) (hNc : 12*(2/(δ*w)) ≤ ρ^2*κ/16*N)
    (hS : ∀ h ∈ S, Scale δ ρ Y τ d σ κ R Λ m J N (J₁ h) (J₂ h) h) :
    ∀ h ∈ S, Gap (Gam δ e ρ d σ Y b X w n m M g) (1/(N:ℝ)) h := by
  intro h hh θ hθ
  have Q := hS h hh
  have hδ := F.hδ
  have hρ := F.hρ
  have hw := F.hw
  have hX := F.hX
  have hh0 := Q.h0
  have hh3 := Q.h3
  have hw0 : (0:ℝ) < w := Nat.cast_pos.2 hw
  have hN0 : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hs := scale_pos F
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hXw : X - w + w = X := Nat.sub_add_cancel hX
  set c := ρ^2*κ/16 with hc
  have hc0 : 0 < c := by positivity
  set ζ := √δ*(4+4*Λ) with hζ
  let v (t : ℝ) : ℝ := opt (finCost δ e b (lift δ (X-w) w (X+3*n) t g)) M
  let f (t : ℝ) : ℝ := opt (genCost δ e b (cutFlag (X-w) (X+3*n+w+1)
    (lift δ (X-w) w (X+3*n) t g)) (lift δ (X-w) w (X+3*n) t g)) M
  have hf : ConcaveOn ℝ univ fun t => f t - 2/(δ*w)*t^2 :=
    cut_concave hδ hw (by omega) (by omega) e b g M
  have hfv (t : ℝ) : f t ≤ v t := cut_le_fin hδ _ _ _ _ _
  have hvf (t : ℝ) (ht : |t| ≤ 2) : v t ≤ f t + ζ := good_cut F G hδ1 hb hΛ ht
  -- the drop
  have hθ2 : |θ| ≤ 2 := abs_le.2 ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
  have hdrop : v (θ+h) ≤ v θ - 2*c*h^2 + (c*h^2 - ζ) := by
    obtain ⟨-, i, p, q, j, C, sL, sR⟩ := hθ
    set g' := lift δ (X-w) w (X+3*n) θ g with hg'
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := cell_index F C
    have hi := C.left F
    have hj := C.right F
    have hpq := C.hpq
    have hp := C.hp
    have hq := C.hq
    have hij := C.hip.2.2.1
    have hqj := C.hqj.2.2.1
    have hjM := pts_le C.hqj.2.1
    have hsm : Smooth δ τ X n g' := fun l h1 h2 => by
      rw [hg', lift_off (by rw [Finset.mem_Ico]; omega) (by rw [Finset.mem_Ico]; omega)]
      exact G.smooth l h1 h2
    have hosc (l : ℕ) (h1 : X ≤ l) (h2 : l ≤ X + 3*n) : √δ*|psum g' l - psum g' X| ≤ R/2 := by
      rw [hg', lift_diff hw hX h1 h2 le_rfl (by omega)]; exact G.osc l h1 h2
    have hirr : g' ∉ Irr m (m*k) J (J₁ h) (J₂ h) (Y*√(δ*m)) (h/√(δ*m)) := by
      rw [hg', lift_irr_iff F k1 k2 (Q.hJ1.trans Q.hJ2) Q.hJ2]; exact G.reg k k1 k2 h hh
    have hRg : √δ*|psum g' q - psum g' p| ≤ R := by
      have a1 := hosc q (by omega) (by omega)
      have a2 := hosc p (by omega) (by omega)
      have a3 : |psum g' q - psum g' p| ≤ |psum g' q - psum g' X| + |psum g' p - psum g' X| := by
        rw [show psum g' q - psum g' p = (psum g' q - psum g' X) - (psum g' p - psum g' X) by ring]
        exact abs_sub _ _
      calc _ ≤ √δ*(|psum g' q - psum g' X| + |psum g' p - psum g' X|) := by gcongr
        _ ≤ R := by rw [mul_add]; linarith
    have l1 := G.len hδ hδ1 F.he F.he1 hb hX hΛ hθ2 (flagF_nonneg g') (flagF_le_one g')
      (by omega : 0 < p) (by omega) (next_prev C.hip) (by omega) (by omega)
    have l2 := G.len hδ hδ1 F.he F.he1 hb hX hΛ hθ2 (flagF_nonneg g') (flagF_le_one g')
      (by omega : 0 < j) hjM (next_prev C.hqj) (by omega) (by omega)
    have hdβ := Q.hdβ
    have l3 : δ*((j:ℝ)-i) ≤ 2*Λ+1 := by
      have a1 := C.len
      have a2 : d ≤ 1 := by
        have a3 : δ*m ≤ δ*(2*n+w+2) := by
          have : (m:ℝ) ≤ n := Nat.cast_le.2 (by have := F.three; omega)
          have : (0:ℝ) ≤ n := Nat.cast_nonneg _
          gcongr; linarith
        linarith [F.hd, F.room, F.hρ1]
      have a4 : δ*((j:ℝ)-i) = δ*((p:ℝ)-i) + δ*((q:ℝ)-p) + δ*((j:ℝ)-q) := by ring
      linarith
    have key := clu_drop F C hb hsm k1 k2 k3 k4 k5 sL sR hirr ((one_le_div hs).2 Q.hH)
      (h := h) (by field_simp) Q.hJ1 Q.hJ2 Q.hμ (by positivity) Q.hβJ hdβ Q.hN hR hRg l3
    rw [hg', lift_add] at key
    have e1 : ρ^2*(κ*h^2)/8 = 2*c*h^2 := by rw [hc]; ring
    rw [e1] at key
    have := Q.err
    change v (θ+h) ≤ v θ - 2*c*h^2 + _ + _ at key
    linarith
  have hfd : f (θ+h) ≤ f θ - c*h^2 := by
    have := hfv (θ+h)
    have := hvf θ hθ2
    linarith
  obtain ⟨t, t1, t2, t3⟩ := gap_of_drop hf (by positivity) hh0 hfd hN hNc
  have eN : 1/(N:ℝ)*h = h/N := by ring
  rw [eN]
  refine ⟨t, t1, t2, fun x hx hxG => ?_⟩
  -- a point of the set in the gap
  set r := min (1/(N:ℝ)) (ρ*c/16) with hr
  have hr0 : 0 < r := by positivity
  have hy0 : 0 < r*h := by positivity
  have hy1 : r*h ≤ h/N := by rw [← eN]; gcongr; exact min_le_left _ _
  have hy2 := t3 x hx (r*h) hy0 hy1
  have hxl := hxG.1.1
  have hxr := hxG.1.2
  have hθ1 := hθ.1.1
  have hyx : |x - r*h| ≤ 2 := by
    have : r*h ≤ 1 := by
      have a1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have a2 : h/N ≤ h := div_le_self hh0.le a1
      linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsame : v (x - r*h) ≤ v x + 2*σ*(r*h) + 2*(r*h)^2/ρ := by
    obtain ⟨-, i, p, q, j, C, -, -⟩ := hxG
    have hi := C.left F
    have hj := C.right F
    have hp := C.hp
    have hq := C.hq
    have h3m := F.three
    have hm0 := F.hm
    have key := move_same hδ hw (by omega : X-w+w ≤ X+3*n) C.hip C.hqj C.hpq (by omega) (by omega)
      (by omega) hj hρ C.h1 C.h2 C.kink (-(r*h))
    rw [lift_add, abs_neg, abs_of_pos hy0, neg_sq] at key
    exact key
  have hx2 : |x| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have b1 := hvf x hx2
  have b2 := hfv (x - r*h)
  have b3 : 2*σ*(r*h) ≤ c*h/8*(r*h) := by gcongr; exact Q.kink
  have b4 : 2*(r*h)^2/ρ ≤ c*h/8*(r*h) := by
    have : r ≤ ρ*c/16 := min_le_right _ _
    calc 2*(r*h)^2/ρ = 2*r*h*(r*h)/ρ := by ring
      _ ≤ 2*(ρ*c/16)*h*(r*h)/ρ := by gcongr
      _ = _ := by field_simp; ring
  have b5 : ζ < c*h*(r*h)/4 := Q.gap
  have b6 : c*h*(r*h)/2 = c*h*(r*h)/4 + c*h/8*(r*h) + c*h/8*(r*h) := by ring
  linarith

end OracleCount.PhiFinite
