module

public import PhiFinite.ClusterMove
public import PhiFinite.ClusterCell

/-! # The path near an isolated cluster

Stage 4 of `oracle/notes/phi-law-finite.md`, section 7, for one path. J is [X, X+3n], the cluster
is in [X+n, X+2n], and T is [X-w, X] and [X+3n, X+3n+w]. A coarse cell has m fine cells.

* `right_sign`, `left_sign`: the path has one sign against the chord of each outer bin.
* `clu_cell`: so the path lies in the event `Cell` with these signs.
* `clu_drop`: both signs negative, and regular at the scale h. Then the least cost falls, if the
  height rises by h. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ Y τ d σ : ℝ} {X w n m J M i p q j y z : ℕ} {b g : ℕ → ℝ}

/-- The sizes. -/
structure Frame (δ e ρ Y τ d : ℝ) (X w n m J : ℕ) : Prop where
  hδ : 0 < δ
  he : 0 < e
  he1 : e ≤ 1
  hρ : 0 < ρ
  hρ1 : ρ ≤ 1
  hY : 0 < Y
  hτ : 0 < τ
  hw : 0 < w
  hX : w ≤ X
  hnw : 2*n ≤ w
  hm : 0 < m
  hme : Even m
  hJ : 1 ≤ J
  room : δ*(2*n+w+2) ≤ ρ
  fit : m*(J+3) ≤ n
  drift : 4*(Y*√(δ*m)) ≤ 1
  small : 2*τ + 2*(Y*δ) < ρ*(δ*m)/3
  hd : d ≤ δ*m
  one : 32*√(e*δ) ≤ ρ*(δ*m)

/-- An isolated cluster in the middle part, with its outer bins. -/
structure Clu (δ e ρ d σ Y : ℝ) (b : ℕ → ℝ) (X n M : ℕ) (g : ℕ → ℝ) (i p q j : ℕ) : Prop where
  hip : Next (pts (finCost δ e b g) M) i p
  hqj : Next (pts (finCost δ e b g) M) q j
  hpq : p ≤ q
  len : δ*((q:ℝ)-p) ≤ d
  h1 : ρ ≤ δ*((p:ℝ)-i)
  h2 : ρ ≤ δ*((j:ℝ)-q)
  kink : |MeshExcess.slope g q j - MeshExcess.slope g i p| ≤ σ*√δ
  s1 : |MeshExcess.slope g i p| ≤ Y*√δ
  s2 : |MeshExcess.slope g q j| ≤ Y*√δ
  hp : X + n ≤ p
  hq : q ≤ X + 2*n

/-- Small steps on J. -/
def Smooth (δ τ : ℝ) (X n : ℕ) (g : ℕ → ℝ) : Prop := ∀ l, X ≤ l → l < X + 3*n → √δ*|g l| ≤ τ

/-- The path minus the chord, on the left. -/
def dL (δ : ℝ) (g : ℕ → ℝ) (i p y : ℕ) : ℝ :=
  √δ*(psum g y - psum g p + ((p:ℝ)-y)*MeshExcess.slope g i p)

/-- The path minus the chord, on the right. -/
def dR (δ : ℝ) (g : ℕ → ℝ) (q j z : ℕ) : ℝ :=
  √δ*(psum g z - psum g q - ((z:ℝ)-q)*MeshExcess.slope g q j)

theorem Clu.left (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j) :
    i + w ≤ X := by
  have h : δ*(2*n+w+2) ≤ δ*((p:ℝ)-i) := F.room.trans C.h1
  have h1 := le_of_mul_le_mul_left h F.hδ
  have h2 : i + (2*n+w+2) ≤ p := by
    have : ((i + (2*n+w+2) : ℕ):ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast this
  have := C.hpq; have := C.hq
  omega

theorem Clu.right (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j) :
    X + 3*n + w + 2 ≤ j := by
  have h : δ*(2*n+w+2) ≤ δ*((j:ℝ)-q) := F.room.trans C.h2
  have h1 := le_of_mul_le_mul_left h F.hδ
  have h2 : q + (2*n+w+2) ≤ j := by
    have : ((q + (2*n+w+2) : ℕ):ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  have := C.hpq; have := C.hp
  omega

theorem Clu.short (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j) :
    q ≤ p + m := by
  have h : δ*((q:ℝ)-p) ≤ δ*m := C.len.trans F.hd
  have h1 := le_of_mul_le_mul_left h F.hδ
  have : (q:ℝ) ≤ ((p + m : ℕ):ℝ) := by push_cast; linarith
  exact_mod_cast this

/-! ### Two facts about sequences on the even points -/

/-- No change of the sign. -/
theorem one_sign {f : ℕ → ℝ} {a : ℝ} {z₀ Z : ℕ} (ha : 0 < a)
    (h1 : ∀ z, Even z → z₀ ≤ z → z ≤ Z → a ≤ |f z|)
    (h2 : ∀ z, z₀ ≤ z → z + 2 ≤ Z → |f (z+2) - f z| < 2*a) :
    (∀ z, Even z → z₀ ≤ z → z ≤ Z → 0 < f z) ∨ (∀ z, Even z → z₀ ≤ z → z ≤ Z → f z < 0) := by
  -- the first even point
  obtain ⟨y, hy, hy1, hy2⟩ : ∃ y, Even y ∧ z₀ ≤ y ∧ y ≤ z₀ + 1 := by
    rcases Nat.even_or_odd z₀ with h | h
    · exact ⟨z₀, h, le_rfl, by omega⟩
    · exact ⟨z₀+1, h.add_one, by omega, le_rfl⟩
  have hz (z : ℕ) (hz : Even z) (h : z₀ ≤ z) : ∃ t, z = y + 2*t := by
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := hz
    exact ⟨v-u, by omega⟩
  have he (t : ℕ) : Even (y + 2*t) := hy.add (even_two_mul t)
  rcases lt_or_ge 0 (f y) with h | h
  · left
    have key (t : ℕ) (ht : y + 2*t ≤ Z) : a ≤ f (y+2*t) := by
      induction t with
      | zero =>
        have := h1 y hy hy1 (by omega)
        rwa [abs_of_pos h] at this
      | succ t ih =>
        have h3 := ih (by omega)
        have h4 := abs_lt.1 (h2 (y+2*t) (by omega) (by omega))
        have h5 := h1 (y+2*(t+1)) (he _) (by omega) ht
        rw [show y+2*(t+1) = y+2*t+2 by ring] at h5 ⊢
        rcases le_abs.1 h5 with h6 | h6
        · exact h6
        · linarith [h4.1]
    intro z h3 h4 h5
    obtain ⟨t, rfl⟩ := hz z h3 h4
    exact ha.trans_le (key t h5)
  · right
    have key (t : ℕ) (ht : y + 2*t ≤ Z) : f (y+2*t) ≤ -a := by
      induction t with
      | zero =>
        have := h1 y hy hy1 (by omega)
        rw [abs_of_nonpos h] at this
        simp only [mul_zero, add_zero]; linarith
      | succ t ih =>
        have h3 := ih (by omega)
        have h4 := abs_lt.1 (h2 (y+2*t) (by omega) (by omega))
        have h5 := h1 (y+2*(t+1)) (he _) (by omega) ht
        rw [show y+2*(t+1) = y+2*t+2 by ring] at h5 ⊢
        rcases le_abs.1 h5 with h6 | h6
        · linarith [h4.2]
        · linarith
    intro z h3 h4 h5
    obtain ⟨t, rfl⟩ := hz z h3 h4
    linarith [key t h5]

/-- A level is crossed. -/
theorem crossing {f : ℕ → ℝ} {a h : ℝ} {z₁ z₂ : ℕ} (h12 : z₁ ≤ z₂) (e1 : Even z₁) (e2 : Even z₂)
    (h1 : -h ≤ f z₁) (h2 : f z₂ ≤ -h) (h3 : ∀ z, z₁ ≤ z → z + 2 ≤ z₂ → |f (z+2) - f z| ≤ a)
    (ha : 0 ≤ a) : ∃ z, Even z ∧ z₁ ≤ z ∧ z ≤ z₂ ∧ |f z + h| ≤ a := by
  obtain ⟨t, rfl⟩ : ∃ t, z₂ = z₁ + 2*t := by
    obtain ⟨u, rfl⟩ := e1
    obtain ⟨v, rfl⟩ := e2
    exact ⟨v-u, by omega⟩
  clear h12 e2
  induction t with
  | zero =>
    refine ⟨z₁, e1, le_rfl, by omega, ?_⟩
    simp only [mul_zero, add_zero] at h2
    rw [show f z₁ + h = 0 by linarith, abs_zero]; exact ha
  | succ t ih =>
    rcases le_or_gt (f (z₁+2*t)) (-h) with h4 | h4
    · obtain ⟨z, a1, a2, a3, a4⟩ := ih h4 fun z k1 k2 => h3 z k1 (by omega)
      exact ⟨z, a1, a2, by omega, a4⟩
    · refine ⟨z₁+2*(t+1), e1.add (even_two_mul _), by omega, le_rfl, ?_⟩
      have h5 := abs_le.1 (h3 (z₁+2*t) (by omega) (by omega))
      rw [show z₁+2*(t+1) = z₁+2*t+2 by ring] at h2 ⊢
      exact abs_le.2 ⟨by linarith [h5.1], by linarith⟩

/-! ### Steps and signs -/

theorem step_core (F : Frame δ e ρ Y τ d X w n m J) (hS : Smooth δ τ X n g) {s : ℝ}
    (hs : |s| ≤ Y*√δ) (h1 : X ≤ z) (h2 : z + 2 ≤ X + 3*n) :
    |√δ*(g z + g (z+1) - 2*s)| ≤ 2*τ + 2*(Y*δ) := by
  have hs0 : 0 < √δ := Real.sqrt_pos.2 F.hδ
  have hsq : √δ*√δ = δ := Real.mul_self_sqrt F.hδ.le
  have k1 := hS z h1 (by omega)
  have k2 := hS (z+1) (by omega) (by omega)
  have k3 : √δ*|s| ≤ Y*δ := by
    calc _ ≤ √δ*(Y*√δ) := by gcongr
      _ = Y*(√δ*√δ) := by ring
      _ = _ := by rw [hsq]
  rw [abs_mul, abs_of_pos hs0]
  have k4 : |g z + g (z+1) - 2*s| ≤ |g z| + |g (z+1)| + 2*|s| := by
    calc _ ≤ |g z + g (z+1)| + |2*s| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul 2, abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr; exact abs_add_le _ _
  calc _ ≤ √δ*(|g z| + |g (z+1)| + 2*|s|) := by gcongr
    _ = √δ*|g z| + √δ*|g (z+1)| + 2*(√δ*|s|) := by ring
    _ ≤ _ := by linarith

theorem dR_step (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    (hS : Smooth δ τ X n g) (h1 : X ≤ z) (h2 : z + 2 ≤ X + 3*n) :
    |dR δ g q j (z+2) - dR δ g q j z| ≤ 2*τ + 2*(Y*δ) := by
  have h := step_core F hS C.s2 h1 h2
  have : dR δ g q j (z+2) - dR δ g q j z = √δ*(g z + g (z+1) - 2*MeshExcess.slope g q j) := by
    unfold dR
    rw [show z+2 = z+1+1 from rfl, psum_succ, psum_succ]; push_cast; ring
  rwa [this]

theorem dL_step (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    (hS : Smooth δ τ X n g) (h1 : X ≤ z) (h2 : z + 2 ≤ X + 3*n) :
    |dL δ g i p (z+2) - dL δ g i p z| ≤ 2*τ + 2*(Y*δ) := by
  have h := step_core F hS C.s1 h1 h2
  have : dL δ g i p (z+2) - dL δ g i p z = √δ*(g z + g (z+1) - 2*MeshExcess.slope g i p) := by
    unfold dL
    rw [show z+2 = z+1+1 from rfl, psum_succ, psum_succ]; push_cast; ring
  rwa [this]

theorem Frame.three (F : Frame δ e ρ Y τ d X w n m J) : 3*m ≤ n := by
  have := F.fit
  have : m*3 ≤ m*(J+3) := Nat.mul_le_mul_left m (by omega)
  omega

theorem right_sign (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    (hb : Site b) (hS : Smooth δ τ X n g) :
    (∀ z, Even z → q + m ≤ z → z ≤ X + 3*n → 0 < dR δ g q j z) ∨
      (∀ z, Even z → q + m ≤ z → z ≤ X + 3*n → dR δ g q j z < 0) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 F.hm
  have hj := C.right F
  have g1 := C.hp
  have g2 := C.hpq
  have g3 := F.hnw
  have g4 := F.hm
  refine one_sign (a := ρ*(δ*m)/6) (by have := F.hρ; have := F.hδ; positivity)
    (fun z h1 h2 h3 => ?_) fun z h1 h2 => ?_
  · have r1 : (m:ℝ) ≤ (z:ℝ) - q := by
      have : ((q + m : ℕ):ℝ) ≤ z := Nat.cast_le.2 h2
      push_cast at this; linarith
    have r2 : (z:ℝ) - q ≤ (j:ℝ) - z := by
      have : ((z + z : ℕ):ℝ) ≤ ((j + q : ℕ):ℝ) := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have hu : δ*m ≤ δ*((z:ℝ)-q) := by have := F.hδ; gcongr
    have h := one_side F.hδ F.he F.he1 F.hρ hb g (next_prev C.hqj) (by omega)
      (by omega) h1 C.h2 (u := δ*((z:ℝ)-q)) (by rw [min_eq_left r2])
      (F.one.trans (by have := F.hρ; gcongr))
    rw [dR, abs_mul, abs_of_pos (Real.sqrt_pos.2 F.hδ)]
    refine le_trans ?_ h
    have := F.hρ; gcongr
  · refine (dR_step F C hS (by omega) h2).trans_lt ?_
    linarith [F.small]

theorem left_sign (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    (hb : Site b) (hS : Smooth δ τ X n g) :
    (∀ y, Even y → X ≤ y → y + m ≤ p → 0 < dL δ g i p y) ∨
      (∀ y, Even y → X ≤ y → y + m ≤ p → dL δ g i p y < 0) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 F.hm
  have hi := C.left F
  have g1 := C.hq
  have g2 := C.hpq
  have g3 := F.hnw
  have g4 := F.hw
  have g7 := C.hp
  have g8 := F.hm
  have g9 := F.three
  have key := one_sign (f := dL δ g i p) (z₀ := X) (Z := p - m) (a := ρ*(δ*m)/6)
    (by have := F.hρ; have := F.hδ; positivity)
    (fun y h1 h2 h3 => ?_) fun y h1 h2 => ?_
  · exact key.imp (fun h y h1 h2 h3 => h y h1 h2 (by omega)) fun h y h1 h2 h3 =>
      h y h1 h2 (by omega)
  · have r1 : (m:ℝ) ≤ (p:ℝ) - y := by
      have : ((y + m : ℕ):ℝ) ≤ p := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have r2 : (p:ℝ) - y ≤ (y:ℝ) - i := by
      have : ((p + i : ℕ):ℝ) ≤ ((y + y : ℕ):ℝ) := Nat.cast_le.2 (by omega)
      push_cast at this; linarith
    have hu : δ*m ≤ δ*((p:ℝ)-y) := by have := F.hδ; gcongr
    have h := one_side F.hδ F.he F.he1 F.hρ hb g (next_prev C.hip) (by omega : i < y)
      (by omega) h1 C.h1 (u := δ*((p:ℝ)-y)) (by rw [min_eq_right r2])
      (F.one.trans (by have := F.hρ; gcongr))
    have e1 : dL δ g i p y = √δ*(psum g y - psum g i - ((y:ℝ)-i)*MeshExcess.slope g i p) := by
      have hL := len_pos C.hip.2.2.1
      have : psum g p - psum g i = ((p:ℝ)-i)*MeshExcess.slope g i p := by
        rw [MeshExcess.slope]; field_simp
      unfold dL; linear_combination -√δ*this
    rw [e1, abs_mul, abs_of_pos (Real.sqrt_pos.2 F.hδ)]
    refine le_trans ?_ h
    have := F.hρ; gcongr
  · refine (dL_step F C hS (by omega) (by omega)).trans_lt ?_
    linarith [F.small]

/-! ### The event Cell -/

/-- The coarse cell next to the first knot. -/
theorem cell_index (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j) :
    ∃ k, X + n ≤ m*k + 2*m ∧ m*k + m ≤ X + 2*n ∧ m*k + m ≤ p ∧ p < m*k + 2*m ∧ q < m*k + 3*m := by
  have h0 := F.hm
  have h1 := Nat.div_add_mod p m
  have h2 := Nat.mod_lt p h0
  have h3 := C.short F
  have h4 := C.hp
  have h5 := C.hpq
  have h6 := C.hq
  have h7 := F.three
  obtain ⟨k, hk⟩ : ∃ k, p/m = k+1 := by
    have : 1 ≤ p/m := (Nat.one_le_div_iff h0).2 (by omega)
    exact ⟨p/m-1, by omega⟩
  rw [hk, mul_add, mul_one] at h1
  exact ⟨k, by omega, by omega, by omega, by omega, by omega⟩

theorem room_right (F : Frame δ e ρ Y τ d X w n m J) {k l : ℕ} (hk : m*k + m ≤ X + 2*n)
    (hl : l ≤ J) : m*k + 4*m + m*l ≤ X + 3*n := by
  have h1 := F.fit
  have h2 : m*l ≤ m*J := Nat.mul_le_mul_left m hl
  rw [mul_add] at h1; omega

theorem room_left (F : Frame δ e ρ Y τ d X w n m J) {k l : ℕ} (hk : X + n ≤ m*k + 2*m)
    (hl : l ≤ J) : X + m*l ≤ m*k := by
  have h1 := F.fit
  have h2 : m*l ≤ m*J := Nat.mul_le_mul_left m hl
  rw [mul_add] at h1; omega

/-- The path at the coarse points on the right, against the coarse walk. -/
theorem right_walk (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    {k l : ℕ} (hk1 : m*k + m ≤ p) (hk2 : q < m*k + 3*m) {t : ℝ} (ht : |t| = 1) :
    |t*dR δ g q j (m*k + 4*m + m*l) - √(δ*m)*(t*rightW m (m*k) g l)| ≤
      √(δ*m)*(cellOsc m (m*k) g + Y*√(δ*m)*l + 1) := by
  have hδ := F.hδ
  have hY := F.hY
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 F.hm
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have hq0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 hm0
  have hsm : √(δ*m) = √δ*√m := Real.sqrt_mul hδ.le _
  have hsm2 : √(δ*m)*√(δ*m) = δ*m := Real.mul_self_sqrt (by positivity)
  have hsq : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
  have hpq := C.hpq
  have h1 := cellOsc_le (g := g) (m := m) (u := m*k) (l := m*k + 4*m) (l' := q) (by omega)
    (by omega) (by omega) (by omega) F.hm
  have e1 : t*dR δ g q j (m*k + 4*m + m*l) - √(δ*m)*(t*rightW m (m*k) g l) =
      t*(√δ*(psum g (m*k + 4*m) - psum g q) -
        √δ*((((m*k + 4*m + m*l : ℕ):ℝ) - q)*MeshExcess.slope g q j)) := by
    rw [dR, rightW, hsm]; field_simp; ring
  rw [e1, abs_mul, ht, one_mul]
  have r1 : (0:ℝ) ≤ ((m*k + 4*m + m*l : ℕ):ℝ) - q :=
    sub_nonneg.2 (Nat.cast_le.2 (by have := Nat.zero_le (m*l); omega))
  have r2 : ((m*k + 4*m + m*l : ℕ):ℝ) - q ≤ 4*m + m*l := by
    have : ((m*k + 4*m + m*l : ℕ):ℝ) ≤ ((q + 4*m + m*l : ℕ):ℝ) := Nat.cast_le.2 (by omega)
    push_cast at this ⊢; linarith
  have h2 : |√δ*((((m*k + 4*m + m*l : ℕ):ℝ) - q)*MeshExcess.slope g q j)| ≤
      √(δ*m)*(Y*√(δ*m)*l + 1) := by
    rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg r1]
    calc _ ≤ √δ*((4*m + m*l)*(Y*√δ)) := by have := C.s2; gcongr
      _ = Y*(√δ*√δ)*m*(l+4) := by ring
      _ = Y*(δ*m)*(l+4) := by rw [hsq]; ring
      _ = √(δ*m)*(Y*√(δ*m)*l + 4*(Y*√(δ*m))) := by
        linear_combination -(Y*(l+4))*hsm2
      _ ≤ _ := by have := F.drift; gcongr
  have h3 : |√δ*(psum g (m*k + 4*m) - psum g q)| ≤ √(δ*m)*cellOsc m (m*k) g := by
    rw [abs_mul, abs_of_pos hs0, hsm]
    calc _ ≤ √δ*(cellOsc m (m*k) g*√m) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h3 h2
    _ = _ := by ring

/-- The same on the left. -/
theorem left_walk (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    {k l : ℕ} (hk1 : m*k + m ≤ p) (hk2 : p < m*k + 2*m) (hl : m*l ≤ m*k) {s : ℝ} (hs : |s| = 1) :
    |s*dL δ g i p (m*k - m*l) - √(δ*m)*(s*leftW m (m*k) g l)| ≤
      √(δ*m)*(cellOsc m (m*k) g + Y*√(δ*m)*l + 1) := by
  have hδ := F.hδ
  have hY := F.hY
  have hm0 : (0:ℝ) < m := Nat.cast_pos.2 F.hm
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have hq0 : 0 < √(m:ℝ) := Real.sqrt_pos.2 hm0
  have hsm : √(δ*m) = √δ*√m := Real.sqrt_mul hδ.le _
  have hsm2 : √(δ*m)*√(δ*m) = δ*m := Real.mul_self_sqrt (by positivity)
  have hsq : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
  have h1 := cellOsc_le (g := g) (m := m) (u := m*k) (l := m*k) (l' := p) (by omega)
    (by omega) (by omega) (by omega) F.hm
  have e1 : s*dL δ g i p (m*k - m*l) - √(δ*m)*(s*leftW m (m*k) g l) =
      s*(√δ*(psum g (m*k) - psum g p) -
        -(√δ*(((p:ℝ) - ((m*k - m*l : ℕ):ℝ))*MeshExcess.slope g i p))) := by
    rw [dL, leftW, hsm]; field_simp; ring
  rw [e1, abs_mul, hs, one_mul]
  have r1 : (0:ℝ) ≤ (p:ℝ) - ((m*k - m*l : ℕ):ℝ) := sub_nonneg.2 (Nat.cast_le.2 (by omega))
  have r2 : (p:ℝ) - ((m*k - m*l : ℕ):ℝ) ≤ 4*m + m*l := by
    have : (p:ℝ) ≤ (((m*k - m*l : ℕ) + 4*m + m*l : ℕ):ℝ) := Nat.cast_le.2 (by omega)
    rw [Nat.cast_add, Nat.cast_add] at this
    push_cast at this ⊢; linarith
  have h2 : |-(√δ*(((p:ℝ) - ((m*k - m*l : ℕ):ℝ))*MeshExcess.slope g i p))| ≤
      √(δ*m)*(Y*√(δ*m)*l + 1) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg r1]
    calc _ ≤ √δ*((4*m + m*l)*(Y*√δ)) := by have := C.s1; gcongr
      _ = Y*(√δ*√δ)*m*(l+4) := by ring
      _ = Y*(δ*m)*(l+4) := by rw [hsq]; ring
      _ = √(δ*m)*(Y*√(δ*m)*l + 4*(Y*√(δ*m))) := by
        linear_combination -(Y*(l+4))*hsm2
      _ ≤ _ := by have := F.drift; gcongr
  have h3 : |√δ*(psum g (m*k) - psum g p)| ≤ √(δ*m)*cellOsc m (m*k) g := by
    rw [abs_mul, abs_of_pos hs0, hsm]
    calc _ ≤ √δ*(cellOsc m (m*k) g*√m) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h3 h2
    _ = _ := by ring

theorem scale_pos (F : Frame δ e ρ Y τ d X w n m J) : 0 < √(δ*m) :=
  Real.sqrt_pos.2 (mul_pos F.hδ (Nat.cast_pos.2 F.hm))

/-- The signs give the event `Cell`. -/
theorem clu_cell (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    {k : ℕ} (hk : X + n ≤ m*k + 2*m) (hk' : m*k + m ≤ X + 2*n) (hk1 : m*k + m ≤ p)
    (hk2 : p < m*k + 2*m) (hk3 : q < m*k + 3*m) {s t : ℝ} (hs : |s| = 1) (ht : |t| = 1)
    (hL : ∀ y, Even y → X ≤ y → y + m ≤ p → 0 < s*dL δ g i p y)
    (hR : ∀ z, Even z → q + m ≤ z → z ≤ X + 3*n → 0 < t*dR δ g q j z) :
    g ∈ Cell m (m*k) J (Y*√(δ*m)) s t := by
  intro l hl
  rw [Finset.mem_Icc] at hl
  have hS := scale_pos F
  have hle := room_left F hk hl.2
  constructor
  · have h1 := hL (m*k - m*l)
      (by rw [← Nat.mul_sub]; exact F.hme.mul_right _) (by omega) (by omega)
    have h2 := (abs_le.1 (left_walk F C hk1 hk2 (l := l) (by omega) hs)).2
    refine le_of_mul_le_mul_left (a := √(δ*m)) ?_ hS
    rw [mul_zero]; linarith
  · have h1 := hR (m*k + 4*m + m*l)
      (((F.hme.mul_right _).add (F.hme.mul_left _)).add (F.hme.mul_right _))
      (by have := Nat.zero_le (m*l); omega) (room_right F hk' hl.2)
    have h2 := (abs_le.1 (right_walk F C hk1 hk3 (l := l) ht)).2
    refine le_of_mul_le_mul_left (a := √(δ*m)) ?_ hS
    rw [mul_zero]; linarith

/-! ### Regular scales -/

/-- The paths that stay below the chords and are irregular at the scale H. -/
def Irr (m u J J₁ J₂ : ℕ) (μ H : ℝ) : Set (ℕ → ℝ) := Cell m u J μ (-1) (-1) ∩
  ({g | H ≤ cellOsc m u g} ∪
    ({g | H ≤ cellOsc m u g + 1 + μ*J₁ + (-1)*rightW m u g J₁} ∪
      {g | H ≤ cellOsc m u g + 1 + μ*J₁ + (-1)*leftW m u g J₁}) ∪
    ({g | cellOsc m u g + 1 + μ*J₂ + (-1)*rightW m u g J₂ ≤ 7*H} ∪
      {g | cellOsc m u g + 1 + μ*J₂ + (-1)*leftW m u g J₂ ≤ 7*H}))

/-- (7.3) at a regular scale. -/
theorem clu_drop (F : Frame δ e ρ Y τ d X w n m J) (C : Clu δ e ρ d σ Y b X n M g i p q j)
    (hb : Site b) (hS : Smooth δ τ X n g)
    {k : ℕ} (hk : X + n ≤ m*k + 2*m) (hk' : m*k + m ≤ X + 2*n) (hk1 : m*k + m ≤ p)
    (hk2 : p < m*k + 2*m) (hk3 : q < m*k + 3*m)
    (hL : ∀ y, Even y → X ≤ y → y + m ≤ p → dL δ g i p y < 0)
    (hR : ∀ z, Even z → q + m ≤ z → z ≤ X + 3*n → dR δ g q j z < 0)
    {J₁ J₂ : ℕ} {H h β R Λ : ℝ} (hI : g ∉ Irr m (m*k) J J₁ J₂ (Y*√(δ*m)) H) (hH : 1 ≤ H)
    (hhH : h = √(δ*m)*H) (hJ1 : J₁ ≤ J₂) (hJ2 : J₂ ≤ J) (hμ : Y*√(δ*m)*J₂ ≤ H)
    (hβ : 0 < β) (hβJ : β ≤ δ*(m*(J₁+1))) (hdβ : d ≤ β) (hN : δ*(m*(2*J₂+4)) ≤ ρ/4)
    (hR0 : 0 ≤ R) (hRg : √δ*|psum g q - psum g p| ≤ R) (hΛ : δ*((j:ℝ)-i) ≤ Λ) :
    opt (finCost δ e b (lift δ (X-w) w (X+3*n) h g)) M ≤ opt (finCost δ e b g) M - ρ^2*β/8 +
      (4*Y*(2*τ + 2*(Y*δ)) + 2*(2*τ + 2*(Y*δ))*(Y+R)/β + 4*(2*τ + 2*(Y*δ))^2/β) +
      (3*δ/β + 2*√δ*Λ) := by
  have hδ := F.hδ
  have hY := F.hY
  have hτ := F.hτ
  have hs := scale_pos F
  have hcell : g ∈ Cell m (m*k) J (Y*√(δ*m)) (-1) (-1) := by
    refine clu_cell F C hk hk' hk1 hk2 hk3 (by simp) (by simp) (fun y a1 a2 a3 => ?_)
      fun z a1 a2 a3 => ?_
    · linarith [hL y a1 a2 a3]
    · linarith [hR z a1 a2 a3]
  have hI' : ¬ (((H ≤ cellOsc m (m*k) g) ∨
      (H ≤ cellOsc m (m*k) g + 1 + Y*√(δ*m)*J₁ + (-1)*rightW m (m*k) g J₁ ∨
        H ≤ cellOsc m (m*k) g + 1 + Y*√(δ*m)*J₁ + (-1)*leftW m (m*k) g J₁)) ∨
      (cellOsc m (m*k) g + 1 + Y*√(δ*m)*J₂ + (-1)*rightW m (m*k) g J₂ ≤ 7*H ∨
        cellOsc m (m*k) g + 1 + Y*√(δ*m)*J₂ + (-1)*leftW m (m*k) g J₂ ≤ 7*H)) :=
    fun h => hI ⟨hcell, h⟩
  push Not at hI'
  obtain ⟨⟨i1, i2, i3⟩, i4, i5⟩ := hI'
  have hl1 := room_left F hk (hJ1.trans hJ2)
  have hl2 := room_left F hk hJ2
  have hr2 := room_right F hk' hJ2
  have hm12 : m*J₁ ≤ m*J₂ := Nat.mul_le_mul_left m hJ1
  have hme := F.hme
  have ev (l : ℕ) : Even (m*k + 4*m + m*l) :=
    ((hme.mul_right _).add (hme.mul_left _)).add (hme.mul_right _)
  have ev' (l : ℕ) : Even (m*k - m*l) := by rw [← Nat.mul_sub]; exact hme.mul_right _
  -- the four depths
  have w1 := abs_le.1 (right_walk F C hk1 hk3 (l := J₁) (t := -1) (by simp))
  have w2 := abs_le.1 (right_walk F C hk1 hk3 (l := J₂) (t := -1) (by simp))
  have w3 := abs_le.1 (left_walk F C hk1 hk2 (l := J₁) (by omega) (s := -1) (by simp))
  have w4 := abs_le.1 (left_walk F C hk1 hk2 (l := J₂) (by omega) (s := -1) (by simp))
  set o := cellOsc m (m*k) g
  set S := √(δ*m)
  set μ := Y*S
  have x1 : -h ≤ dR δ g q j (m*k + 4*m + m*J₁) := by
    have := mul_lt_mul_of_pos_left i2 hs
    linarith [w1.2]
  have x2 : dR δ g q j (m*k + 4*m + m*J₂) ≤ -h := by
    have a1 := mul_lt_mul_of_pos_left i4 hs
    have a2 := mul_lt_mul_of_pos_left i1 hs
    have a3 := mul_le_mul_of_nonneg_left hμ hs.le
    have a4 := mul_le_mul_of_nonneg_left hH hs.le
    linarith [w2.1]
  have x3 : -h ≤ dL δ g i p (m*k - m*J₁) := by
    have := mul_lt_mul_of_pos_left i3 hs
    linarith [w3.2]
  have x4 : dL δ g i p (m*k - m*J₂) ≤ -h := by
    have a1 := mul_lt_mul_of_pos_left i5 hs
    have a2 := mul_lt_mul_of_pos_left i1 hs
    have a3 := mul_le_mul_of_nonneg_left hμ hs.le
    have a4 := mul_le_mul_of_nonneg_left hH hs.le
    linarith [w4.1]
  have hτ' : 0 ≤ 2*τ + 2*(Y*δ) := by positivity
  obtain ⟨z, z1, z2, z3, z4⟩ := crossing (f := dR δ g q j) (by omega) (ev J₁) (ev J₂) x1 x2
    (fun z a1 a2 => dR_step F C hS (by have := Nat.zero_le (m*J₁); omega) (by omega)) hτ'
  obtain ⟨y, y1, y2, y3, y4⟩ := crossing (f := fun y => -dL δ g i p y) (h := -h)
    (z₁ := m*k - m*J₂) (z₂ := m*k - m*J₁) (by omega) (ev' J₂) (ev' J₁) (by linarith)
    (by linarith) (a := 2*τ + 2*(Y*δ))
    (fun y a1 a2 => by
      have := dL_step F C hS (z := y) (by omega) (by omega)
      rwa [abs_sub_comm, show dL δ g i p y - dL δ g i p (y+2) =
        -dL δ g i p (y+2) - -dL δ g i p y by ring] at this) hτ'
  have y5 : |dL δ g i p y + h| ≤ 2*τ + 2*(Y*δ) := by
    rwa [show -dL δ g i p y + -h = -(dL δ g i p y + h) by ring, abs_neg] at y4
  have hAw : X - w + w = X := Nat.sub_add_cancel F.hX
  have hi := C.left F
  have hj := C.right F
  refine move_new hδ F.he F.he1 hb F.hw (by omega) C.hip C.hqj C.hpq (by omega) (by omega)
    (by omega) (by omega) y1 z1 F.hρ F.hρ1 hβ hY.le hR0 C.h1 C.h2 (hβJ.trans ?_) (hβJ.trans ?_)
    (C.len.trans hdβ) (le_trans ?_ hN) hΛ C.s1 C.s2 hRg y5 z4
  · have : ((y + m*(J₁+1) : ℕ):ℝ) ≤ p := Nat.cast_le.2 (by rw [mul_add, mul_one]; omega)
    push_cast at this
    gcongr; linarith
  · have : ((q + m*(J₁+1) : ℕ):ℝ) ≤ z := Nat.cast_le.2 (by rw [mul_add, mul_one]; omega)
    push_cast at this
    gcongr; linarith
  · have h7 : m*(2*J₂+4) = 2*(m*J₂) + 4*m := by ring
    have : (z:ℝ) ≤ ((y + m*(2*J₂+4) : ℕ):ℝ) := Nat.cast_le.2 (by omega)
    push_cast at this
    gcongr; linarith

end OracleCount.PhiFinite
