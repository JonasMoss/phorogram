module

public import PhiFinite.ClusterConcave

/-! # Two changes of the chain

Stage 4 of `oracle/notes/phi-law-finite.md`, (7.2) and (7.3), for one path g and the path
`lift δ A w B h g`.

* `move_same`: the least cost for the lifted path, with the same chain.
* `move_new`: the same, if the cluster is replaced by two points near the old chords. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {i j k m p q y z A w B M : ℕ}

/-! ### Bins of the lifted path -/

/-- The cost of a bin with real lengths. -/
theorem base_real (hδ : 0 < δ) (g : ℕ → ℝ) (h : i < j) : baseCost (δ*√δ) g i j =
    (δ * ((j:ℝ) - i))^3 / 12 + (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) := by
  have := len_pos h
  have hs : √δ^2 = δ := Real.sq_sqrt hδ.le
  have h10 : (δ*√δ)^2 = δ^3 := by rw [mul_pow, hs]; ring
  rw [baseCost, h10, mul_pow √δ, hs, mul_div_mul_left _ _ hδ.ne', mul_pow]

/-- Points whose flag does not depend on the height. -/
def Free (A w B k : ℕ) : Prop := k ≤ A ∨ (A + w + 2 ≤ k ∧ k ≤ B) ∨ B + w + 2 ≤ k

theorem flagF_lift (hAB : A + w ≤ B) (h : Free A w B k) (θ : ℝ) (g : ℕ → ℝ) :
    flagF (lift δ A w B θ g) k = flagF g k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [flagF]
  · unfold Free at h
    apply flagF_congr <;> apply lift_off <;> rw [Finset.mem_Ico] <;> omega

theorem fin_lift_eq (hAB : A + w ≤ B) (hi : Free A w B i) (hj : Free A w B j)
    (hh : hat δ A w B i = hat δ A w B j) (θ : ℝ) (g : ℕ → ℝ) :
    finCost δ e b (lift δ A w B θ g) i j = finCost δ e b g i j := by
  unfold finCost baseCost
  rw [flagF_lift hAB hi, flagF_lift hAB hj, psum_lift, psum_lift, hh]
  congr 5; ring

theorem fin_left (hAB : A + w ≤ B) (hj : j ≤ A) (hij : i < j) (θ : ℝ) (g : ℕ → ℝ) :
    finCost δ e b (lift δ A w B θ g) i j = finCost δ e b g i j :=
  fin_lift_eq hAB (.inl (by omega)) (.inl hj) (by rw [hat_left (by omega) hAB, hat_left hj hAB])
    θ g

theorem fin_right (hAB : A + w ≤ B) (hi : B + w + 2 ≤ i) (hij : i < j) (θ : ℝ) (g : ℕ → ℝ) :
    finCost δ e b (lift δ A w B θ g) i j = finCost δ e b g i j :=
  fin_lift_eq hAB (.inr (.inr hi)) (.inr (.inr (by omega)))
    (by rw [hat_right (by omega) hAB, hat_right (by omega) hAB]) θ g

theorem fin_mid (hw : 0 < w) (hAB : A + w ≤ B) (hi : A + w + 2 ≤ i) (hj : j ≤ B) (hij : i < j)
    (θ : ℝ) (g : ℕ → ℝ) :
    finCost δ e b (lift δ A w B θ g) i j = finCost δ e b g i j :=
  fin_lift_eq hAB (.inr (.inl ⟨hi, by omega⟩)) (.inr (.inl ⟨by omega, hj⟩))
    (by rw [hat_mid hw (by omega) (by omega), hat_mid hw (by omega) (by omega)]) θ g

/-! ### The same chain -/

/-- (7.2). -/
theorem move_same (hδ : 0 < δ) (hw : 0 < w) (hAB : A + w ≤ B)
    (hip : Next (pts (finCost δ e b g) M) i p) (hqj : Next (pts (finCost δ e b g) M) q j)
    (hpq : p ≤ q) (hi : i ≤ A) (hp : A + w + 2 ≤ p) (hq : q ≤ B) (hj : B + w + 2 ≤ j)
    {ρ σ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ δ * ((p:ℝ) - i)) (h2 : ρ ≤ δ * ((j:ℝ) - q))
    (hσ : |MeshExcess.slope g q j - MeshExcess.slope g i p| ≤ σ * √δ) (h : ℝ) :
    opt (finCost δ e b (lift δ A w B h g)) M ≤
      opt (finCost δ e b g) M + 2*σ*|h| + 2*h^2/ρ := by
  set c := finCost δ e b g with hc
  set c' := finCost δ e b (lift δ A w B h g) with hc'
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have hs : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hw0 := hip.2.2.1
  have hw1 := hqj.2.2.1
  have a1 : opt c' i ≤ opt c i := opt_mono fun x y hxy hy => (fin_left hAB (by omega) hxy h g).le
  have a2 := opt_le c' hip.2.2.1
  have a3 : opt c' q ≤ opt c' p + (opt c q - opt c p) :=
    tail_le (pts_sub hqj.1 hip.2.1 hpq) fun x y hx hxy hy =>
      (fin_mid hw hAB (by omega) (by omega) hxy h g).le
  have a4 := opt_le c' hqj.2.2.1
  have a5 : opt c' M ≤ opt c' j + (opt c M - opt c j) :=
    tail_le hqj.2.1 fun x y hx hxy hy => (fin_right hAB (by omega) hxy h g).le
  have b1 := next_opt hip
  have b2 := next_opt hqj
  -- the two outer bins
  have hL1 := len_pos hip.2.2.1
  have hL2 := len_pos hqj.2.2.1
  have hsqc (D L : ℝ) (hL : 0 < L) (v : ℝ) :
      (D + v/√δ)^2/L = D^2/L + 2*v/√δ*(D/L) + v^2/(δ*L) := by
    have : v^2/(δ*L) = v^2/(√δ^2*L) := by rw [hs]
    rw [this]; field_simp; ring
  have e1 : c' i p = c i p + (2*h/√δ * MeshExcess.slope g i p + h^2/(δ*((p:ℝ)-i))) := by
    have k1 : psum g p + h*(1/√δ) - (psum g i + h*0) = psum g p - psum g i + h/√δ := by ring
    simp only [hc, hc', finCost, baseCost, MeshExcess.slope]
    rw [flagF_lift hAB (.inl hi), flagF_lift hAB (.inr (.inl ⟨hp, by omega⟩)), psum_lift,
      psum_lift, hat_left hi hAB, hat_mid hw (by omega) (by omega), k1, hsqc _ _ hL1]
    ring
  have e2 : c' q j = c q j + (-(2*h/√δ * MeshExcess.slope g q j) + h^2/(δ*((j:ℝ)-q))) := by
    have k1 : psum g j + h*0 - (psum g q + h*(1/√δ)) = psum g j - psum g q + -h/√δ := by ring
    simp only [hc, hc', finCost, baseCost, MeshExcess.slope]
    rw [flagF_lift hAB (.inr (.inl ⟨by omega, hq⟩)), flagF_lift hAB (.inr (.inr hj)), psum_lift,
      psum_lift, hat_right (by omega) hAB, hat_mid hw (by omega) (by omega), k1, hsqc _ _ hL2]
    ring
  have f1 : h^2/(δ*((p:ℝ)-i)) ≤ h^2/ρ := by gcongr
  have f2 : h^2/(δ*((j:ℝ)-q)) ≤ h^2/ρ := by gcongr
  have f3 : 2*h/√δ * MeshExcess.slope g i p - 2*h/√δ * MeshExcess.slope g q j ≤ 2*σ*|h| := by
    calc _ = -(2*h/√δ * (MeshExcess.slope g q j - MeshExcess.slope g i p)) := by ring
      _ ≤ |2*h/√δ * (MeshExcess.slope g q j - MeshExcess.slope g i p)| := neg_le_abs _
      _ = 2*|h|/√δ * |MeshExcess.slope g q j - MeshExcess.slope g i p| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ 2*|h|/√δ * (σ*√δ) := by gcongr
      _ = _ := by field_simp
  have f4 : 2*h^2/ρ = h^2/ρ + h^2/ρ := by ring
  linarith

/-! ### The new chain -/

/-- The numbers of (7.3): lengths L₁, L₂ of the outer bins, a and c of their parts next to the
cluster, d and D length and rise of the cluster, Q its squares. -/
theorem new_core {ρ β τ Y R L₁ L₂ a c d s s' D Q r₁ r₂ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hβ : 0 < β) (hY : 0 ≤ Y) (hR : 0 ≤ R) (hL1 : ρ ≤ L₁) (hL2 : ρ ≤ L₂)
    (ha : β ≤ a) (hc : β ≤ c) (hd : 0 ≤ d) (hdβ : d ≤ β) (hN : a + c + d ≤ ρ/4)
    (hs : |s| ≤ Y) (hs' : |s'| ≤ Y) (hD : |D| ≤ R) (hQ : D^2 ≤ Q*d) (hQ0 : 0 ≤ Q)
    (h1 : |r₁| ≤ τ) (h2 : |r₂| ≤ τ) :
    (L₁-a)^3/12 + (s*(L₁-a) + r₁)^2/(L₁-a) + ((a+c+d)^3/12 +
        (s*a + D + s'*c + (r₂-r₁))^2/(a+c+d)) + ((L₂-c)^3/12 + (s'*(L₂-c) - r₂)^2/(L₂-c)) ≤
      L₁^3/12 + s^2*L₁ + Q + (L₂^3/12 + s'^2*L₂) - ρ^2*β/8 +
        (4*Y*τ + 2*τ*(Y+R)/β + 4*τ^2/β) := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h1
  have ha0 : 0 < a := hβ.trans_le ha
  have hc0 : 0 < c := hβ.trans_le hc
  set N := a + c + d with hNd
  have hN0 : 0 < N := by positivity
  have hN2 : 2*β ≤ N := by linarith
  -- cubes
  have c1 {L x : ℝ} (hL : ρ ≤ L) (hx : 0 ≤ x) (hxL : x ≤ L) : (L-x)^3 ≤ L^3 - ρ^2*x := by
    have h3 : L^2*x ≤ L^3 - (L-x)^3 := by
      have : L^3 - (L-x)^3 - L^2*x = x*((L-x)*(2*L-x)) := by ring
      have h4 : 0 ≤ x*((L-x)*(2*L-x)) :=
        mul_nonneg hx (mul_nonneg (by linarith) (by linarith))
      linarith
    have h5 : ρ^2*x ≤ L^2*x := by gcongr
    linarith
  have c2 := c1 hL1 ha0.le (by linarith)
  have c3 := c1 hL2 hc0.le (by linarith)
  have c4 : N^3 ≤ ρ^2/8*(a+c) := by
    calc N^3 = N^2*N := by ring
      _ ≤ (ρ/4)^2*(2*(a+c)) := by gcongr; linarith
      _ = _ := by ring
  have c5 : ρ^2*(2*β) ≤ ρ^2*(a+c) := by gcongr; linarith
  -- outer squares
  have m1 : β ≤ L₁-a := by linarith
  have m2 : β ≤ L₂-c := by linarith
  have q0 {L v r : ℝ} (hL : β ≤ L) (hv : |v| ≤ Y) (hr : |r| ≤ τ) :
      (v*L + r)^2/L ≤ v^2*L + 2*Y*τ + τ^2/β := by
    have hL0 : 0 < L := hβ.trans_le hL
    have h3 : (v*L + r)^2/L = v^2*L + 2*(v*r) + r^2/L := by field_simp; ring
    have h4 : v*r ≤ Y*τ := by
      calc v*r ≤ |v*r| := le_abs_self _
        _ = |v| * |r| := abs_mul _ _
        _ ≤ _ := by gcongr
    have h5 : r^2/L ≤ τ^2/β := by
      have : r^2 ≤ τ^2 := by rw [← sq_abs r]; gcongr
      gcongr
    linarith
  have q1 := q0 m1 hs h1
  have q2 := q0 (r := -r₂) m2 hs' (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at q2
  -- the middle square
  set X := s*a + D + s'*c with hX
  have x1 : |X| ≤ Y + R := by
    have k1 : |s*a| ≤ Y*(1/2) := by rw [abs_mul, abs_of_pos ha0]; gcongr; linarith
    have k2 : |s'*c| ≤ Y*(1/2) := by rw [abs_mul, abs_of_pos hc0]; gcongr; linarith
    calc |X| ≤ |s*a| + |D| + |s'*c| := abs_add_three _ _ _
      _ ≤ _ := by linarith
  have x2 : X^2/N ≤ s^2*a + Q + s'^2*c := by
    rw [div_le_iff₀ hN0]
    have k3 : (s*a + s'*c)^2 ≤ (s^2*a + s'^2*c)*(a+c) := by
      have h3 : (s^2*a + s'^2*c)*(a+c) - (s*a + s'*c)^2 = a*c*(s-s')^2 := by ring
      have h4 : 0 ≤ a*c*(s-s')^2 := by positivity
      linarith
    set u := s*a + s'*c with hu
    set U := s^2*a + s'^2*c with hU
    have hU0 : 0 ≤ U := by positivity
    have k4 : 2*(u*D) ≤ U*d + Q*(a+c) := by
      have k5 : (u*D)^2 ≤ (U*d)*(Q*(a+c)) := by
        calc (u*D)^2 = u^2*D^2 := by ring
          _ ≤ (U*(a+c))*(Q*d) := by gcongr
          _ = _ := by ring
      have k6 : 0 ≤ U*d := by positivity
      have k7 : 0 ≤ Q*(a+c) := by positivity
      have k8 : (2*(u*D))^2 ≤ (U*d + Q*(a+c))^2 := by
        nlinarith [sq_nonneg (U*d - Q*(a+c))]
      exact (abs_le.1 (abs_le_of_sq_le_sq k8 (by positivity))).2
    calc X^2 = u^2 + 2*(u*D) + D^2 := by rw [hX, hu]; ring
      _ ≤ U*(a+c) + (U*d + Q*(a+c)) + Q*d := by gcongr
      _ = _ := by rw [hU, hNd]; ring
  have x3 : (X + (r₂-r₁))^2/N ≤ X^2/N + 2*τ*(Y+R)/β + 2*τ^2/β := by
    have hr : |r₂-r₁| ≤ 2*τ := by
      calc _ ≤ |r₂| + |r₁| := abs_sub _ _
        _ ≤ _ := by linarith
    have k1 : (X + (r₂-r₁))^2/N = X^2/N + 2*(X*(r₂-r₁))/N + (r₂-r₁)^2/N := by ring
    have k2 : X*(r₂-r₁) ≤ (Y+R)*(2*τ) := by
      calc _ ≤ |X*(r₂-r₁)| := le_abs_self _
        _ = |X| * |r₂-r₁| := abs_mul _ _
        _ ≤ _ := by gcongr
    have k3 : (r₂-r₁)^2 ≤ (2*τ)^2 := by rw [← sq_abs (r₂-r₁)]; gcongr
    have k4 : 2*(X*(r₂-r₁))/N ≤ 2*((Y+R)*(2*τ))/(2*β) := by
      calc _ ≤ 2*((Y+R)*(2*τ))/N := by gcongr
        _ ≤ _ := by gcongr
    have k5 : (r₂-r₁)^2/N ≤ (2*τ)^2/(2*β) := by gcongr
    have k6 : 2*((Y+R)*(2*τ))/(2*β) = 2*τ*(Y+R)/β := by field_simp
    have k7 : (2*τ)^2/(2*β) = 2*τ^2/β := by field_simp
    linarith
  have t1 : 4*τ^2/β = 2*τ^2/β + τ^2/β + τ^2/β := by ring
  have t2 : 0 ≤ ρ^2*β := by positivity
  linarith

/-- (7.3). -/
theorem move_new (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (hw : 0 < w)
    (hAB : A + w ≤ B)
    (hip : Next (pts (finCost δ e b g) M) i p) (hqj : Next (pts (finCost δ e b g) M) q j)
    (hpq : p ≤ q) (hi : i ≤ A) (hy : A + w ≤ y) (hz : z ≤ B) (hj : B + w + 2 ≤ j)
    (hye : Even y) (hze : Even z)
    {ρ β τ Y R Λ h : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : 0 < β) (hY : 0 ≤ Y) (hR : 0 ≤ R)
    (h1 : ρ ≤ δ * ((p:ℝ) - i)) (h2 : ρ ≤ δ * ((j:ℝ) - q))
    (ha : β ≤ δ * ((p:ℝ) - y)) (hc : β ≤ δ * ((z:ℝ) - q)) (hd : δ * ((q:ℝ) - p) ≤ β)
    (hN : δ * ((z:ℝ) - y) ≤ ρ/4) (hΛ : δ * ((j:ℝ) - i) ≤ Λ)
    (hs : |MeshExcess.slope g i p| ≤ Y*√δ) (hs' : |MeshExcess.slope g q j| ≤ Y*√δ)
    (hD : √δ * |psum g q - psum g p| ≤ R)
    (hr1 : |√δ * (psum g y - psum g p + ((p:ℝ) - y) * MeshExcess.slope g i p) + h| ≤ τ)
    (hr2 : |√δ * (psum g z - psum g q - ((z:ℝ) - q) * MeshExcess.slope g q j) + h| ≤ τ) :
    opt (finCost δ e b (lift δ A w B h g)) M ≤ opt (finCost δ e b g) M - ρ^2*β/8 +
      (4*Y*τ + 2*τ*(Y+R)/β + 4*τ^2/β) + (3*δ/β + 2*√δ*Λ) := by
  set c := finCost δ e b g with hcd
  set g' := lift δ A w B h g with hg'
  set c' := finCost δ e b g' with hc'
  have hs0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsq : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hL1 := len_pos hip.2.2.1
  have hL2 := len_pos hqj.2.2.1
  have hyp : y < p := by
    have : 0 < (p:ℝ) - y := pos_of_mul_pos_right (hβ.trans_le ha) hδ.le
    exact_mod_cast sub_pos.1 this
  have hqz : q < z := by
    have : 0 < (z:ℝ) - q := pos_of_mul_pos_right (hβ.trans_le hc) hδ.le
    exact_mod_cast sub_pos.1 this
  have hiy : i < y := by omega
  have hyz : y < z := by omega
  have hzj : z < j := by omega
  have a1 : opt c' i ≤ opt c i := opt_mono fun x y hxy hy => (fin_left hAB (by omega) hxy h g).le
  have a2 := opt_le c' hiy
  have a3 := opt_le c' hyz
  have a4 := opt_le c' hzj
  have a5 : opt c' M ≤ opt c' j + (opt c M - opt c j) :=
    tail_le hqj.2.1 fun x y hx hxy hy => (fin_right hAB (by omega) hxy h g).le
  have b1 := next_opt hip
  have b2 := next_opt hqj
  -- names for the numbers
  obtain ⟨s, hsd⟩ : ∃ s, s = MeshExcess.slope g i p / √δ := ⟨_, rfl⟩
  obtain ⟨s', hsd'⟩ : ∃ s', s' = MeshExcess.slope g q j / √δ := ⟨_, rfl⟩
  have es : MeshExcess.slope g i p = s*√δ := by rw [hsd]; field_simp
  have es' : MeshExcess.slope g q j = s'*√δ := by rw [hsd']; field_simp
  have hsY : |s| ≤ Y := by
    rw [hsd, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]; exact hs
  have hsY' : |s'| ≤ Y := by
    rw [hsd', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]; exact hs'
  have ei : psum g p - psum g i = ((p:ℝ) - i)*(s*√δ) := by
    rw [← es, MeshExcess.slope]; field_simp
  have ej : psum g j - psum g q = ((j:ℝ) - q)*(s'*√δ) := by
    rw [← es', MeshExcess.slope]; field_simp
  rw [es] at hr1
  rw [es'] at hr2
  obtain ⟨r₁, hr1d⟩ : ∃ r, r = √δ * (psum g y - psum g p + ((p:ℝ) - y) * (s*√δ)) + h := ⟨_, rfl⟩
  obtain ⟨r₂, hr2d⟩ : ∃ r, r = √δ * (psum g z - psum g q - ((z:ℝ) - q) * (s'*√δ)) + h := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = √δ * (psum g q - psum g p) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = opt c q - opt c p := ⟨_, rfl⟩
  rw [← hr1d] at hr1
  rw [← hr2d] at hr2
  have hbase {x y : ℕ} (hxy : x < y) : baseCost (δ*√δ) g x y ≤ c x y := by
    have := len_pos hxy
    have k1 := flagF_nonneg g x
    have k2 := flagF_nonneg g y
    have k3 := hb.1 y
    have : 0 ≤ e/((y:ℝ)-x) + √e*(δ*√δ)*((y:ℝ)-x)*(flagF g x + flagF g y) + b y := by positivity
    rw [hcd]; unfold finCost; linarith
  have hQ : D^2 ≤ Q*(δ*((q:ℝ)-p)) ∧ 0 ≤ Q := by
    rcases hpq.eq_or_lt with h3 | h3
    · subst h3
      simp [hDd, hQd]
    · have hL := len_pos h3
      have h4 := mid_sq (c := c) (m := M) (x := psum g) (fun x y hxy _ => by
        have h5 := hbase hxy
        have h6 := len_pos hxy
        have h7 : 0 ≤ (δ*√δ)^2 * ((y:ℝ) - x)^3 / 12 := by positivity
        rw [baseCost] at h5; linarith) hqj.1 hip.2.1 h3
      rw [← hQd] at h4
      constructor
      · rw [div_le_iff₀ hL] at h4
        calc D^2 = δ*(psum g q - psum g p)^2 := by rw [hDd, mul_pow, hsq]
          _ ≤ δ*(Q*((q:ℝ)-p)) := by gcongr
          _ = _ := by ring
      · exact le_trans (by positivity) h4
  -- the heights of the lifted path
  have gi : psum g' i = psum g i := by rw [hg', psum_lift, hat_left hi hAB]; ring
  have gj : psum g' j = psum g j := by rw [hg', psum_lift, hat_right (by omega) hAB]; ring
  have gy : √δ * psum g' y = √δ * psum g y + h := by
    rw [hg', psum_lift, hat_mid hw hy (by omega)]; field_simp
  have gz : √δ * psum g' z = √δ * psum g z + h := by
    rw [hg', psum_lift, hat_mid hw (by omega) hz]; field_simp
  have key := new_core (L₁ := δ*((p:ℝ)-i)) (L₂ := δ*((j:ℝ)-q)) (a := δ*((p:ℝ)-y))
    (c := δ*((z:ℝ)-q)) (d := δ*((q:ℝ)-p)) (s := s) (s' := s') (D := D) (Q := Q) hρ hρ1 hβ hY hR
    h1 h2 ha hc (mul_nonneg hδ.le (sub_nonneg.2 (Nat.cast_le.2 hpq))) hd (by linarith) hsY hsY'
    (by rw [hDd, abs_mul, abs_of_pos hs0]; exact hD) hQ.1 hQ.2 hr1 hr2
  -- the bins with real lengths
  have n1 : baseCost (δ*√δ) g' i y = (δ*((p:ℝ)-i) - δ*((p:ℝ)-y))^3/12 +
      (s*(δ*((p:ℝ)-i) - δ*((p:ℝ)-y)) + r₁)^2/(δ*((p:ℝ)-i) - δ*((p:ℝ)-y)) := by
    rw [base_real hδ _ hiy]
    have k1 : δ*((p:ℝ)-i) - δ*((p:ℝ)-y) = δ*((y:ℝ)-i) := by ring
    have k2 : √δ*(psum g' y - psum g' i) = s*(δ*((y:ℝ)-i)) + r₁ := by
      rw [mul_sub, gy, gi, hr1d]
      linear_combination √δ*ei + s*((y:ℝ)-i)*hsq
    rw [k1, k2]
  have n2 : baseCost (δ*√δ) g' y z = (δ*((p:ℝ)-y) + δ*((z:ℝ)-q) + δ*((q:ℝ)-p))^3/12 +
      (s*(δ*((p:ℝ)-y)) + D + s'*(δ*((z:ℝ)-q)) + (r₂-r₁))^2/
        (δ*((p:ℝ)-y) + δ*((z:ℝ)-q) + δ*((q:ℝ)-p)) := by
    rw [base_real hδ _ hyz]
    have k1 : δ*((p:ℝ)-y) + δ*((z:ℝ)-q) + δ*((q:ℝ)-p) = δ*((z:ℝ)-y) := by ring
    have k2 : √δ*(psum g' z - psum g' y) = s*(δ*((p:ℝ)-y)) + D + s'*(δ*((z:ℝ)-q)) + (r₂-r₁) := by
      rw [mul_sub, gy, gz, hr1d, hr2d, hDd]
      linear_combination (s*((p:ℝ)-y) + s'*((z:ℝ)-q))*hsq
    rw [k1, k2]
  have n3 : baseCost (δ*√δ) g' z j = (δ*((j:ℝ)-q) - δ*((z:ℝ)-q))^3/12 +
      (s'*(δ*((j:ℝ)-q) - δ*((z:ℝ)-q)) - r₂)^2/(δ*((j:ℝ)-q) - δ*((z:ℝ)-q)) := by
    rw [base_real hδ _ hzj]
    have k1 : δ*((j:ℝ)-q) - δ*((z:ℝ)-q) = δ*((j:ℝ)-z) := by ring
    have k2 : √δ*(psum g' j - psum g' z) = s'*(δ*((j:ℝ)-z)) - r₂ := by
      rw [mul_sub, gz, gj, hr2d]
      linear_combination √δ*ej + s'*((j:ℝ)-z)*hsq
    rw [k1, k2]
  have o0 (L v : ℝ) (hL : 0 < L) : (√δ*(L*(v*√δ)))^2/(δ*L) = v^2*(δ*L) := by
    have : (√δ*(L*(v*√δ)))^2 = v^2*(δ*L)*(δ*L) := by
      calc _ = v^2*L^2*(√δ^2)^2 := by ring
        _ = _ := by rw [hsq]; ring
    rw [this, mul_div_assoc, div_self (by positivity), mul_one]
  have o1 : (δ*((p:ℝ)-i))^3/12 + s^2*(δ*((p:ℝ)-i)) = baseCost (δ*√δ) g i p := by
    rw [base_real hδ _ hip.2.2.1, ei, o0 _ _ hL1]
  have o2 : (δ*((j:ℝ)-q))^3/12 + s'^2*(δ*((j:ℝ)-q)) = baseCost (δ*√δ) g q j := by
    rw [base_real hδ _ hqj.2.2.1, ej, o0 _ _ hL2]
  rw [← n1, ← n2, ← n3, o1, o2] at key
  -- penalties
  have hqp0 : 0 ≤ δ*((q:ℝ)-p) := mul_nonneg hδ.le (sub_nonneg.2 (Nat.cast_le.2 hpq))
  have ezy : δ*((z:ℝ)-y) = δ*((p:ℝ)-y) + δ*((z:ℝ)-q) + δ*((q:ℝ)-p) := by ring
  have eyi : δ*((y:ℝ)-i) = δ*((p:ℝ)-i) - δ*((p:ℝ)-y) := by ring
  have ejz : δ*((j:ℝ)-z) = δ*((j:ℝ)-q) - δ*((z:ℝ)-q) := by ring
  have hpen {x y : ℕ} (hxy : x < y) (hl : β ≤ δ*((y:ℝ)-x)) : e/((y:ℝ)-x) ≤ δ/β := by
    have := len_pos hxy
    rw [div_le_div_iff₀ this hβ]
    calc e*β ≤ 1*(δ*((y:ℝ)-x)) := by gcongr
      _ = _ := by ring
  have p1 := hpen hiy (by linarith)
  have p2 := hpen hyz (by linarith)
  have p3 := hpen hzj (by linarith)
  -- taxes
  have htax {x y : ℕ} (hxy : x < y) : √e*(δ*√δ)*((y:ℝ)-x)*(flagF g' x + flagF g' y) ≤
      2*√δ*(δ*((y:ℝ)-x)) := by
    have k1 := flagF_le_one g' x
    have k2 := flagF_le_one g' y
    have k3 : √e ≤ 1 := Real.sqrt_le_one.2 he1
    have k4 := len_pos hxy
    have k5 := flagF_nonneg g' x
    have k6 := flagF_nonneg g' y
    calc _ ≤ 1*(δ*√δ)*((y:ℝ)-x)*(1+1) := by gcongr
      _ = _ := by ring
  have t1 := htax hiy
  have t2 := htax hyz
  have t3 := htax hzj
  have t4 : 2*√δ*(δ*((j:ℝ)-i)) ≤ 2*√δ*Λ := by gcongr
  have u1 := hbase hip.2.2.1
  have v1 : c' i y = baseCost (δ*√δ) g' i y + e/((y:ℝ)-i) +
      √e*(δ*√δ)*((y:ℝ)-i)*(flagF g' i + flagF g' y) := by
    rw [hc', finCost, hb.2 y hye, add_zero]
  have v2 : c' y z = baseCost (δ*√δ) g' y z + e/((z:ℝ)-y) +
      √e*(δ*√δ)*((z:ℝ)-y)*(flagF g' y + flagF g' z) := by
    rw [hc', finCost, hb.2 z hze, add_zero]
  have v3 : c' z j = baseCost (δ*√δ) g' z j + e/((j:ℝ)-z) +
      √e*(δ*√δ)*((j:ℝ)-z)*(flagF g' z + flagF g' j) + b j := by rw [hc', finCost]
  have u3 : baseCost (δ*√δ) g q j + b j ≤ c q j := by
    have k1 := flagF_nonneg g q
    have k2 := flagF_nonneg g j
    have : 0 ≤ e/((j:ℝ)-q) + √e*(δ*√δ)*((j:ℝ)-q)*(flagF g q + flagF g j) := by positivity
    rw [hcd]; unfold finCost; linarith
  have e3 : 3*δ/β = δ/β + δ/β + δ/β := by ring
  have e4 : 2*√δ*(δ*((y:ℝ)-i)) + 2*√δ*(δ*((z:ℝ)-y)) + 2*√δ*(δ*((j:ℝ)-z)) =
    2*√δ*(δ*((j:ℝ)-i)) := by ring
  linarith

end OracleCount.PhiFinite
