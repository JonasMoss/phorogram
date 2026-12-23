module

public import SharpCount.LocalBins

/-! # Pinning

Lemma 11 of the note, in the form that the rigidity proof needs. If the path is flat around c, then
a chain can be cut at c: the least total of cost plus η times tube mass from s to m is at least the
sum of the two parts minus 6γ + 8|η|/a. The proof compares, on each side of c, the old bins with one
bin (when it is short) or with two bins of nearly equal length. -/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- The flatness condition at c, for the mesh point x. -/
def Flat (δ : ℝ) (W : ℕ → ℝ) (γ : ℝ) (c x : ℕ) : Prop :=
  (|(x:ℝ) - c| * δ ≤ 2 → |W x - W c| ≤ γ) ∧
    (2 ≤ |(x:ℝ) - c| * δ → |W x - W c| ≤ (|(x:ℝ) - c| * δ)^2/32)

/-- Two bins of nearly equal length are cheap. u and v are the values at the far end and in the
middle, relative to the value at c. -/
theorem two_bins {u v α β h γ : ℝ} (hh : 2 ≤ h) (hγ1 : γ ≤ 1/64)
    (hs : α + β = h) (h1 : |α - β| ≤ 1/64) (hu : |u| ≤ h^2/32) (hv : |v| ≤ max γ (β^2/32)) :
    (u-v)^2/α + α^3/12 + (v^2/β + β^3/12) ≤ 3/100*h^3 := by
  rw [abs_le] at h1
  have hα : 49/100*h ≤ α := by linarith
  have hβ : 49/100*h ≤ β := by linarith
  have hβ' : β ≤ 51/100*h := by linarith
  have h0 : 0 < h := by linarith
  have hv1 : |v| ≤ h^2/118 := by
    refine hv.trans (max_le ?_ ?_)
    · nlinarith
    · have hβ0 : 0 ≤ β := by linarith
      have : β^2 ≤ (51/100*h)^2 := by gcongr
      nlinarith
  have hu2 : (u-v)^2 ≤ (h^2/25)^2 := by
    rw [← sq_abs]
    gcongr
    refine (abs_sub u v).trans ?_
    nlinarith
  have hv2 : v^2 ≤ (h^2/118)^2 := by rw [← sq_abs]; gcongr
  have a1 : (u-v)^2/α ≤ 1/300*h^3 := by
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ (h^2/25)^2 := hu2
      _ ≤ 1/300*h^3*(49/100*h) := by nlinarith [pow_pos h0 4]
      _ ≤ _ := by gcongr
  have a2 : v^2/β ≤ 1/6000*h^3 := by
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ (h^2/118)^2 := hv2
      _ ≤ 1/6000*h^3*(49/100*h) := by nlinarith [pow_pos h0 4]
      _ ≤ _ := by gcongr
  have a3 : α^3 + β^3 ≤ 26/100*h^3 := by
    have e : α^3 + β^3 = h^3/4 + 3/4*h*(α-β)^2 := by rw [← hs]; ring
    have : (α-β)^2 ≤ 1/4096 := by nlinarith
    have h2 : 4 ≤ h^2 := by nlinarith
    have h3 : 3/4*h*(α-β)^2 ≤ 3/4*h*(1/4096) := by gcongr
    have h4 : h*4 ≤ h*h^2 := by gcongr
    rw [e]; nlinarith
  linarith [pow_pos h0 3]

/-- The real inequality for one side. `U` is the cost of the new bins, h the distance to the far
knot, g the guard and κ = |η|/a. -/
theorem side_compare {h g γ κ U : ℝ} (hg : 0 < g) (hgh : g ≤ h) (hgγ : g ≤ γ) (hγ : γ ≤ 1/64)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1/10) (h1 : h ≤ 2 → U ≤ 2*γ + h^3/12) (h2 : 2 ≤ h → U ≤ 3/100*h^3) :
    U + κ*h ≤ (h-g)^3/12 - κ*h + (3*γ + 4*κ) := by
  rcases le_total h 2 with h3 | h3
  · have h4 := h1 h3
    have h5 : h^3 - (h-g)^3 ≤ 12*γ := by
      have : h^3 - (h-g)^3 = 3*h^2*g - 3*h*g^2 + g^3 := by ring
      have h6 : h^2 ≤ 4 := by nlinarith
      have h7 : 3*h^2*g ≤ 3*4*γ := by gcongr
      nlinarith [mul_nonneg (sq_nonneg g) (sub_nonneg.2 hgh), mul_pos hg hg]
    nlinarith
  · have h4 := h2 h3
    have h5 : (99/100*h)^3 ≤ (h-g)^3 := by gcongr; linarith
    have h6 : h*4 ≤ h*h^2 := by gcongr; nlinarith
    have h7 : κ*h ≤ 1/10*h := by gcongr
    have h8 : (99/100*h)^3 = 970299/1000000*h^3 := by ring
    nlinarith

section
variable {δ γ a η : ℝ} {W : ℕ → ℝ} {c p q s m G : ℕ}

theorem mid_diff (hδ : 0 < δ) (i j : ℕ) :
    |wid δ i ((i+j)/2) - wid δ ((i+j)/2) j| ≤ δ := by
  have k3 : (2*((i+j)/2 : ℕ) : ℝ) ≤ i + j := by exact_mod_cast (by omega)
  have k4 : (i + j : ℝ) ≤ 2*((i+j)/2 : ℕ)+1 := by exact_mod_cast (by omega)
  have e : wid δ i ((i+j)/2) - wid δ ((i+j)/2) j = (2*((i+j)/2 : ℕ) - (i+j))*δ := by
    unfold wid; ring
  rw [e, abs_mul, abs_of_pos hδ]
  exact mul_le_of_le_one_left hδ.le (abs_le.2 ⟨by linarith, by linarith⟩)

theorem flat_mid (hx : Flat δ W γ c p) : |W p - W c| ≤ max γ ((|(p:ℝ) - c| * δ)^2/32) := by
  rcases le_total (|(p:ℝ) - c| * δ) 2 with h | h
  · exact (hx.1 h).trans (le_max_left _ _)
  · exact (hx.2 h).trans (le_max_right _ _)

/-- Cheap bins from p to a flat point c. -/
theorem left_cost (hδ : 0 < δ) (hδ1 : δ ≤ 1/64) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (h : p < c)
    (hh : γ/2 ≤ wid δ p c) (hf : ∀ x, p ≤ x → x ≤ c → Flat δ W γ c x) :
    (wid δ p c ≤ 2 → best (cst δ W) p c ≤ 2*γ + wid δ p c ^ 3/12) ∧
      (2 ≤ wid δ p c → best (cst δ W) p c ≤ 3/100*wid δ p c ^ 3) := by
  have key (x : ℕ) (hx : x ≤ c) : |(x:ℝ) - c| * δ = wid δ x c := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hx))]; rfl
  have hw := wid_pos hδ h
  have hp := hf p le_rfl h.le
  constructor <;> intro h2
  · have h3 := hp.1 (by rwa [key p h.le])
    have h4 := best_le_step (cst δ W) h
    rw [stepOf_cst hδ h] at h4
    have h5 : (W c - W p)^2 ≤ γ^2 := by rw [← sq_abs, abs_sub_comm]; gcongr
    have h6 : (W c - W p)^2/wid δ p c ≤ 2*γ := by
      rw [div_le_iff₀ hw]; nlinarith
    linarith
  · have hc : p + 2 ≤ c := by
      by_contra hc
      have : c = p+1 := by omega
      rw [this, wid_succ] at h2
      linarith
    have k1 : p < (p+c)/2 := by omega
    have k2 : (p+c)/2 < c := by omega
    have hd := mid_diff hδ p c
    set k := (p+c)/2
    have h3 := hp.2 (by rwa [key p h.le])
    have h4 := flat_mid (hf k k1.le k2.le)
    rw [key _ h.le] at h3
    rw [key _ k2.le] at h4
    have h5 := two_bins h2 hγ1 (wid_add δ p k c) (hd.trans hδ1) h3 h4
    have h6 := (best_add (cst δ W) k1.le k2.le).trans
      (add_le_add (best_le_step _ k1) (best_le_step _ k2))
    rw [stepOf_cst hδ k1, stepOf_cst hδ k2] at h6
    have e1 : (W k - W p)^2 = (W p - W c - (W k - W c))^2 := by ring
    have e2 : (W c - W k)^2 = (W k - W c)^2 := by ring
    rw [e1, e2] at h6
    exact h6.trans h5

/-- The mirror image of `left_cost`. -/
theorem right_cost (hδ : 0 < δ) (hδ1 : δ ≤ 1/64) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (h : c < q)
    (hh : γ/2 ≤ wid δ c q) (hf : ∀ x, c ≤ x → x ≤ q → Flat δ W γ c x) :
    (wid δ c q ≤ 2 → best (cst δ W) c q ≤ 2*γ + wid δ c q ^ 3/12) ∧
      (2 ≤ wid δ c q → best (cst δ W) c q ≤ 3/100*wid δ c q ^ 3) := by
  have key (x : ℕ) (hx : c ≤ x) : |(x:ℝ) - c| * δ = wid δ c x := by
    rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hx))]; rfl
  have hw := wid_pos hδ h
  have hp := hf q h.le le_rfl
  constructor <;> intro h2
  · have h3 := hp.1 (by rwa [key q h.le])
    have h4 := best_le_step (cst δ W) h
    rw [stepOf_cst hδ h] at h4
    have h5 : (W q - W c)^2 ≤ γ^2 := by rw [← sq_abs]; gcongr
    have h6 : (W q - W c)^2/wid δ c q ≤ 2*γ := by
      rw [div_le_iff₀ hw]; nlinarith
    linarith
  · have hc : c + 2 ≤ q := by
      by_contra hc
      have : q = c+1 := by omega
      rw [this, wid_succ] at h2
      linarith
    have k1 : c < (c+q)/2 := by omega
    have k2 : (c+q)/2 < q := by omega
    have hd := mid_diff hδ c q
    set k := (c+q)/2
    have h3 := hp.2 (by rwa [key q h.le])
    have h4 := flat_mid (hf k k1.le k2.le)
    rw [key _ h.le] at h3
    rw [key _ k1.le] at h4
    rw [abs_sub_comm] at hd
    have h5 := two_bins h2 hγ1 ((add_comm _ _).trans (wid_add δ c k q)) (hd.trans hδ1) h3 h4
    have h6 := (best_add (cst δ W) k1.le k2.le).trans
      (add_le_add (best_le_step _ k1) (best_le_step _ k2))
    rw [stepOf_cst hδ k1, stepOf_cst hδ k2] at h6
    have e1 : (W q - W k)^2 = (W q - W c - (W k - W c))^2 := by ring
    rw [e1] at h6
    linarith

/-- The bias of the old bins on both sides of the guard. -/
theorem old_cost (hδ : 0 < δ) {π : Finset ℕ} (hs : s ∈ π) (hm : m ∈ π) (hG : 0 < G)
    (h1 : s + G ≤ c) (h2 : c + G ≤ m) :
    (wid δ (lo π (c-G)) c - G*δ)^3/12 + (wid δ c (hi π (c+G-1)) - G*δ)^3/12 ≤
      tot (cst δ W) π (lo π (c-G)) (hi π (c+G-1)) := by
  set p := lo π (c-G)
  set q := hi π (c+G-1)
  have a1 : p ≤ c-G := lo_le π _
  have a2 : c+G-1 < q := lt_hi hm (by omega)
  have a3 : q ≤ m := hi_le hm (by omega)
  have a4 : s ≤ p := le_lo hs (by omega)
  have aux {i j : ℕ} (hij : i ≤ j) (h : ∀ x, i ≤ x → x < j → wid δ i j ≤ wid δ (lo π x) (hi π x)) :
      wid δ i j ^ 3/12 ≤ tot (cst δ W) π i j := by
    have h0 := wid_nonneg hδ hij
    have e : wid δ i j ^ 3/12 = ∑ _x ∈ Finset.Ico i j, δ * (wid δ i j ^ 2/12) := by
      rw [sum_const_cells hij]; ring
    rw [e, tot_cst]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    have h3 := h x hx.1 hx.2
    have h4 : wid δ i j ^ 2 ≤ wid δ (lo π x) (hi π x) ^ 2 := by gcongr
    gcongr
    linarith [sq_nonneg (Slp δ W π x)]
  have e1 : wid δ p c - G*δ = wid δ p (c-G) := by
    unfold wid; rw [Nat.cast_sub (by omega)]; ring
  have e2 : wid δ c q - G*δ = wid δ (c+G) q := by unfold wid; push_cast; ring
  have hp := lo_mem hs (show s ≤ c-G by omega)
  have b1 := aux (i := p) (j := c-G) a1 fun x hx hx' => by
    refine wid_le hδ (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact absurd (le_lo (lo_mem hp hx) ((lo_le π x).trans hx'.le)) (not_le.2 h)
    · have h3 := lt_hi hm (show x < m by omega)
      have h4 := le_lo (hi_mem hm (show x < m by omega)) h.le
      omega
  have b2 := aux (i := c+G) (j := q) (by omega) fun x hx hx' => by
    refine wid_le hδ (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · have h4 := hi_le (lo_mem hs (show s ≤ x by omega)) (show c+G-1 < lo π x by omega)
      have := lo_le π x
      omega
    · have h3 := lt_hi hm (show x < m by omega)
      have h4 := hi_le (hi_mem hm (show x < m by omega)) (show c+G-1 < hi π x by omega)
      exact absurd h4 (not_le.2 h)
  rw [e1, e2, tot_add _ π (show p ≤ c-G from a1) (show c-G ≤ q by omega),
    tot_add _ π (show c-G ≤ c+G by omega) (show c+G ≤ q by omega)]
  linarith [tot_cst_nonneg (W := W) hδ π (c-G) (c+G)]

/-- **Pinning** (Lemma 11): a flat point c cuts the chain up to a small error. -/
theorem pin_cut (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1/64) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hη : |η|/a ≤ 1/10) (h1 : s + G ≤ c) (h2 : c + G ≤ m)
    (hf : ∀ x, s ≤ x → x ≤ m → Flat δ W γ c x) :
    best (til a δ η W) s c + best (til a δ η W) c m ≤
      best (til a δ η W) s m + (6*γ + 8*(|η|/a)) := by
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  have hGδ : 0 < G*δ := by positivity
  obtain ⟨π, hs, hm, he⟩ := exists_best (til a δ η W) (show s ≤ m by omega)
  have hp := lo_mem hs (show s ≤ c-G by omega)
  have hq := hi_mem hm (show c+G-1 < m by omega)
  have a1 := lo_le π (c-G)
  have a2 := lt_hi hm (show c+G-1 < m by omega)
  have a3 := hi_le hm (show c+G-1 < m by omega)
  have a4 := le_lo hs (show s ≤ c-G by omega)
  have ho := old_cost (W := W) hδ hs hm hG0 h1 h2
  set p := lo π (c-G)
  set q := hi π (c+G-1)
  have g1 : G*δ ≤ wid δ p c := by
    unfold wid; gcongr
    have : ((p+G : ℕ):ℝ) ≤ c := Nat.cast_le.2 (by omega)
    push_cast at this; linarith
  have g2 : G*δ ≤ wid δ c q := by
    unfold wid; gcongr
    have : ((c+G : ℕ):ℝ) ≤ q := Nat.cast_le.2 (by omega)
    push_cast at this; linarith
  have u1 := left_cost hδ hδ1 hγ hγ1 (show p < c by omega) (hG.trans g1)
    fun x hx hx' => hf x (by omega) (by omega)
  have u2 := right_cost hδ hδ1 hγ hγ1 (show c < q by omega) (hG.trans g2)
    fun x hx hx' => hf x (by omega) (by omega)
  have hκ : 0 ≤ |η|/a := by positivity
  have v1 := side_compare hGδ g1 hG1 hγ1 hκ hη u1.1 u1.2
  have v2 := side_compare hGδ g2 hG1 hγ1 hκ hη u2.1 u2.2
  have w1 := (abs_le.1 (best_til_near ha hδ η W (show p ≤ c by omega))).2
  have w2 := (abs_le.1 (best_til_near ha hδ η W (show c ≤ q by omega))).2
  have x1 := best_le_tot (G := til a δ η W) hs hp a4
  have x2 := best_le_tot (G := til a δ η W) hq hm a3
  have y1 := best_add (til a δ η W) a4 (show p ≤ c by omega)
  have y2 := best_add (til a δ η W) (show c ≤ q by omega) a3
  have z1 := tot_add (til a δ η W) π a4 (show p ≤ m by omega)
  have z2 := tot_add (til a δ η W) π (show p ≤ q by omega) a3
  have z3 : tot (til a δ η W) π p q = tot (cst δ W) π p q + η * tot (tub a δ W) π p q :=
    tot_tilt _ _ _ _ _ _
  have z4 : -(|η| * (wid δ p q/a)) ≤ η * tot (tub a δ W) π p q := by
    refine (abs_le.1 ?_).1
    rw [abs_mul, abs_of_nonneg (tot_tub_nonneg ha hδ π p q)]
    exact mul_le_mul_of_nonneg_left (tot_tub_le ha hδ π (by omega)) (abs_nonneg _)
  have e (t : ℝ) : |η| * (t/a) = |η|/a * t := by ring
  rw [e] at w1 w2 z4
  rw [← wid_add δ p c q, mul_add] at z4
  linarith

/-- Pinning for the second difference in η. -/
theorem pin_gap (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1/64) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hη0 : 0 ≤ η) (hη : η/a ≤ 1/10) (h1 : s + G ≤ c)
    (h2 : c + G ≤ m) (hf : ∀ x, s ≤ x → x ≤ m → Flat δ W γ c x) :
    gapOf (cst δ W) (tub a δ W) η s m ≤ gapOf (cst δ W) (tub a δ W) η s c +
      gapOf (cst δ W) (tub a δ W) η c m + (12*γ + 16*(η/a)) := by
  have b1 := pin_cut (η := η) ha hδ hδ1 hγ hγ1 hG hG1 (by rwa [abs_of_nonneg hη0]) h1 h2 hf
  have b2 := pin_cut (η := -η) ha hδ hδ1 hγ hγ1 hG hG1 (by rwa [abs_neg, abs_of_nonneg hη0])
    h1 h2 hf
  have b3 := best_add (cst δ W) (show s ≤ c by omega) (show c ≤ m by omega)
  rw [abs_of_nonneg hη0] at b1
  rw [abs_neg, abs_of_nonneg hη0] at b2
  unfold til at b1 b2
  unfold gapOf
  linarith

end

end OracleCount.SharpCount.Mesh
