module

public import Information.SharpLowFine
import Mathlib.Tactic

@[expose] public section

/-! # The two block bounds -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n p : ℕ} {B : Bins} {a b f₀ t₀ σ m : ℝ}
  {β : ℝ → ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem bias1_pb : bias1 β n B a b = ∑ e ∈ B, pb β n a b e := rfl

/-- Without a window statistic: each bin loses at most order θ f₀². -/
theorem block_crude (h : Loc μ β n m f₀ t₀ σ a b) (hb : PartitionOn (fun _ => True) B) {θ : ℝ}
    (hθ : 0 < θ) (hθF : 25/4*θ*f₀ ≤ 1) :
    ∫ w, exp (-(θ*bl μ β n B a b w)) ∂poissonSample μ n ≤
      exp (-(θ*(f₀*(m*(b-a)/t₀*(3/2 - 10*σ - 20*(θ*f₀)) - 4)))) := by
  have hf := h.f0
  have hs := h.s0
  have hs1 := h.s1
  have hF : (1+σ)*f₀ ≤ 5/4*f₀ := by gcongr; linarith
  let u (e : ℝ × ℝ) : ℝ := if e ∈ shB m t₀ a b B then m*(e.2-e.1)/t₀*(3/2)*f₀ else
    dn μ e - 5/2*θ*(5/4*f₀)^2
  have hins : ins B a b ⊆ B := Finset.filter_subset _ _
  have key : ∫ w, exp (-(θ*qn μ n (ins B a b) w)) ∂poissonSample μ n ≤
      exp (-(θ*∑ e ∈ ins B a b, u e)) := by
    have h' := nz_prod (μ := μ) (n := n) (fun e : ↥(ins B a b) => e.val)
      (fun i j hij => part_dsj hb hins i i.2 j j.2 (fun h => hij (Subtype.ext h)))
      (φ := fun e x => exp (-(θ*x))) (fun e => by fun_prop)
    have e1 (w : Batch) : exp (-(θ*qn μ n (ins B a b) w)) =
        ∏ e : ↥(ins B a b), exp (-(θ*nz μ n e.val w)) := by
      rw [← Real.exp_sum, qn, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_coe_sort (ins B a b) (fun e => -(θ*nz μ n e w))]
    simp only [e1]
    rw [h']
    refine (Finset.prod_le_prod₀ (g := fun e : ↥(ins B a b) => exp (-(θ*u e.val)))
      (fun e _ => integral_nonneg fun w => (exp_pos _).le) fun (e : ↥(ins B a b)) _ => ?_).trans_eq ?_
    · obtain ⟨he,hin⟩ := Finset.mem_filter.mp e.2
      have hl := (hb.proper _ he).2.1
      have hd := h.dn_bd hin hl
      by_cases hsh : m*(e.val.2-e.val.1)/t₀ < 1/5
      · have : u e = m*(e.val.2-e.val.1)/t₀*(3/2)*f₀ := ite_eq_left (mem_sh.mpr ⟨he,hin,hsh⟩)
        rw [this]
        obtain ⟨a1,a2⟩ := h.short hin hl hsh.le (c := 3/2) (by norm_num) (by norm_num)
        refine short_laplace h.n0 hl hθ.le ?_ a1 a2
        calc 5*θ*dn μ e.val ≤ 5*θ*(5/4*f₀) := by gcongr; exact hd.2.trans hF
          _ = 25/4*θ*f₀ := by ring
          _ ≤ 1 := hθF
      · have : u e = dn μ e.val - 5/2*θ*(5/4*f₀)^2 :=
          ite_eq_right fun hh => hsh (mem_sh.mp hh).2.2
        rw [this]
        have r := h.reg hF hin hl (not_lt.mp hsh)
        obtain ⟨i1,i2,m1,-⟩ := nz_moments (μ := μ) h.n0 hl
        refine (laplace_lower i1 i2 (nz_nonneg hl) hθ.le (r.two h.n0)).trans_eq ?_
        rw [m1]; ring_nf
    · rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_coe_sort (ins B a b) (fun e => -(θ*u e))]
  have hu : ∑ e ∈ ins B a b, u e = ∑ e ∈ shB m t₀ a b B, m*(e.2-e.1)/t₀*(3/2)*f₀ +
      ∑ e ∈ gdB m t₀ a b B, (dn μ e - 5/2*θ*(5/4*f₀)^2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (ins B a b) (fun e => m*(e.2-e.1)/t₀ < 1/5)]
    congr 1
    · exact Finset.sum_congr rfl fun e he => ite_eq_left he
    · exact Finset.sum_congr rfl fun e he => ite_eq_right fun hh =>
        (Finset.mem_filter.mp he).2 (mem_sh.mp hh).2.2
  have hcost := h.sum_cost hb (c := max 0 (3/2-10*σ-20*(θ*f₀))) (z := 0)
    (G := fun e => dn μ e - 5/2*θ*(5/4*f₀)^2) (w := 0) (c₁ := 3/2) le_rfl le_rfl
    (fun x hx => by
      have hθf : 0 ≤ θ*f₀*x := by positivity
      have hσx : 0 ≤ σ*x := by positivity
      rcases max_cases 0 (3/2-10*σ-20*(θ*f₀)) with ⟨h1,-⟩ | ⟨h1,-⟩ <;> rw [h1]
      · nlinarith [mul_le_mul_of_nonneg_right hs1 hx, mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]
      · nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)])
    (by
      have : 0 ≤ θ*f₀ := by positivity
      rcases max_cases 0 (3/2-10*σ-20*(θ*f₀)) with ⟨h1,-⟩ | ⟨h1,-⟩ <;> rw [h1] <;> linarith)
    (fun e he hin hx => by
      have hd := (h.dn_bd hin (hb.proper e he).2.1).1
      set x := m*(e.2-e.1)/t₀
      have hx0 : 0 ≤ x := by linarith
      have hθf : 0 ≤ θ*f₀ := by positivity
      have h1 : 1+x^3/2 ≥ 3/2*x := by nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]
      have h2 : 5/2*θ*(5/4*f₀)^2 = f₀*(125/32*(θ*f₀)) := by ring
      have h3 : θ*f₀*(1/5) ≤ θ*f₀*x := by gcongr
      have h4 : σ*(1/5) ≤ σ*x := by gcongr
      have h5 : x*max 0 (3/2-10*σ-20*(θ*f₀)) ≤ (1-σ) - 125/32*(θ*f₀) + (x^3/2-σ*x) := by
        rcases max_cases 0 (3/2-10*σ-20*(θ*f₀)) with ⟨h1',-⟩ | ⟨h1',-⟩ <;> rw [h1']
        · have : θ*f₀ ≤ 4/25 := by linarith
          have := mul_le_mul_of_nonneg_right hs1 hx0
          nlinarith [mul_nonneg (sq_nonneg (x-0.41)) (show 0 ≤ x+0.82 by linarith)]
        · nlinarith
      have := mul_le_mul_of_nonneg_left h5 hf.le
      simp only [zero_mul, sub_zero]
      linarith)
  have hfin : f₀*(m*(b-a)/t₀*(3/2 - 10*σ - 20*(θ*f₀)) - 4) ≤ ∑ e ∈ ins B a b, u e + bias1 β n B a b := by
    rw [hu]
    refine le_trans ?_ hcost
    have : 0 ≤ m*(b-a)/t₀ :=
      div_nonneg (mul_nonneg h.m0.le (sub_pos.mpr h.ab).le) h.t0.le
    have := mul_le_mul_of_nonneg_left (le_max_right 0 (3/2-10*σ-20*(θ*f₀))) this
    refine mul_le_mul_of_nonneg_left ?_ hf.le
    linarith
  have e2 (w : Batch) : exp (-(θ*bl μ β n B a b w)) =
      exp (-(θ*bias1 β n B a b))*exp (-(θ*qn μ n (ins B a b) w)) := by
    rw [bl, ← exp_add]; ring_nf
  simp only [e2]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left key (exp_pos _).le).trans ?_
  rw [← exp_add]
  have := mul_le_mul_of_nonneg_left hfin hθ.le
  exact exp_le_exp.mpr (by linarith)

/-- Remainder terms of higher order. -/
def rm (f₀ θ Θ η s₀ M X : ℝ) : ℝ :=
  Θ/2*((1+1/η)*(X*(momC*(5/4*f₀)^4/M^2))) + 48/θ*(Θ/s₀)^3*exp (20*s₀^2*(5/4*f₀)^2*(6*X))

/-- With the average over the shifted grids of capped window noise. -/
theorem block_fine (h : Loc μ β n m f₀ t₀ σ a b) (hp : 0 < p) {θ θ₁ η δ s₀ M : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < θ₁) (hθF : 25/4*θ₁*f₀ ≤ 1) (hη : 0 < η) (hM : 0 < M) (hs₀ : 0 < s₀)
    (hsM : 2*s₀*M ≤ 1) (hΘs : θ*(θ₁/(θ₁-θ)) ≤ s₀/2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/4) {φ X : ℝ}
    (hφe : φ = θ*(θ₁/(θ₁-θ))*(1+η)*f₀) (hφ1 : φ ≤ 1/4) (hφδ : φ ≤ δ^2) (hX : X = m*(b-a)/t₀) :
    ∃ g : Batch → ℝ, Measurable[countField (Ico a b)] g ∧ (∀ w, 0 ≤ g w ∧ g w ≤ X*M) ∧
      ∀ B : Bins, PartitionOn (fun _ => True) B →
        ∫ w, exp (-(θ*(bl μ β n B a b w - g w))) ∂poissonSample μ n ≤
          exp (-(θ*(f₀*(X*(3/2+φ/3-(10*σ+φ*(20*δ+30*(1/p)))) - 4 - 24*φ) -
            φ*f₀*(1+σ)^2*(X*(2/3+1/p)) - φ*σ*f₀*X^2/2 - rm f₀ θ (θ*(θ₁/(θ₁-θ))) η s₀ M X -
            ∫ w, g w ∂poissonSample μ n))) := by
  have hf := h.f0
  have ht := h.t0
  have hm := h.m0
  have hs := h.s0
  have hs1 := h.s1
  have hn : (0:ℝ) < n := by exact_mod_cast h.n0
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hba := sub_pos.mpr h.ab
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hd0 : 0 < θ₁-θ := sub_pos.mpr hθ₁
  have hθ₁0 := hθ.trans hθ₁
  set Θ := θ*(θ₁/(θ₁-θ))
  have hΘ : 0 < Θ := by positivity
  have hφ0 : 0 < φ := by rw [hφe]; positivity
  have hF : (1+σ)*f₀ ≤ 5/4*f₀ := by gcongr; linarith
  let w := t₀/m
  have hw : 0 < w := by positivity
  have hmw : m*w = t₀ := by unfold w; field_simp
  let κ := ⌊X⌋₊-1
  have hκX : (κ:ℝ) ≤ X := le_trans (by exact_mod_cast Nat.sub_le _ _) (Nat.floor_le hX0)
  have hκ2 : X - 2 ≤ κ := by
    have h1 := Nat.lt_floor_add_one X
    have h2 : (⌊X⌋₊:ℝ) ≤ κ+1 := by
      have : ⌊X⌋₊ ≤ κ+1 := by omega
      exact_mod_cast this
    linarith
  have hXw : X*w = b-a := by rw [hX]; unfold w; field_simp
  let W (φ : Fin p) (k : Fin κ) : ℝ × ℝ := gwin a w p (φ.val+p*k.val)
  have hWin (φ : Fin p) (k : Fin κ) : a ≤ (W φ k).1 ∧ (W φ k).2 ≤ b := by
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have h1 : ((φ.val+p*k.val+1 : ℕ):ℝ) ≤ (κ*p : ℕ) := by
        have h2 : k.val+1 ≤ κ := k.2
        have h3 : φ.val+1 ≤ p := φ.2
        have h4 : p*(k.val+1) ≤ p*κ := Nat.mul_le_mul_left _ h2
        have : φ.val+p*k.val+1 ≤ κ*p := by rw [mul_comm κ p]; linarith
        exact_mod_cast this
      have h5 : 0 < κ := Fin.pos k
      have h6 : (κ:ℝ)+1 ≤ X := by
        have h7 : κ+1 ≤ ⌊X⌋₊ := by omega
        exact le_trans (by exact_mod_cast h7) (Nat.floor_le hX0)
      have h7 : ((φ.val+p*k.val : ℕ):ℝ)*(w/p) ≤ κ*w := by
        push_cast at h1 ⊢
        calc _ ≤ ((κ:ℝ)*p)*(w/p) := by gcongr; linarith
          _ = κ*w := by field_simp
      have h8 := mul_le_mul_of_nonneg_right h6 hw.le
      change a + ((φ.val+p*k.val : ℕ):ℝ)*(w/p) + w ≤ b
      linarith
  have hWl (φ k) : (W φ k).1 < (W φ k).2 := by
    change a + _ < a + _ + w; linarith
  have hWlen (φ k) : (W φ k).2 - (W φ k).1 = w := gwin_len _ _ _ _
  have hWr (φ k) : Reg μ n (5/4*f₀) (W φ k) := by
    refine h.reg hF (hWin φ k) (hWl φ k) ?_
    rw [hWlen, hmw, div_self ht.ne']; norm_num
  have hWd (φ : Fin p) : Pairwise fun i j => Dsj (W φ i) (W φ j) := by
    intro i j hij
    have key (i j : Fin κ) (hlt : i.val < j.val) : (W φ i).2 ≤ (W φ j).1 := by
      have h1 : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hlt
      change a + ((φ.val+p*i.val : ℕ):ℝ)*(w/p) + w ≤ a + ((φ.val+p*j.val : ℕ):ℝ)*(w/p)
      push_cast
      have e1 (x : ℝ) : ((φ.val:ℝ)+p*x)*(w/p) = φ.val*(w/p) + x*w := by field_simp
      rw [e1, e1]
      nlinarith
    rcases lt_or_gt_of_ne (fun hh => hij (Fin.ext hh)) with hlt | hlt
    · exact Ico_disjoint_Ico.mpr ((min_le_left _ _).trans ((key i j hlt).trans (le_max_right _ _)))
    · exact Ico_disjoint_Ico.mpr ((min_le_right _ _).trans ((key j i hlt).trans (le_max_left _ _)))
  refine ⟨gc μ n M W, ?_, fun x => ⟨(gc_bd hWl hM.le x).1, (gc_bd hWl hM.le x).2.trans (by gcongr)⟩, ?_⟩
  · have hz (φ k) : Measurable[countField (Ico a b)] (nz μ n (W φ k)) :=
      nz_field _ (Ico_subset_Ico (hWin φ k).1 (hWin φ k).2)
    let _ : MeasurableSpace Batch := countField (Ico a b)
    exact (Finset.measurable_sum _ fun φ _ => Finset.measurable_sum _ fun k _ =>
      (hz φ k).min measurable_const).div_const _
  intro B hb
  set Sh := shB m t₀ a b B
  set G := gdB m t₀ a b B
  have hGr : ∀ e ∈ G, Reg μ n (5/4*f₀) e := fun e he => by
    obtain ⟨h1,h2,h3⟩ := mem_gd.mp he
    exact h.reg hF h2 (hb.proper e h1).2.1 h3
  let ζ := σ*f₀^2
  have hζ {l : ℝ} (hl : 0 < l) (h5 : 1/5 ≤ m*l/t₀) : (1+σ)*f₀/(n*l) ≤ ζ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := h.big
    rw [le_div_iff₀ ht] at h5
    have h2 : 10*m ≤ (σ*n*f₀)*(5*(m*l)) := h1.trans (by gcongr; linarith)
    have h3 : 10*m ≤ m*(5*σ*n*f₀*l) := by linarith
    have h4 : 10 ≤ 5*σ*n*f₀*l := by nlinarith
    calc (1+σ)*f₀ ≤ 2*f₀ := by gcongr; linarith
      _ ≤ (σ*n*f₀*l)*f₀ := by gcongr; linarith
      _ = _ := by unfold ζ; ring
  have hv := vq_le (κ := κ) (B := b) h.n0 hp h.flat (by positivity) hw (fun φ k => (hWin φ k).2)
    (G := G) (fun e he => by
      obtain ⟨h1,h2,h3⟩ := mem_gd.mp he
      exact ⟨h2.1,(hb.proper e h1).2.1,h2.2⟩) (part_dsj hb gd_sub) (ζ := ζ)
    (hζ hw (by rw [hmw, div_self ht.ne']; norm_num)) (fun e he => by
      obtain ⟨h1,h2,h3⟩ := mem_gd.mp he
      exact hζ (sub_pos.mpr (hb.proper e h1).2.1) h3)
  change vq μ n G W ≤ _ at hv
  have main := block_laplace (μ := μ) (n := n) (F := 5/4*f₀) h.n0 hp (Sh := Sh) (G := G) (W := W)
    (t := fun e => m*(e.2-e.1)/t₀*(3/2+φ/3)*f₀)
    (fun e he => (hb.proper e (sh_sub he)).2.1)
    (fun e he => (h.dn_bd (mem_sh.mp he).2.1 (hb.proper e (sh_sub he)).2.1).2.trans hF)
    (part_dsj hb sh_sub)
    (fun e he => (h.short (mem_sh.mp he).2.1 (hb.proper e (sh_sub he)).2.1 (mem_sh.mp he).2.2.le
      (by linarith) (by linarith)).1)
    (fun e he => (h.short (mem_sh.mp he).2.1 (hb.proper e (sh_sub he)).2.1 (mem_sh.mp he).2.2.le
      (by linarith) (by linarith)).2)
    hGr (part_dsj hb gd_sub) hWr hWd hM hs₀ hsM hθ hθ₁ (by linarith) hΘs hη hv
  let ε := 10*σ+φ*(20*δ+30*(1/p))
  have hε : 10*σ ≤ ε := le_add_of_nonneg_right (by positivity)
  let av (e : ℝ × ℝ) := avov e W
  have hav (e : ℝ × ℝ) (he : e.1 < e.2) : 0 ≤ av e := by
    refine div_nonneg (Finset.sum_nonneg fun φ _ => Finset.sum_nonneg fun k _ => ?_) hp'.le
    rw [hWlen]
    have := sub_pos.mpr he
    positivity
  have hcost := h.sum_cost hb (c := 3/2+φ/3-ε) (z := 3*φ*m/t₀)
    (G := fun e => dn μ e - φ*f₀*((1+σ)^2+σ/2) + 2*φ*(1-σ)^2*f₀*av e) (w := w) (c₁ := 3/2+φ/3)
    (by positivity) hw.le (fun x hx => cross_cost hx hφ1 hε hs.le) (by linarith)
    (fun e he hin hx => by
      have hl := (hb.proper e he).2.1
      have hh := sub_pos.mpr hl
      have hd := (h.dn_bd hin hl).1
      have hv0 := hav e hl
      have ho1 := ov_nonneg e (a,a+4*w)
      have ho2 := ov_nonneg e (b-4*w,b)
      have hz : 0 ≤ 3*φ*m/t₀ := by positivity
      set x := m*(e.2-e.1)/t₀ with hxd
      have hlx : e.2-e.1 = x*w := by rw [hxd]; unfold w; field_simp
      have hzo : 0 ≤ 3*φ*m/t₀*(ov e (a,a+4*w) + ov e (b-4*w,b)) := by positivity
      suffices hh : x*(3/2+φ/3-ε) - 3*φ*m/t₀*(ov e (a,a+4*w) + ov e (b-4*w,b)) ≤
          (1-σ) + x^3/2 - σ*x - φ*((1+σ)^2+σ/2) + 2*φ*(1-σ)^2*av e by
        have := mul_le_mul_of_nonneg_left hh hf.le
        linarith
      by_cases hn : 1-δ ≤ x ∧ x ≤ 1+δ
      · have hx34 : 3/4 ≤ x := by linarith [hn.1]
        have hxw : x*w ≤ 2*w := by gcongr; linarith [hn.2]
        have hedge (hle : e.2-e.1 ≤ ov e (a,a+4*w) + ov e (b-4*w,b)) :
            x*(3/2+φ/3-ε) - 3*φ*m/t₀*(ov e (a,a+4*w) + ov e (b-4*w,b)) ≤
              (1-σ) + x^3/2 - σ*x - φ*((1+σ)^2+σ/2) + 2*φ*(1-σ)^2*av e := by
          have h1 := good_edge hs.le hφ0.le hφ1 hs1 hx34 hv0 hε
          have h2 := mul_le_mul_of_nonneg_left hle hz
          have h3 : 3*φ*m/t₀*(e.2-e.1) = 3*φ*x := by rw [hxd]; ring
          linarith
        by_cases c1 : a + 2*w ≤ e.1
        · by_cases c2 : e.1 + 4*w ≤ b
          · have hN : e.1 + 2*w ≤ a + ((κ*p : ℕ):ℝ)*(w/p) := by
              have : ((κ*p : ℕ):ℝ)*(w/p) = κ*w := by push_cast; field_simp
              rw [this]
              have := mul_le_mul_of_nonneg_right hκ2 hw.le
              linarith
            have h1 := ov_lower (A := a) hw hp hδ (e := e)
              (by rw [hlx]; gcongr; exact hn.1) c1 hN
            have h2 : av e = (∑ j ∈ Finset.range (κ*p), ov e (gwin a w p j)^2)/((x*w)*w)/p := by
              unfold av avov
              simp only [hWlen, hlx, ← Finset.sum_div]
              congr 2
              exact sum_flat (fun j => ov e (gwin a w p j)^2) p κ
            have hx0 : 0 < x := by linarith
            have h3 : 1/x*(2/3-4*δ-8*(1/p)) ≤ av e := by
              rw [h2, le_div_iff₀ hp', le_div_iff₀ (by positivity)]
              refine le_trans (le_of_eq ?_) h1
              field_simp
            have := good_near hs.le hφ0.le hφ1 (q := 1/p) (by positivity) hs1 hδ1 hδ hn.1 hn.2 h3
            exact (sub_le_self _ hzo).trans this
          · refine hedge ?_
            rw [ov_in (e := e) (a := b-4*w) (b := b) ⟨by linarith, hin.2⟩ hl]; linarith
        · refine hedge ?_
          rw [ov_in (e := e) (a := a) (b := a+4*w) ⟨hin.1, by linarith⟩ hl]; linarith
      · refine (sub_le_self _ hzo).trans (good_far hs.le hφ0.le hφ1 hs1 hφδ hδ hx ?_ hv0 hε)
        by_contra! hc
        exact hn ⟨hc.1.le, hc.2.le⟩)
  have hz8 : 8*(3*φ*m/t₀)*w = 24*φ := by unfold w; field_simp; norm_num
  rw [hz8, ← hX, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hcost
  have e2 (x : Batch) : exp (-(θ*(bl μ β n B a b x - gc μ n M W x))) = exp (-(θ*bias1 β n B a b))*
      exp (-(θ*(qn μ n Sh x + (qn μ n G x - gc μ n M W x)))) := by
    rw [bl, qn_split m t₀, ← exp_add]; congr 1; ring
  simp only [e2]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left main (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  change _ ≤ -(θ*(_ - gm μ n M W))
  have hcard : ((G.card:ℝ) + κ) ≤ 6*X := by
    have := h.gd_card hb
    rw [← hX] at this
    linarith
  -- the terms with the number of windows
  have r1 : φ*f₀*(1+σ)^2*(κ*(2/3+1/p)) ≤ φ*f₀*(1+σ)^2*(X*(2/3+1/p)) := by gcongr
  have r2 : φ*σ*f₀*κ^2/2 ≤ φ*σ*f₀*X^2/2 := by gcongr
  have r3 : Θ/2*((1+1/η)*(κ*(momC*(5/4*f₀)^4/M^2))) + 48/θ*(Θ/s₀)^3*exp (20*s₀^2*(5/4*f₀)^2*(G.card+κ)) ≤
      rm f₀ θ Θ η s₀ M X := by
    have := momC_pos
    unfold rm
    gcongr
  have r4 : Θ/2*((1+η)*((2*((1+σ)*f₀)^2+ζ)*G.card - 4*((1-σ)*f₀)^2*∑ e ∈ G, avov e W +
      2*((1+σ)*f₀)^2*(κ*(2/3+1/p)) + ζ*κ^2)) =
      φ*f₀*((1+σ)^2+σ/2)*G.card - 2*φ*(1-σ)^2*f₀*∑ e ∈ G, av e +
      φ*f₀*(1+σ)^2*(κ*(2/3+1/p)) + φ*σ*f₀*κ^2/2 := by
    rw [hφe]; unfold ζ av; ring
  have r5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add r1 r2) r3) hθ.le
  have r6 := mul_le_mul_of_nonneg_left hcost hθ.le
  have r7 : θ*(48/θ*(Θ/s₀)^3*exp (20*s₀^2*(5/4*f₀)^2*(G.card+κ))) =
      48*(Θ/s₀)^3*exp (20*s₀^2*(5/4*f₀)^2*(G.card+κ)) := by field_simp
  have r8 := congrArg (θ*·) r4
  change -(θ*bias1 β n B a b) + (-(θ*(_ + (_ - gm μ n M W))) + _ + _) ≤ _
  linarith

end OracleCount.Information
