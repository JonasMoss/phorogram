module
public import Penalised.FastCell
public import Penalised.FastModulus
public import Penalised.FastScanSampleRate
import Mathlib.Tactic

/-! Separation of the sample heights of every pair of adjacent intervals
of length B*h on a fixed enlargement. The differentiability assumption
is only on the open interval. No sign choice for the slope is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeSeparation
open Set MeasureTheory Filter Topology Real ScanSampleRate

variable {f g : ℝ → ℝ} {p q s l d B D h L : ℝ} {n : ℕ} {X : Fin n → ℝ}

def Steep (f : ℝ → ℝ) (p q s : ℝ) : Prop :=
  ∀ x ∈ Ioo p q, ∃ a : ℝ, HasDerivAt f a x ∧ s^2 ≤ a^2

/-- Apply the secant bound first to f and then to the mass of a moving
window. The second finite difference is in mass units. -/
theorem mass_gap (hf : Continuous f) (hs : Steep f p q s)
    (hl : p ≤ l) (hd : 0 < d) (hr : l+d+d ≤ q) :
    s*d^2 ≤ |(prim f (l+d+d)-prim f (l+d)) - (prim f (l+d)-prim f l)| := by
  let G := fun x => prim f (x+d)-prim f x
  have hc : Continuous G := ((prim_cont hf).comp (continuous_id.add_const d)).sub (prim_cont hf)
  have hg (x : ℝ) (hx : x ∈ Ioo l (l+d)) :
      ∃ a : ℝ, HasDerivAt G a x ∧ (s*d)^2 ≤ a^2 := by
    refine ⟨f (x+d)-f x, ?_, ?_⟩
    · have h₁ := (prim_deriv hf (x+d)).comp x ((hasDerivAt_id' x).add_const d)
      rw [mul_one] at h₁
      exact h₁.sub (prim_deriv hf x)
    · have hm := Bias.secants (e := (p,q)) hf hs (x+d)
        (show x+d ∈ Icc p q by constructor <;> linarith [hx.1,hx.2]) x
        (show x ∈ Icc p q by constructor <;> linarith [hx.1,hx.2])
      rwa [add_sub_cancel_left,← mul_pow] at hm
  have he := Bias.secants (e := (l,l+d)) hc hg (l+d)
    ⟨by dsimp;linarith,le_rfl⟩ l ⟨le_rfl,by dsimp;linarith⟩
  rw [add_sub_cancel_left,← mul_pow,mul_assoc,← sq] at he
  exact (le_abs_self _).trans (sq_le_sq.mp he)

/-- A quarter of the deterministic mass gap may be spent on each
interval. This comparison holds with the empirical cut locations. -/
theorem sample_gap (hf : Continuous f) (hs : Steep f p q s)
    (hl : p ≤ l) (hd : 0 < d) (hr : l+d+d ≤ q)
    (h₁ : |massErr f X l (l+d)| ≤ s*d^2/4)
    (h₂ : |massErr f X (l+d) (l+d+d)| ≤ s*d^2/4) :
    s/2*d ≤ |sampleHeight X (l+d) (l+d+d) - sampleHeight X l (l+d)| := by
  have h₀ := mass_gap hf hs hl hd hr
  rw [sampleHeight,sampleHeight,add_sub_cancel_left,add_sub_cancel_left,
    ← sub_div,abs_div,abs_of_pos hd,le_div_iff₀ hd]
  unfold massErr at h₁ h₂
  rw [abs_le] at h₁ h₂
  rcases le_abs.mp h₀ with hh|hh
  · exact le_abs.mpr (.inl (by linarith))
  · exact le_abs.mpr (.inr (by linarith))


def loss (D z : ℝ) := 2*(√((D+1)*(2*z)) + 2*z/3)

/-- A count bound in units n*h². This gives vanishing relative error
since the tile has mass at most D*h and L = n*h³. -/
theorem radius_le {x m : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (_hL : 0 < L) (he : (n:ℝ)*h^3 = L) (hn : 1 ≤ (n:ℝ)*h)
    (hm : m ≤ n*h*D) (hx : 0 ≤ x) :
    radius m x ≤ loss D (x/L)*(n*h^2) := by
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hn) hh.le
  have h₁ : √(m+1)*√(2*x) ≤ √((D+1)*(2*(x/L))) * (n*h^2) := by
    rw [← sqrt_mul' _ (by positivity),← sqrt_sq (show 0 ≤ (n:ℝ)*h^2 by positivity),
      ← sqrt_mul' _ (sq_nonneg _)]
    apply sqrt_le_sqrt
    calc (m+1)*(2*x) ≤ (n*h*(D+1))*(2*x) := by
            gcongr
            linarith
         _ = _ := by rw [← he]; field_simp
  have h₂ : 2*x/3 ≤ 2*(x/L)/3*(n*h^2) := by
    rw [← he]
    field_simp
    nlinarith
  unfold radius loss
  linarith only [h₁,h₂]

theorem loss_zero {ι : Type*} {l : Filter ι} {V : ι → ℝ} (D : ℝ)
    (hv : Tendsto V l atTop) :
    Tendsto (fun i => loss D (6*log (V i)/V i)) l (𝓝 0) := by
  have hx : Tendsto (fun i => 6*log (V i)/V i) l (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero,Function.comp_apply,id_eq] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hv).const_mul (6:ℝ)
  have hy := hx.const_mul (2:ℝ)
  simpa only [loss,mul_zero,sqrt_zero,zero_div,add_zero] using
    (((hy.const_mul (D+1)).sqrt).add (hy.div_const 3)).const_mul 2

theorem event_gap (hf : Continuous f) (hs : Steep f p q s)
    (hn : 0 < n) (hh : 0 < h) (hu : h ≤ 1) (hB : 0 < B)
    (hL : 1 ≤ L) (he : (n:ℝ)*h^3 = L) (hsize : 1 ≤ (n:ℝ)*h)
    (hm : prim f q-prim f p ≤ h*D)
    (hsmall : loss D (6*log L/L) ≤ s*B^2/4)
    (hg : ∀ a b, p ≤ a → a ≤ b → b ≤ q →
      |n*massErr f X a b| ≤ radius (n*(prim f q-prim f p)) (6*log L))
    (hl : p ≤ l) (hr : l+B*h+B*h ≤ q) :
    s/2*(B*h) ≤ |sampleHeight X (l+B*h) (l+B*h+B*h) - sampleHeight X l (l+B*h)| := by
  have nh : 0 < (n:ℝ) := by positivity
  have h₁ : (n:ℝ)*(prim f q-prim f p) ≤ n*h*D := by rw [mul_assoc]; gcongr
  have h₂ := radius_le hh hu (zero_lt_one.trans_le hL) he hsize h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (log_nonneg hL))
  have h₃ (a b : ℝ) (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ q) :
      |massErr f X a b| ≤ s*(B*h)^2/4 := by
    refine le_of_mul_le_mul_left ?_ nh
    rw [← abs_of_pos nh,← abs_mul]
    rw [abs_of_pos nh]
    exact (hg _ _ ha hab hb).trans (h₂.trans
      ((mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (n:ℝ)*h^2)).trans_eq (by ring)))
  have hd := mul_pos hB hh
  exact sample_gap hf hs hl hd hr (h₃ _ _ hl (by linarith) (by linarith))
    (h₃ _ _ (by linarith) (by linarith) hr)


/-- Uniformly over positions of the enlargement, there is one event
per enlargement for all cuts. The near maximiser need not be measurable. -/
theorem uniform {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H w : ι → ℝ}
    (reg : Regime u N V H w) (hs : 0 < s) (hb : 0 < B) (D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in u, ∀ {f g : ℝ → ℝ} {p q : ℝ},
    Dens f g → 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ H i*D →
    Steep f p q s →
    ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) (N i), X ∉ E → ∀ l,
        p ≤ l → l+B*H i+B*H i ≤ q →
        s/2*(B*H i) ≤ |sampleHeight X (l+B*H i) (l+B*H i+B*H i) -
          sampleHeight X l (l+B*H i)| := by
  obtain ⟨C,hC,h⟩ := local_modulus
  refine ⟨C,hC,?_⟩
  have hsmall := (loss_zero D reg.level).eventually
    (gt_mem_nhds (show 0 < s*B^2/4 by positivity))
  have hmass := (reg.h_zero.mul_const D).eventually
    (gt_mem_nhds (show (0:ℝ)*D < 1/2 by rw [zero_mul];norm_num))
  filter_upwards [reg.level.eventually (eventually_ge_atTop 1), reg.pos,reg.cube,
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one),reg.count_top.eventually (eventually_ge_atTop 1),
    reg.size.eventually (eventually_ge_atTop 2),hmass,hsmall,
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1)] with
    i hL hh he hu hsize hn hm hsmall' hx f g p q hf hp hpq hq hD hslope
  obtain ⟨E,hE,hbnd,hg⟩ := h f g hf (N i) hn p q hp hpq hq (hD.trans hm.le)
    (6*log (V i)) (by change 1 ≤ log (V i) at hx;linarith)
  refine ⟨E,hE,hbnd.trans_eq ?_,?_⟩
  · rw [div_eq_mul_inv,← exp_log (show 0 < V i ^ 6 from
      pow_pos (zero_lt_one.trans_le hL) _),← exp_neg,log_pow]
    push_cast
    ring_nf
  filter_upwards [hg] with X hX hgood l hl hr
  exact event_gap hf.cont hslope (by omega) hh hu.le hb hL he hsize hD hsmall'.le
    (hX hgood) hl hr

/-- At a point of a bin of width at least 8d one side has room for
two interior d-chunks and at least d at each remainder. -/
theorem locate {t r : ℝ} (hd : 0 < d) (ht : t ∈ Icc l r)
    (hspan : 8*d ≤ r-l) (hp : p ≤ t-3*d) (hq : t+3*d ≤ q) :
    ∃ a, p ≤ a ∧ a+d+d ≤ q ∧ d ≤ a-l ∧ d ≤ r-(a+d+d) := by
  rcases le_total (4*d) (r-t) with h|h
  · exact ⟨t+d,by linarith,by linarith,by linarith [ht.1],by linarith⟩
  · exact ⟨t-3*d,hp,by linarith,by linarith,by linarith [ht.2]⟩

end OracleCount.Penalised.Extreme.Fast.ShapeSeparation
