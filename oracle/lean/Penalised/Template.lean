module
public import Penalised.Peak
public import Penalised.CommonCut
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

/-- The three knots may depend on the tilt. No common point is required. -/
def Visits (W : Path) (θ p q : ℝ) (n : ℕ) (c r : ℝ) : Prop :=
  ∃ (a x b : ℝ) (left right : List Bin),
    |a-(c-3/2)| ≤ r ∧ |x-c| ≤ r ∧ |b-(c+3/2)| ≤ r ∧
    Tiles 0 a left ∧ Tiles b n right ∧
    value (θ/(1-q)) (p/(1-q)) 0 n W =
      total (cost W (θ/(1-q)) (p/(1-q)) 0) (left ++ [(a,x),(x,b)] ++ right)

/-- The deterministic localisation property uses only the tube.
It sees no peak condition and no simultaneous optimisation. -/
def Localizes (θ p M ε r : ℝ) : Prop :=
  ∀ (W : Path) (q : ℝ) (n : ℕ) (u K : ℝ), |q| ≤ 1/4 →
    -1 ≤ u → u+12 ≤ n →
    (∀ t : ℝ, 1 ≤ t → t ≤ 11 → |(W (u+t)-K)/M - tent 6 t| ≤ ε) →
    Visits W θ p q n (u+6) r

theorem locate_peak {θ p M ε r q : ℝ} (hs : SmallDrift θ M ε)
    (hr : r ≤ 1/32) (hl : Localizes θ p M ε r)
    {b : Block} {τ : Clock} (h : Peak M ε r b τ)
    (W : Path) (n : ℕ) (u K : ℝ) (hq : |q| ≤ 1/4)
    (hu : -1 ≤ u) (hn : u+12 ≤ n)
    (hw : ∀ x : Clock, 1 ≤ (x:ℝ) → (x:ℝ) ≤ 11 → W (u+x) - K = b x) :
    Located W θ p q n (u+τ) := by
  have hv := hl W q n u K hq hu hn (by
    intro t ht ht'
    let x : Clock := ⟨t,by constructor <;> linarith⟩
    have he : W (u+t) - K = b x := hw x ht ht'
    rw [he]
    exact h.2.1 x)
  obtain ⟨a,x,d,l,k,ha,hx,hd,hL,hR,he⟩ := hv
  let z := θ/(1-q)/(2*M)
  let y := fun t => (W t-K)/M + z*(t-u)^2
  have hy (v : Clock) (hv : |(v:ℝ)-6| ≤ 2) :
      y (u+v) = b v / M + z*(v:ℝ)^2 := by
    have hh := abs_le.mp hv
    unfold y
    rw [hw v (by linarith) (by linarith), add_sub_cancel_left]
  have ht := h.1
  refine ⟨by linarith [(abs_le.mp hq).2],M,θ/(1-q)*u,K-θ/(1-q)*u^2/2,
    u+6,r,a,x,d,y,l,k,hs.1,?_,hr,ha,hx,hd,?_,?_,?_,hL,hR,he⟩
  · intro t
    have hm := hs.1.ne'
    have hq' : 1-q ≠ 0 := by linarith [(abs_le.mp hq).2]
    unfold observation y z
    field_simp
    ring
  · simpa using ht
  · intro t ht'
    rw [show t-(u+6) = t-u-6 by ring] at ht'
    have hh := abs_le.mp ht'
    let v : Clock := ⟨t-u,by constructor <;> linarith⟩
    have hv : u+(v:ℝ) = t := by change u+(t-u) = t; ring
    have hc : tent (u+6) t = tent 6 v := by
      unfold tent
      rw [show t-(u+6) = (v:ℝ)-6 by change t-(u+6) = t-u-6; ring]
    have hh' := hy v ht'
    rw [hv] at hh'
    rw [hh',hc]
    exact (h.drift (hs.bound hq) hs.2.1 v).1.trans (by linarith [hs.2.1])
  · intro t ht'
    rw [show t-(u+6) = t-u-6 by ring] at ht'
    have hh := abs_le.mp ht'
    let v : Clock := ⟨t-u,by constructor <;> linarith⟩
    have hv : u+(v:ℝ) = t := by change u+(t-u) = t; ring
    have hh' := hy v (ht'.trans (by linarith))
    rw [hv] at hh'
    rw [hh',hy τ (by linarith),show u+(τ:ℝ)-t = (τ:ℝ)-v by rw [← hv]; ring]
    exact (h.drift (hs.bound hq) hs.2.1 v).2 ht'

theorem peak_forces {θ p M ε r : ℝ} (hs : SmallDrift θ M ε)
    (hr : r ≤ 1/32) (hl : Localizes θ p M ε r) :
    Forces θ p (peakEvent M ε r) := by
  apply forces_of_located
  intro n i hin W hw
  obtain ⟨τ,hτ⟩ := hw
  let u := (↑(12*i:ℕ):ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hn : u+12 ≤ (n:ℝ) := by
    unfold u
    exact_mod_cast (show 12*i+12 ≤ n by omega)
  have h₀ (x : Clock) (_ : 1 ≤ (x:ℝ)) (_ : (x:ℝ) ≤ 11) :
      W (u+x) - W u = block i W x := by
    simp [block,shift,max_eq_left x.property.1,u,add_comm]
  have h₁ (x : Clock) (hx : 1 ≤ (x:ℝ)) (hx' : (x:ℝ) ≤ 11) :
      shift 1 W (u-1+x) - (W u - W 1) = block i W x := by
    rw [← h₀ x hx hx']
    simp only [shift,ContinuousMap.coe_mk,Nat.cast_one,
      max_eq_left (by linarith : 0 ≤ u-1+(x:ℝ)),show u-1+(x:ℝ)+1 = u+x by ring]
    ring
  refine ⟨u+τ,fun q hq => ?_⟩
  have f (m : ℕ) (hm : n ≤ m) := locate_peak hs hr hl hτ W m u (W u) hq
    (by linarith) (hn.trans (Nat.cast_le.mpr hm)) h₀
  have g (m : ℕ) (hm : n ≤ m) := locate_peak hs hr hl hτ (shift 1 W) m (u-1)
    (W u - W 1) hq (by linarith) (by linarith [Nat.cast_le (α := ℝ) |>.mpr hm]) h₁
  rw [show u+(τ:ℝ)-1 = u-1+τ by ring]
  exact ⟨f _ (by omega), f _ (by omega), g _ (by omega), g _ le_rfl⟩

/-- Combine a deterministic tube comparison with positive
probability of a closed, untilted, single-block event. -/
theorem deriv_of_peak {θ p M ε r : ℝ} (hp : 0 ≤ p) (hs : SmallDrift θ M ε)
    (hr : r ≤ 1/32) (hl : Localizes θ p M ε r)
    (hpos : 0 < wiener.real (block 0 ⁻¹' peakEvent M ε r)) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 :=
  common_cut_deriv θ hp ⟨_,(peak_closed M ε r).measurableSet,hpos,peak_forces hs hr hl⟩

end OracleCount.Penalised.Local
