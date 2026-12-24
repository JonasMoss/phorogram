module
public import Mathlib.Tactic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! A one-sided renewal principle. A drop below the limiting upper
envelope propagates to all finite sums of permitted delays. Differences
of such sums produce arithmetic progressions covering a whole window. -/
open Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

/-- Both children must carry positive weight. Each delay occurs as
the first child in at least one available split. -/
structure DelayLaw (A : Set ℝ) (g : ℝ → ℝ) : Prop where
  active : A.Nonempty
  pos : ∀ a ∈ A, 0 < a
  split : ∀ a ∈ A, ∃ b ∈ A, ∃ p ∈ Ioo (0:ℝ) 1,
    ∀ x, g x ≤ p*g (x-a)+(1-p)*g (x-b)

namespace DelayLaw
variable {A : Set ℝ} {g : ℝ → ℝ}

/-- Once the entire memory window is below a threshold it stays there. -/
theorem persist (h : DelayLaw A g) :
    ∃ W : ℝ, 0 < W ∧ ∀ x c : ℝ, (∀ y ∈ Icc x (x+W), g y ≤ c) →
      ∀ y ≥ x, g y ≤ c := by
  obtain ⟨a,ha⟩ := h.active
  obtain ⟨b,hb,p,hp,hs⟩ := h.split a ha
  have ha' := h.pos a ha
  have hb' := h.pos b hb
  let u := min a b
  have hu : 0 < u := lt_min ha' hb'
  have hua : u ≤ a := min_le_left _ _
  have hub : u ≤ b := min_le_right _ _
  refine ⟨a+b,by positivity,fun x c h0 y hy => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-(x+(a+b)))/u)
  have aux (k : ℕ) : ∀ z ≥ x, z ≤ x+(a+b)+k*u → g z ≤ c := by
    induction k with
    | zero => intro z hz hz'; exact h0 z ⟨hz,by simpa using hz'⟩
    | succ k ih =>
      intro z hz hz'
      rw [Nat.cast_succ] at hz'
      rcases le_or_gt z (x+(a+b)) with hl|hl
      · exact h0 z ⟨hz,hl⟩
      have h1 := ih (z-a) (by linarith) (by linarith)
      have h2 := ih (z-b) (by linarith) (by linarith)
      linarith only [hs z,mul_le_mul_of_nonneg_left h1 hp.1.le,
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp.2.le)]
  exact aux n y hy (by linarith [(div_lt_iff₀ hu).mp hn])

private def Carries (g : ℝ → ℝ) (L t : ℝ) :=
  ∀ c < L, ∃ d < L, ∀ᶠ x in atTop, g x ≤ c → g (x+t) ≤ d

private theorem carry (h : DelayLaw A g) {L : ℝ}
    (hu : ∀ d > L, ∀ᶠ x in atTop, g x ≤ d) {t : ℝ}
    (ht : t ∈ AddSubmonoid.closure A) : Carries g L t := by
  induction ht using AddSubmonoid.closure_induction with
  | zero => exact fun c hc => ⟨c,hc,Eventually.of_forall fun x hx => by simpa⟩
  | add a b _ _ ih jh =>
    intro c hc
    obtain ⟨d,hd,h1⟩ := ih c hc
    obtain ⟨e,he,h2⟩ := jh d hd
    refine ⟨e,he,?_⟩
    filter_upwards [h1,(tendsto_atTop_add_const_right atTop a tendsto_id).eventually h2]
      with x hx hy hxc
    rw [← add_assoc]
    exact hy (hx hxc)
  | mem a ha =>
    obtain ⟨b,_,p,hp,hs⟩ := h.split a ha
    intro c hc
    let ε := p*(L-c)/2
    have he : 0 < ε := by unfold ε; have := hp.1; have := sub_pos.mpr hc; positivity
    refine ⟨L-ε,by linarith,?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop (a-b) tendsto_id).eventually
      (hu (L+ε) (by linarith))] with x hx hxc
    have hy : g (x+a-b) ≤ L+ε := by rw [add_sub_assoc]; exact hx
    have hz := hs (x+a)
    rw [add_sub_cancel_right] at hz
    have heq : 2*ε = p*(L-c) := by unfold ε; ring
    linarith only [hz,heq,mul_le_mul_of_nonneg_left hxc hp.1.le,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp.2.le),mul_pos hp.1 he]

private theorem difference {s : ℝ} (hs : s ∈ AddSubgroup.closure A) :
    ∃ a ∈ AddSubmonoid.closure A, ∃ b ∈ AddSubmonoid.closure A, s = a-b := by
  let M := AddSubmonoid.closure A
  induction hs using AddSubgroup.closure_induction with
  | zero => exact ⟨0,M.zero_mem,0,M.zero_mem,by ring⟩
  | mem s hs => exact ⟨s,AddSubmonoid.subset_closure hs,0,M.zero_mem,by ring⟩
  | neg x _ ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    exact ⟨b,hb,a,ha,by ring⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    obtain ⟨c,hc,d,hd,rfl⟩ := jh
    exact ⟨a+c,M.add_mem ha hc,b+d,M.add_mem hb hd,by ring⟩

/-- A recurrent low interval of width at least a positive group element
is incompatible with the limsup. The interval is half-open. -/
theorem no_dip (h : DelayLaw A g) {L c s : ℝ}
    (hu : ∀ d > L, ∀ᶠ x in atTop, g x ≤ d)
    (hf : ∀ d < L, ∃ᶠ x in atTop, d < g x)
    (hc : c < L) (hs : s ∈ AddSubgroup.closure A) (hs0 : 0 < s) :
    ¬ ∃ᶠ x in atTop, ∀ y ∈ Ico x (x+s), g y ≤ c := by
  intro hdip
  obtain ⟨W,hW,hprop⟩ := h.persist
  obtain ⟨a,ha,b,hb,he⟩ := difference hs
  obtain ⟨N,hN⟩ := exists_nat_gt (W/s)
  have hNs := (div_lt_iff₀ hs0).mp hN
  let t := fun i : ℕ => (N:ℝ)*b+i*s
  have ht (i : ℕ) (hi : i ≤ N) : t i ∈ AddSubmonoid.closure A := by
    have eq : t i = i • a + (N-i) • b := by
      unfold t
      rw [he,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub hi]
      ring
    rw [eq]
    exact add_mem (nsmul_mem ha i) (nsmul_mem hb _)
  have aux (i : ℕ) := h.carry hu (ht (min i N) (min_le_right _ _)) c hc
  choose d hdl hd using aux
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range (N+1)) d
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have ev : ∀ᶠ x in atTop, ∀ i ∈ Finset.range (N+1), g x ≤ c → g (x+t i) ≤ d j := by
    rw [eventually_all_finset]
    intro i hi
    have hi' : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    filter_upwards [hd i] with x hx hxc
    rw [min_eq_left hi'] at hx
    exact (hx hxc).trans (hj i hi)
  obtain ⟨r,hr⟩ := eventually_atTop.1 ev
  obtain ⟨x,hx,low⟩ := frequently_atTop.1 hdip r
  let z := x+(N:ℝ)*b
  have win : ∀ y ∈ Icc z (z+W), g y ≤ d j := by
    intro y hy
    let i := ⌊(y-z)/s⌋₊
    have hi : (i:ℝ)*s ≤ y-z := (le_div_iff₀ hs0).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hs0.le))
    have hi' : y-z < ((i:ℝ)+1)*s := (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one _)
    have hin : i < N := by
      exact_mod_cast (lt_of_mul_lt_mul_right (show (i:ℝ)*s < N*s by linarith [hy.2]) hs0.le)
    have hmem : y-t i ∈ Ico x (x+s) := by
      unfold t
      unfold z at hi hi'
      constructor <;> linarith
    simpa using hr (y-t i) (hx.trans hmem.1) i (Finset.mem_range.mpr (by omega)) (low _ hmem)
  obtain ⟨y,hy,hy'⟩ := frequently_atTop.1 (hf _ (hdl j)) z
  exact hy'.not_ge (hprop z (d j) win y hy)

end DelayLaw
end OracleCount.HaarRisk
