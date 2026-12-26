module

public import LinearZero.RampCone

/-!
# Certificates on a finite acyclic network of run models

Edges have a cost obtained by minimizing a run model and a bin count.
A price per bin shifts the cost. Primal flow payments give upper bounds,
and vertex potentials with conic supports give lower bounds. The proofs
do not assume a unique path or a unique maximizing potential.
-/

noncomputable section
@[expose] public section
open scoped Classical
open Set
namespace LinearZero.Cone

structure Graph (V E I J : Type) where
  src : V
  dst : V
  left : E → V
  right : E → V
  rank : V → ℕ
  inc : ∀ e, rank (left e) < rank (right e)
  model : E → Model I J
  count : E → ℕ

namespace Graph
variable {V E I J : Type} (G : Graph V E I J)

def bump (e : E) (r : E → ℝ) : E → ℝ := fun i => r i + if i = e then 1 else 0

/-- Incidence vectors of source paths. -/
inductive Route (G : Graph V E I J) : V → (E → ℝ) → Prop where
  | start : Route G G.src 0
  | step {r : E → ℝ} (e : E) (path : Route G (G.left e) r) : Route G (G.right e) (bump e r)

variable [Fintype E]

theorem finite (v : V) : {r | G.Route v r}.Finite := by
  induction eq : G.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have f : (⋃ e ∈ {e | G.right e = v}, bump e '' {r | G.Route (G.left e) r}).Finite := by
      apply (Set.toFinite _).biUnion
      intro e he
      change G.right e = v at he
      exact (ih _ (by rw [← eq,← he]; exact G.inc e) _ rfl).image _
    refine (f.insert 0).subset ?_
    intro r hr
    change G.Route v r at hr
    cases hr with
    | start => exact Or.inl rfl
    | step e h => exact Or.inr (Set.mem_biUnion rfl ⟨_,h,rfl⟩)

def dot (r c : E → ℝ) : ℝ := ∑ e, r e * c e

theorem dot_bump (r c : E → ℝ) (e : E) :
    dot (bump e r) c = dot r c + c e := by
  simp [dot,bump,add_mul,ite_mul,Finset.sum_add_distrib]

/-- Conservation, written against arbitrary vertex potentials. -/
def Flow (v : V) (f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e) ∧ ∀ a : V → ℝ,
    dot f (fun e => a (G.right e) - a (G.left e)) = a v - a G.src

/-- The universal quantifier over potentials in `Flow` is only a
convenience. It suffices to use one conservation equation per vertex. -/
theorem flow_iff [Fintype V] (v : V) (f : E → ℝ) :
    G.Flow v f ↔ (∀ e, 0 ≤ f e) ∧ ∀ u : V,
      dot f (fun e => (if G.right e = u then 1 else 0) -
        (if G.left e = u then 1 else 0)) =
          (if v = u then 1 else 0) - (if G.src = u then 1 else 0) := by
  constructor
  · intro hf
    exact ⟨hf.1,fun u => hf.2 (fun t => if t = u then 1 else 0)⟩
  · rintro ⟨le,eq⟩
    refine ⟨le, fun a => ?_⟩
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun u _ => congrArg (fun x : ℝ => x * a u) (eq u))
    simp only [dot,Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    simp only [mul_sub,sub_mul,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
    simpa only [dot,one_mul,mul_sub,Finset.sum_sub_distrib] using h

theorem flow {v : V} {r : E → ℝ} (h : G.Route v r) : G.Flow v r := by
  induction h with
  | start => simp [Flow,dot]
  | @step r e _ ih =>
    constructor
    · intro i
      unfold bump
      exact add_nonneg (ih.1 i) (by split <;> norm_num)
    · intro a
      rw [dot_bump, ih.2]
      ring

theorem potentials (reach : ∀ v, ∃ r, G.Route v r) (w : E → ℝ) (z : ℝ) :
    (∀ r, G.Route G.dst r → z ≤ dot r w) ↔
    ∃ d : V → ℝ, z ≤ d G.dst - d G.src ∧
      ∀ e, d (G.right e) - d (G.left e) ≤ w e := by
  constructor
  · intro hall
    choose r hr hm using fun v => Set.exists_min_image {r | G.Route v r}
      (fun r => dot r w) (G.finite v) (reach v)
    refine ⟨fun v => dot (r v) w, ?_, ?_⟩
    · have h := hm G.src 0 (Route.start (G := G))
      have h0 : dot 0 w = 0 := by simp [dot]
      linarith [hall _ (hr G.dst)]
    · intro e
      have h := hm _ _ (Route.step e (hr _))
      rw [dot_bump] at h
      linarith
  · rintro ⟨d,hd,he⟩ r hr
    rw [← (G.flow hr).2 d] at hd
    exact hd.trans (Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (he e) ((G.flow hr).1 e))

variable [Fintype I] [Fintype J]

/-- Each edge is usable. Unusable records are dropped before constructing
the network. -/
structure Ready : Prop where
  reach : ∀ v, ∃ r, G.Route v r
  positive : ∀ e i, 0 < (G.model e).p i
  fits : ∀ e, ∃ x, (G.model e).Fits x

/-- The vector `w` is used in specifications only. It need never be supplied
as part of a certificate. -/
def Costs (w : E → ℝ) := ∀ e, ∃ x, (G.model e).Fits x ∧ (G.model e).cost x = w e ∧
  ∀ y, (G.model e).Fits y → w e ≤ (G.model e).cost y

omit [Fintype E] in
theorem costs_exist (h : G.Ready) : ∃ w, G.Costs w := by
  choose x hx hm using fun e => (G.model e).attain (h.positive e) (h.fits e)
  exact ⟨fun e => (G.model e).cost (x e),fun e => ⟨x e,hx e,rfl,hm e⟩⟩

def Lower (p z : ℝ) : Prop := ∃ d : V → ℝ, z ≤ d G.dst - d G.src ∧
  ∀ e, (G.model e).Dual (d (G.right e) - d (G.left e) - p * G.count e)

def number (r : E → ℝ) := dot r (fun e => G.count e)

theorem lower_iff (h : G.Ready) {w : E → ℝ} (hw : G.Costs w) (p z : ℝ) :
    G.Lower p z ↔ ∀ r, G.Route G.dst r → z ≤ dot r w + p * G.number r := by
  have eq (r : E → ℝ) :
      dot r w + p * G.number r = dot r (fun e => w e + p * G.count e) := by
    simp only [number,dot,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [eq]
  rw [G.potentials h.reach]
  have test (e : E) (a : ℝ) :
      (G.model e).Dual (a - p*G.count e) ↔ a ≤ w e + p*G.count e := by
    obtain ⟨x,hx,he,hm⟩ := hw e
    rw [(G.model e).dual_iff (h.positive e) (h.fits e), ← sub_le_iff_le_add]
    exact ⟨fun H => (H x hx).trans_eq he,fun H y hy => H.trans (hm y hy)⟩
  unfold Lower
  simp_rw [test]

def Upper (z : ℝ) (f : E → ℝ) := G.Flow G.dst f ∧
  ∃ t : E → ℝ, (∀ e, (G.model e).Paid (f e) (t e)) ∧ ∑ e, t e ≤ z

theorem upper_iff (h : G.Ready) {w : E → ℝ} (hw : G.Costs w) (z : ℝ) (f : E → ℝ) :
    G.Upper z f ↔ G.Flow G.dst f ∧ dot f w ≤ z := by
  have pay (e : E) (t : ℝ) :
      (G.model e).Paid (f e) t ↔ 0 ≤ f e ∧ f e * w e ≤ t := by
    obtain ⟨x,hx,he,hm⟩ := hw e
    rw [← he] at hm ⊢
    exact (G.model e).paid_iff (h.positive e) hx hm _ _
  constructor
  · rintro ⟨hf,t,ht,hz⟩
    exact ⟨hf,(Finset.sum_le_sum fun e _ => ((pay e _).mp (ht e)).2).trans hz⟩
  · rintro ⟨hf,hz⟩
    exact ⟨hf,fun e => f e * w e,fun e => (pay e _).mpr ⟨hf.1 e,le_rfl⟩,hz⟩


theorem weak_price {w : E → ℝ} (hw : G.Costs w) {p z : ℝ}
    (hd : G.Lower p z) {f : E → ℝ} (hf : G.Flow G.dst f) :
    z ≤ dot f w + p * G.number f := by
  obtain ⟨d,le,H⟩ := hd
  rw [← hf.2 d] at le
  apply le.trans
  simp only [number,dot,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨x,hx,he,_⟩ := hw e
  have b := ((G.model e).weak (H e) hx).trans_eq he
  linarith only [mul_le_mul_of_nonneg_left b (hf.1 e)]

/-- A scalar upper bound on the best network value, with no need to
produce a discrete path inside the conic system. -/
theorem upper_exists_iff (h : G.Ready) {w : E → ℝ} (hw : G.Costs w) (z : ℝ) :
    (∃ f, G.Upper z f) ↔ ∃ r, G.Route G.dst r ∧ dot r w ≤ z := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨r,hr,hm⟩ := Set.exists_min_image {r | G.Route G.dst r} (fun r => dot r w)
      (G.finite _) (h.reach _)
    have d : G.Lower 0 (dot r w) := (G.lower_iff h hw _ _).mpr (by simpa using hm)
    obtain ⟨flow,b⟩ := (G.upper_iff h hw z f).mp hf
    exact ⟨r,hr,(by simpa using G.weak_price hw d flow : dot r w ≤ dot f w).trans b⟩
  · rintro ⟨r,hr,le⟩
    exact ⟨r,(G.upper_iff h hw z r).mpr ⟨G.flow hr,le⟩⟩

end Graph
end LinearZero.Cone
