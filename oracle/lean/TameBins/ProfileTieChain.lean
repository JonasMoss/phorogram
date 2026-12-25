module

public import TameBins.ProfileTieMove
public import TameBins.ChainMain
import Mathlib.Tactic

/-!
# No ties, part 3: rows with common forces have the same counts

Let `G t` be the force at the place `t`, the same for two rows. Follow both rows from right to left
from a common knot at a point, with the same last energy. Up to the next place with `G ≠ 0` (or the
first point) the bins are stationary chains. This place is the same for both, so for almost all
points the chains have the same counts by `chain_goal`, hence the same energy at their left end, and
the next bins have the same last energy again.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tie

variable {x : ℕ → ℝ} {N K : ℕ} {b lam : ℝ} {P Q : List (ℕ × ℝ)} {G : ℝ → ℝ}

/-! ## Chains with their last energy -/

/-- A chain from `b` with energy `E` that ends at `a` with energy `e`. -/
def ChainTo (lam : ℝ) : List ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | [], a, b, E, e => a = b ∧ E = e
  | c :: cs, a, b, E, e => ∃ t, 0 < t ∧ t < b ∧ energyR lam c t b = E ∧
      ChainTo lam cs a t (energyL lam c t b) e

theorem ChainTo.chain : ∀ {cs : List ℕ} {a b E e : ℝ}, ChainTo lam cs a b E e → Chain lam cs a b E
  | [], _, _, _, _, h => h.1
  | _ :: _, _, _, _, _, ⟨t, h1, h2, h3, h4⟩ => ⟨t, h1, h2, h3, h4.chain⟩

/-- A chain is determined by its counts and its start. -/
theorem ChainTo.det (hl : 0 < lam) : ∀ {cs : List ℕ} {a a' b E e e' : ℝ}, (∀ c ∈ cs, 1 ≤ c) →
    ChainTo lam cs a b E e → ChainTo lam cs a' b E e' → a = a' ∧ e = e'
  | [], _, _, _, _, _, _, _, h, h' => ⟨h.1.trans h'.1.symm, h.2.symm.trans h'.2⟩
  | c :: cs, _, _, b, E, _, _, hc, ⟨t, h1, h2, h3, h4⟩, ⟨t', h1', h2', h3', h4'⟩ => by
    have hk : (0 : ℝ) < c := Nat.cast_pos.2 (hc c (by simp))
    have hb := h1.trans h2
    have e1 := energyR_scale lam c h1 h2
    have e2 := energyR_scale lam c h1' h2'
    rw [h3] at e1
    rw [h3'] at e2
    have e3 := (energyOne_strictMonoOn hl hk).injOn ⟨div_pos h1 hb, (div_lt_one hb).2 h2⟩
      ⟨div_pos h1' hb, (div_lt_one hb).2 h2'⟩ (e1.trans e2.symm)
    obtain rfl : t = t' := by field_simp at e3; exact e3
    exact h4.det hl (fun d hd => hc d (by simp [hd])) h4'

/-! ## Forces -/

/-- The energy of the first bin at its right end. -/
def topE (lam : ℝ) (K : ℕ) (b : ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | (k, t) :: _ => energyR lam (K - k) (model lam t) (model lam b)

theorem ind_self (s : ℝ) : ind s s = 1 := by simp [ind]

theorem ind_ne {s t : ℝ} (h : t ≠ s) : ind s t = 0 := by simp [ind, h]

theorem dcost_top (h : Row x K b P) :
    dcost lam (ind b) K b P = -topE lam K b P * (model lam b / lam) := by
  match P, h with
  | [], h => simp [dcost, topE]
  | (k, t) :: P, h =>
    have h1 := h.2.2.2.2.lt
    have h2 := h.2.1
    rw [dcost, dcost_zero (ind_ne h2.ne) (fun p hp => ind_ne ((h1 p hp).trans h2).ne), ind_self,
      ind_ne h2.ne, topE, dR]
    ring

theorem dcost_tail {k : ℕ} {t s : ℝ} (h : s < t) (h' : t < b) :
    dcost lam (ind s) K b ((k, t) :: P) = dcost lam (ind s) k t P := by
  rw [dcost, ind_ne h.ne', ind_ne (h.trans h').ne']; ring

theorem dcost_at {k : ℕ} {t : ℝ} (h : Row x K b ((k, t) :: P)) :
    dcost lam (ind t) K b ((k, t) :: P) =
      (energyL lam (K - k) (model lam t) (model lam b) - topE lam k t P) * (model lam t / lam) := by
  rw [dcost, dcost_top h.2.2.2.2, ind_self, ind_ne h.2.1.ne', dL]; ring

theorem Row.mem : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P → ∀ p ∈ P,
    p.1 < K ∧ x p.1 ≤ p.2 ∧ p.2 ≤ x (p.1 + 1) ∧ x 0 ≤ p.2
  | [], _, _, _ => by simp
  | (k, t) :: P, _, _, h => by
    rintro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.first_le⟩
    · have := h.2.2.2.2.mem p hp
      exact ⟨this.1.trans h.1, this.2⟩

theorem Row.unique : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P → ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q
  | [], _, _, _ => by simp
  | (k, t) :: P, _, _, h => by
    have h1 := h.2.2.2.2.lt
    rintro p hp q hq e
    rcases List.mem_cons.1 hp with rfl | hp <;> rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · exact absurd e (h1 q hq).ne'
    · exact absurd e (h1 p hp).ne
    · exact h.2.2.2.2.unique p hp q hq e

/-- The first knot of a row to the left of `b` at which there is a force, or the last knot `x 0`. -/
structure Stop (lam : ℝ) (x : ℕ → ℝ) (G : ℝ → ℝ) (K : ℕ) (b : ℝ) (P : List (ℕ × ℝ)) (cs : List ℕ)
    (k : ℕ) (t e : ℝ) (R : List (ℕ × ℝ)) : Prop where
  pos : ∀ c ∈ cs, 1 ≤ c
  eq : nums K P = cs ++ nums k R
  chain : ChainTo lam cs (model lam t) (model lam b) (topE lam K b P) e
  row : Row x k t R
  force : ∀ s < t, dcost lam (ind s) k t R = G s
  none : ∀ s, t < s → s < b → G s = 0
  short : R.length < P.length
  stop : R = [] ∨ G t ≠ 0
  jump : (e - topE lam k t R) * (model lam t / lam) = G t
  sub : ∀ p ∈ R, p ∈ P
  mem : (k, t) ∈ P

theorem exists_stop (hl : 0 < lam) : ∀ {P : List (ℕ × ℝ)} {K b}, Row x K b P → P ≠ [] →
    (∀ s < b, dcost lam (ind s) K b P = G s) → ∃ cs k t e R, Stop lam x G K b P cs k t e R
  | [], _, _, _, h, _ => absurd rfl h
  | (k, t) :: P, K, b, h, _, hG => by
    have h5 := h.2.2.2.2
    have h1 : ∀ s < t, dcost lam (ind s) k t P = G s := fun s hs => by
      rw [← hG s (hs.trans h.2.1), dcost_tail hs h.2.1]
    have h2 : ∀ s, t < s → s < b → G s = 0 := fun s hs hs' => by
      rw [← hG s hs']
      refine dcost_zero (ind_ne hs'.ne') fun p hp => ind_ne ?_
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hs.ne
      · exact ((h5.lt p hp).trans hs).ne
    have h3 := (dcost_at (lam := lam) h).symm.trans (hG t h.2.1)
    have h4 := model_pos lam t
    have h6 := model_strictMono hl h.2.1
    have hK := h.1
    by_cases hs : P = [] ∨ G t ≠ 0
    · exact ⟨[K - k], k, t, energyL lam (K - k) (model lam t) (model lam b), P,
        ⟨by simp; omega, rfl, ⟨_, h4, h6, rfl, rfl, rfl⟩, h5, h1, h2, by simp, hs, h3,
          fun p hp => by simp [hp], by simp⟩⟩
    · push Not at hs
      obtain ⟨cs, k', t', e, R, g⟩ := exists_stop hl h5 hs.1 h1
      have h7 : energyL lam (K - k) (model lam t) (model lam b) = topE lam k t P := by
        rw [hs.2] at h3
        exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (div_pos h4 hl).ne')
      refine ⟨(K - k) :: cs, k', t', e, R, ⟨?_, ?_, ⟨_, h4, h6, rfl, h7 ▸ g.chain⟩, g.row, g.force,
        fun s s1 s2 => ?_, g.short.trans (by simp), g.stop, g.jump,
        fun p hp => by simp [g.sub p hp], by simp [g.mem]⟩⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · omega
        · exact g.pos c hc
      · simp [nums, g.eq]
      · rcases lt_trichotomy s t with c | rfl | c
        · exact g.none s s1 c
        · exact hs.2
        · exact h2 s c s2

/-- At a knot at the point `x j` the sign of the force determines the number of the knot. -/
def Signs (x : ℕ → ℝ) (G : ℝ → ℝ) (P : List (ℕ × ℝ)) : Prop := ∀ p ∈ P, p.2 ≠ x 0 →
  (p.2 = x p.1 → 0 ≤ G p.2) ∧ (p.2 = x (p.1 + 1) → G p.2 ≤ 0)

/-- No two chains with different counts run between two points with the same last energy. -/
def Generic (lam : ℝ) (x : ℕ → ℝ) (N : ℕ) : Prop := ∀ i ≤ N, ∀ j ≤ N, i ≠ j → ∀ cs cs' : List ℕ,
  (∀ c ∈ cs, 1 ≤ c) → (∀ c ∈ cs', 1 ≤ c) → ∀ E, Chain lam cs (model lam (x i)) (model lam (x j)) E →
    Chain lam cs' (model lam (x i)) (model lam (x j)) E → cs = cs'

theorem Row.nil_iff {k : ℕ} {t : ℝ} (h : Row x k t P) : P = [] ↔ t = x 0 := by
  match P, h with
  | [], h => simp [h.2]
  | (k, s) :: P, h => simpa using (h.2.2.2.2.first_le.trans_lt h.2.1).ne'

theorem Stop.not_lt {cs cs' : List ℕ} {k k' : ℕ} {t t' e e' : ℝ} {R R' : List (ℕ × ℝ)}
    (h : Stop lam x G K b P cs k t e R) (h' : Stop lam x G K b Q cs' k' t' e' R')
    (hQ : Row x K b Q) : ¬ t < t' := fun hlt => by
  have h1 := h.none t' hlt (hQ.lt _ h'.mem)
  have h2 := h'.row.nil_iff.1 (h'.stop.resolve_right (not_not.2 h1))
  exact absurd h.row.first_le (not_le.2 (h2 ▸ hlt))

theorem num_not_lt (hx : ∀ i j, i < j → j ≤ N → x i < x j) (hP : Row x K b P) (hQ : Row x K b Q)
    (hK : K ≤ N) (sP : Signs x G P) (sQ : Signs x G Q) {k k' : ℕ} {t : ℝ} (h : (k, t) ∈ P)
    (h' : (k', t) ∈ Q) (h0 : t ≠ x 0) (hG : G t ≠ 0) : ¬ k < k' := fun hlt => by
  have a := (hP.mem _ h).2.2.1
  have b := (hQ.mem _ h').2.1
  have c := (hQ.mem _ h').1
  simp only at a b c
  have d : x (k + 1) ≤ x k' := by
    rcases (show k + 1 ≤ k' from hlt).eq_or_lt with e | e
    · rw [e]
    · exact (hx _ _ e (by omega)).le
  exact hG (le_antisymm ((sP _ h h0).2 (by simp only; linarith))
    ((sQ _ h' h0).1 (by simp only; linarith)))

/-- **Two rows with common forces have the same counts.** -/
theorem nums_eq (hl : 0 < lam) (hx : ∀ i j, i < j → j ≤ N → x i < x j) (hg : Generic lam x N)
    (hG : ∀ s, G s ≠ 0 → ∃ i ≤ N, s = x i) : ∀ (n : ℕ) (P Q : List (ℕ × ℝ)) (K : ℕ) (b : ℝ),
    P.length ≤ n → K ≤ N → (∃ j ≤ N, b = x j) → Row x K b P → Row x K b Q →
    (∀ s < b, dcost lam (ind s) K b P = G s) → (∀ s < b, dcost lam (ind s) K b Q = G s) →
    topE lam K b P = topE lam K b Q → Signs x G P → Signs x G Q → nums K P = nums K Q := by
  intro n
  induction n with
  | zero =>
    intro P Q K b hn _ _ hP hQ _ _ _ _ _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    rw [hQ.nil_iff.2 (hP.nil_iff.1 rfl)]
  | succ n ih =>
    intro P Q K b hn hK hb hP hQ fP fQ hE sP sQ
    by_cases h0 : P = []
    · rw [hQ.nil_iff.2 (hP.nil_iff.1 h0), h0]
    have h0' : Q ≠ [] := fun h => h0 (hP.nil_iff.2 (hQ.nil_iff.1 h))
    obtain ⟨cs, k, t, e, R, g⟩ := exists_stop hl hP h0 fP
    obtain ⟨cs', k', t', e', R', g'⟩ := exists_stop hl hQ h0' fQ
    obtain rfl : t = t' := le_antisymm (not_lt.1 (g'.not_lt g hP)) (not_lt.1 (g.not_lt g' hQ))
    have htb : t < b := hP.lt _ g.mem
    have ht : ∃ i ≤ N, t = x i := g.stop.elim (fun h => ⟨0, by omega, g.row.nil_iff.1 h⟩) (hG t)
    -- the chains agree
    obtain ⟨i, hi, rfl⟩ := ht
    obtain ⟨j, hj, rfl⟩ := hb
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ htb
    have c' := g'.chain
    rw [← hE] at c'
    obtain rfl := hg i hi j hj hij cs cs' g.pos g'.pos _ g.chain.chain c'.chain
    obtain rfl := (g.chain.det hl g.pos c').2
    rw [g.eq, g'.eq]
    congr 1
    by_cases hR : R = []
    · rw [hR, g'.row.nil_iff.2 (g.row.nil_iff.1 hR)]; rfl
    have hG' := g.stop.resolve_left hR
    have h1 : x i ≠ x 0 := fun h => hR (g.row.nil_iff.2 h)
    obtain rfl : k = k' := le_antisymm
      (not_lt.1 (num_not_lt hx hQ hP hK sQ sP g'.mem g.mem h1 hG'))
      (not_lt.1 (num_not_lt hx hP hQ hK sP sQ g.mem g'.mem h1 hG'))
    have h2 := mul_right_cancel₀ (div_pos (model_pos lam (x i)) hl).ne' (g.jump.trans g'.jump.symm)
    exact ih R R' k (x i) (by have := g.short; omega) ((hP.mem _ g.mem).1.le.trans hK) ⟨i, hi, rfl⟩
      g.row g'.row g.force g'.force (by linarith) (fun p hp => sP p (g.sub p hp))
      fun p hp => sQ p (g'.sub p hp)

/-! ## Almost all points are generic -/

theorem ae_generic (hl : 0 < lam) (N : ℕ) : ∀ᵐ x : Fin (N + 1) → ℝ, Generic lam (pad x) N := by
  have key (i j : Fin (N + 1)) (cs cs' : List ℕ) : ∀ᵐ x : Fin (N + 1) → ℝ, i ≠ j →
      (∀ c ∈ cs, 1 ≤ c) → (∀ c ∈ cs', 1 ≤ c) → cs ≠ cs' →
        ¬ ∃ E, Chain lam cs (model lam (x i)) (model lam (x j)) E ∧
          Chain lam cs' (model lam (x i)) (model lam (x j)) E := by
    by_cases h : i ≠ j ∧ (∀ c ∈ cs, 1 ≤ c) ∧ (∀ c ∈ cs', 1 ≤ c) ∧ cs ≠ cs'
    swap
    · exact .of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
    obtain ⟨hij, h2, h3, h4⟩ := h
    have h5 := (chain_goal lam hl cs cs' h2 h3 h4).preimage_of_injOn
      (f := model lam) (model_strictMono hl).injective.injOn
    have h6 : ∀ᵐ x : Fin (N + 1) → ℝ, ∀ q ∈ model lam ⁻¹' _, x i - x j ≠ q :=
      (ae_ball_iff h5).2 fun q _ => by
        rw [ae_iff]
        simp only [ne_eq, not_not]
        refine FreeCuts.null_of_shift (measurableSet_eq_fun
          ((measurable_pi_apply i).sub (measurable_pi_apply j)) measurable_const) i 1 0 ?_
        intro x hx t ht _ hx'
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hij]
          at hx hx'
        have : (0 : ℝ) < t := by exact_mod_cast ht
        linarith
    filter_upwards [h6] with x hx _ _ _ _ ⟨E, e1, e2⟩
    refine hx _ ?_ rfl
    have e : model lam (x i - x j) * model lam (x j) = model lam (x i) := by
      rw [model, model, model, ← Real.exp_add]; congr 1; ring
    exact ⟨model lam (x j), E, model_pos _ _, by rwa [e], by rwa [e]⟩
  have : ∀ᵐ x : Fin (N + 1) → ℝ, ∀ i j cs cs', i ≠ j →
      (∀ c ∈ cs, 1 ≤ c) → (∀ c ∈ cs', 1 ≤ c) → cs ≠ cs' →
        ¬ ∃ E, Chain lam cs (model lam (x i)) (model lam (x j)) E ∧
          Chain lam cs' (model lam (x i)) (model lam (x j)) E :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun cs => ae_all_iff.2 (key i j cs)
  filter_upwards [this] with x h i hi j hj hij cs cs' h1 h2 E e1 e2
  rw [pad_eq x hi, pad_eq x hj] at e1 e2
  by_contra hne
  exact h ⟨i, by omega⟩ ⟨j, by omega⟩ cs cs' (by simpa using hij) h1 h2 hne ⟨E, e1, e2⟩

end TameBins.Profile.Tie
