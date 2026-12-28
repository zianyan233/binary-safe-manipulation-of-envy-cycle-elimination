import Std

/- Local lemmas for the source-choice and fixed-order proofs. Agent indices start at zero.
   A rank is a topological numbering. No graph search is implemented. -/
namespace ECE

def Source {A : Type} (E : A → A → Prop) (x : A) : Prop :=
  ∀ y, ¬ E y x

/- If h alone holds a good and p has an edge to h, precisely h
   is excluded. The hypothesis on targets follows from emptiness. -/
theorem firstSources {A : Type} (E : A → A → Prop) (p h : A)
    (envy : E p h) (target : ∀ i j, E i j → j = h) :
    ∀ j, Source E j ↔ j ≠ h := by
  intro j
  constructor
  · intro src eq
    subst j
    exact src p envy
  · exact fun ne i e => ne (target i j e)

/- The threshold can be attained on both sides. Strict envy
   excludes ties. V need only carry the indicated order laws. -/
theorem locked {V A : Type} (le lt : V → V → Prop)
    (incompat : ∀ x y, le y x → ¬ lt x y)
    (refl : ∀ x, le x x)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (value : A → V) (threshold : V) (p : A)
    (own : le threshold (value p))
    (outside : ∀ j, j ≠ p → le (value j) threshold) :
    ∀ j, ¬ lt (value p) (value j) := by
  intro j
  apply incompat
  by_cases eq : j = p
  · subst j
    exact refl _
  · exact trans _ _ _ (outside j eq) own

/- An abstract sequence of additions or rotations. A loss would
   require an outgoing edge to the successor in a rotation. -/
theorem keepTarget {A : Type} (has : Nat → Prop) (edge : Nat → A → Prop)
    (start : has 0)
    (silent : ∀ t, has t → ∀ j, ¬ edge t j)
    (loss : ∀ t, has t → ¬ has (t+1) → ∃ j, edge t j) :
    ∀ t, has t := by
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    by_cases h : has (t+1)
    · exact h
    · obtain ⟨j, e⟩ := loss t ih h
      exact False.elim (silent t ih j e)

theorem otherSource {A : Type} (E : A → A → Prop) (rank : A → Nat)
    (topo : ∀ i j, E i j → rank i < rank j)
    (p : A) (silent : ∀ j, ¬ E p j) (q : A) (diff : q ≠ p) :
    ∃ j, j ≠ p ∧ Source E j := by
  suffices aux : ∀ b i, rank i < b → i ≠ p → ∃ j, j ≠ p ∧ Source E j from
    aux (rank q + 1) q (by omega) diff
  intro b
  induction b with
  | zero => intro i hi; omega
  | succ b ih =>
    intro i hi hne
    by_cases h : ∃ y, E y i
    · obtain ⟨y, hy⟩ := h
      have lt := topo y i hy
      exact ih y (by omega) (fun eq => silent i (eq ▸ hy))
    · exact ⟨i, hne, fun y hy => h ⟨y, hy⟩⟩

theorem lastExcluded {n : Nat} (E : Fin n → Fin n → Prop)
    (rank : Fin n → Nat) (topo : ∀ i j, E i j → rank i < rank j)
    (p q a : Fin n) (diff : q ≠ p) (last : p.val + 1 = n)
    (silent : ∀ j, ¬ E p j)
    (priority : ∀ j, Source E j → a.val ≤ j.val) : a ≠ p := by
  obtain ⟨j, hj, hs⟩ := otherSource E rank topo p silent q diff
  have le := priority j hs
  intro eq
  subst a
  exact hj (Fin.ext (by omega))

/- Empty bundles are never targets of strict envy. -/
theorem emptySource {A : Type} (v : A → A → Nat) (j : A)
    (empty : ∀ i, v i j = 0) :
    Source (fun x y => v x x < v x y) j := by
  intro i
  change ¬ v i i < v i j
  rw [empty i]
  omega

theorem staysEmpty (m : Nat) (empty chosen : Nat → Prop)
    (init : empty 0) (skip : ∀ t, t < m → empty t → ¬ chosen t)
    (step : ∀ t, t < m → empty t → ¬ chosen t → empty (t+1)) :
    empty m := by
  suffices h : ∀ t, t ≤ m → empty t from h m (by omega)
  intro t
  induction t with
  | zero => exact fun _ => init
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    exact step t (by omega) e (skip t (by omega) e)

/- A marked index is unavailable; the least unmarked one is selected.
   In the short instance marks record nonempty bundles. In the padded
   witness they record bundles containing a suffix good. -/
theorem forcedOrder (n r : Nat) (hr : r ≤ n)
    (marked : Nat → Nat → Prop) (pick : Nat → Nat)
    (init : ∀ i, i < n → ¬ marked 0 i)
    (valid : ∀ t, t < r → pick t < n)
    (fresh : ∀ t, t < r → ¬ marked t (pick t))
    (least : ∀ t, t < r → ∀ i, i < n → ¬ marked t i → pick t ≤ i)
    (update : ∀ t, t < r → ∀ i, i < n →
      (marked (t+1) i ↔ marked t i ∨ i = pick t)) :
    ∀ t, t < r → pick t = t := by
  have choose : ∀ t, t < r → (∀ i, i < n → (marked t i ↔ i < t)) →
      pick t = t := by
    intro t ht inv
    have lo : ¬ pick t < t := fun lt => fresh t ht ((inv _ (valid t ht)).mpr lt)
    have hi := least t ht t (by omega)
      (fun h => Nat.lt_irrefl t ((inv t (by omega)).mp h))
    omega
  have inv : ∀ t, t ≤ r → ∀ i, i < n → (marked t i ↔ i < t) := by
    intro t
    induction t with
    | zero =>
      intro _ i hi
      exact ⟨fun h => False.elim (init i hi h), fun h => by omega⟩
    | succ t ih =>
      intro ht i hi
      have old := ih (by omega)
      rw [update t (by omega) i hi, old i hi, choose t (by omega) old]
      omega
  exact fun t ht => choose t ht (inv t (by omega))

/- Utility is the indicator of receiving the final good. -/
theorem safeGain {P : Type} (truth lie : P → Nat)
    (unit : ∀ x, truth x ≤ 1)
    (cases : (∀ x, truth x = 0) ∨ (∀ x, lie x = 1))
    (w : P) (loss : truth w = 0) (win : lie w = 1) :
    (∀ x, truth x ≤ lie x) ∧ (∃ x, truth x < lie x) := by
  refine ⟨?_, w, by omega⟩
  intro x
  rcases cases with h | h
  · rw [h x]; omega
  · rw [h x]; exact unit x

#print axioms firstSources
#print axioms locked
#print axioms keepTarget
#print axioms otherSource
#print axioms lastExcluded
#print axioms emptySource
#print axioms staysEmpty
#print axioms forcedOrder
#print axioms safeGain
end ECE
