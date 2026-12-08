import Mathlib

open scoped BigOperators

abbrev SquareOrnament.Positions (p : ℕ) := Fin p × Fin 4

/-- An arc goes to the cyclic successor in the same copy of the square. -/
def SquareOrnament.cycles (p : ℕ) : Digraph (SquareOrnament.Positions p) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

open Classical in
/-- The weight is the incoming label sum minus the outgoing label sum. -/
noncomputable def SquareOrnament.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (x : V) : ℤ :=
  (∑ y, if y ∈ {y | G.Adj y x} then g y else 0) -
    (∑ y, if y ∈ {y | G.Adj x y} then g y else 0)

def SquareOrnament.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ x : V, SquareOrnament.weight G g x = (k : ℤ)

/-- The weighted sum at shift zero, keeping both internal arc sets. -/
noncomputable def SquareOrnament.join {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => SquareOrnament.weight H h x = -g v
    | .inr x, .inl v => SquareOrnament.weight H h x = g v

open Classical in
/-- The distinct base vertices incident to at least one cross arc. -/
noncomputable def SquareOrnament.attachmentNodes {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  Finset.univ.filter fun v => ∃ x,
    (SquareOrnament.join G g H h).Adj (.inl v) (.inr x) ∨
    (SquareOrnament.join G g H h).Adj (.inr x) (.inl v)

/-- The ornament labels run from n + 1 through n + 4p, where n is the base order. -/
def SquareOrnament.Attachable {V : Type} [Fintype V] (G : Digraph V)
    (g : V → ℤ) (s p : ℕ) : Prop :=
  ∃ h : SquareOrnament.Positions p → ℤ,
    let H := SquareOrnament.cycles p
    Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card V : ℤ) + 1)
        ((Fintype.card V : ℤ) + Fintype.card (SquareOrnament.Positions p))) ∧
    (∀ x, SquareOrnament.weight H h x = 0 ∨ ∃ v, |SquareOrnament.weight H h x| = g v) ∧
    Std.Asymm (SquareOrnament.join G g H h).Adj ∧
    SquareOrnament.IsDDMLabeling (SquareOrnament.join G g H h) (Sum.elim g h) ∧
    (SquareOrnament.attachmentNodes G g H h).card = s

def SquareOrnament.feasibleCounts (s : ℕ) : Set ℕ :=
  {p | ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ),
    Std.Asymm G.Adj ∧ SquareOrnament.IsDDMLabeling G g ∧
      SquareOrnament.Attachable G g s p}

/-- Question 1.9 at length four, with the criterion for each given labeled base. -/
def wishpool_target_prop : Prop :=
  ∀ s : ℕ, 0 < s →
    IsLeast (SquareOrnament.feasibleCounts s) s ∧
      (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
        Std.Asymm G.Adj → SquareOrnament.IsDDMLabeling G g →
          ∀ p : ℕ, SquareOrnament.Attachable G g s p ↔ s ≤ p ∧ s ≤ Fintype.card V)
