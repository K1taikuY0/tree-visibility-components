import Std

/-!
Local counting rules for the reduced subtrees in the tree-layer formula.

Every child position is either unused or carries one rooted subtree.
The list entries in an inventory remain distinct choices even when
they have equal degree classes and leaf counts.
-/

namespace TreeLayerCounting

inductive DegreeClass where
  | leaf
  | line
  | branch
  deriving DecidableEq, Repr

structure ChildChoice where
  degree : DegreeClass
  leaves : Nat
  deriving DecidableEq, Repr

abbrev Slots := List (Option ChildChoice)
abbrev Inventory := List (List ChildChoice)

def assignments : Inventory → List Slots
  | [] => [[]]
  | choices :: rest =>
      let tails := assignments rest
      tails.map (none :: ·) ++ choices.flatMap (fun c => tails.map (some c :: ·))

def chosen (slots : Slots) : List ChildChoice :=
  slots.filterMap id

def totalLeaves (children : List ChildChoice) : Nat :=
  (children.map ChildChoice.leaves).sum

def nonLeaf (child : ChildChoice) : Bool := child.degree != .leaf

def childBranches (child : ChildChoice) : Bool := child.degree == .branch

/-- Reference rule at a selected node whose parent edge is present. -/
def withParent (children : List ChildChoice) : Option ChildChoice :=
  match children with
  | [] => some ⟨.leaf, 1⟩
  | [child] => if nonLeaf child then some ⟨.line, child.leaves⟩ else none
  | _ :: _ :: _ => some ⟨.branch, totalLeaves children⟩

/-- Reference rule at the topmost vertex of a connected subtree. -/
def atTop (children : List ChildChoice) : Option Nat :=
  match children with
  | [] => none
  | [child] => if childBranches child then some (1 + child.leaves) else none
  | [x, y] => if nonLeaf x && nonLeaf y then some (x.leaves + y.leaves) else none
  | _ :: _ :: _ :: _ => some (totalLeaves children)

structure Summary where
  arms : Nat
  leaves : Nat
  allNonLeaf : Bool
  allBranch : Bool
  deriving DecidableEq, Repr

def emptySummary : Summary := ⟨0, 0, true, true⟩

def includeChild (child : ChildChoice) (s : Summary) : Summary :=
  ⟨s.arms + 1, child.leaves + s.leaves, nonLeaf child && s.allNonLeaf,
    childBranches child && s.allBranch⟩

def describe (children : List ChildChoice) : Summary :=
  ⟨children.length, totalLeaves children, children.all nonLeaf, children.all childBranches⟩

def summaries : Inventory → List Summary
  | [] => [emptySummary]
  | choices :: rest =>
      let tails := summaries rest
      tails ++ choices.flatMap (fun child => tails.map (includeChild child))

theorem summarize_cons (child : ChildChoice) (rest : List ChildChoice) :
    describe (child :: rest) = includeChild child (describe rest) := by
  simp [describe, includeChild, totalLeaves, Nat.succ_eq_add_one]

/-- The grouped recurrence accounts for every slot assignment, with multiplicity. -/
theorem summaries_correct (inventory : Inventory) :
    summaries inventory = (assignments inventory).map (fun slots => describe (chosen slots)) := by
  induction inventory with
  | nil => rfl
  | cons choices rest ih =>
    simp [assignments, summaries, ih, List.map_flatMap, List.map_map,
      Function.comp_def, chosen, summarize_cons]

def parentDecision (s : Summary) : Option ChildChoice :=
  match s.arms with
  | 0 => some ⟨.leaf, 1⟩
  | 1 => if s.allNonLeaf then some ⟨.line, s.leaves⟩ else none
  | _ + 2 => some ⟨.branch, s.leaves⟩

def topDecision (s : Summary) : Option Nat :=
  match s.arms with
  | 0 => none
  | 1 => if s.allBranch then some (1 + s.leaves) else none
  | 2 => if s.allNonLeaf then some s.leaves else none
  | _ + 3 => some s.leaves

theorem parent_decision_correct (children : List ChildChoice) :
    parentDecision (describe children) = withParent children := by
  cases children with
  | nil => rfl
  | cons x tail =>
    cases tail <;> simp [parentDecision, describe, withParent, totalLeaves]

theorem top_decision_correct (children : List ChildChoice) :
    topDecision (describe children) = atTop children := by
  cases children with
  | nil => rfl
  | cons x tail =>
    cases tail with
    | nil => simp [topDecision, describe, atTop, totalLeaves]
    | cons y rest =>
      cases rest <;> simp [topDecision, describe, atTop, totalLeaves]

theorem node_recurrence (inventory : Inventory) :
    ((summaries inventory).filterMap parentDecision =
      (assignments inventory).filterMap (fun s => withParent (chosen s))) ∧
    ((summaries inventory).filterMap topDecision =
      (assignments inventory).filterMap (fun s => atTop (chosen s))) := by
  simp [summaries_correct, List.filterMap_map, Function.comp_def,
    parent_decision_correct, top_decision_correct]

/-!
The counting step uses the published component-product theorem to
identify each component by its tuple of occupied pendant subtrees.
The following lemma expresses why selecting one root per tuple counts
the components. The reachability of the anchor and the constancy of the
tuple are hypotheses furnished by that theorem.
-/

theorem component_key_iff {State Key : Type}
    (sameComponent : State → State → Prop)
    (symmetric : ∀ {x y}, sameComponent x y → sameComponent y x)
    (transitive : ∀ {x y z}, sameComponent x y → sameComponent y z → sameComponent x z)
    (key : State → Key) (anchor : Key → State)
    (reachesAnchor : ∀ x, sameComponent x (anchor (key x)))
    (keyInvariant : ∀ {x y}, sameComponent x y → key x = key y)
    (x y : State) :
    sameComponent x y ↔ key x = key y := by
  constructor
  · exact keyInvariant
  · intro same
    have hx := reachesAnchor x
    rw [same] at hx
    exact transitive hx (symmetric (reachesAnchor y))

/-- The component theorem presents the configurations in each layer
as a disjoint union of products. Any factorwise anchor therefore
selects exactly one configuration per component. -/
def IsCanonical {State Key : Type} (key : State → Key) (anchor : Key → State)
    (x : State) : Prop := x = anchor (key x)

theorem unique_canonical {State Key : Type}
    (sameComponent : State → State → Prop)
    (key : State → Key) (anchor : Key → State)
    (reachesAnchor : ∀ x, sameComponent x (anchor (key x)))
    (keyInvariant : ∀ {x y}, sameComponent x y → key x = key y)
    (x : State) :
    ∃ y, sameComponent x y ∧ IsCanonical key anchor y ∧
      ∀ z, sameComponent x z → IsCanonical key anchor z → z = y := by
  have reachable := reachesAnchor x
  have stableKey := keyInvariant reachable
  refine ⟨anchor (key x), reachable, ?_, ?_⟩
  · exact congrArg anchor stableKey
  · intro z hz canonical
    exact canonical.trans (congrArg anchor (keyInvariant hz).symm)

#print axioms node_recurrence
#print axioms component_key_iff
#print axioms unique_canonical

end TreeLayerCounting
