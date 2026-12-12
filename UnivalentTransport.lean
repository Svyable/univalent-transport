/-!
# UnivalentTransport

Structure transport along an *explicit* equivalence, in core-only Lean.

Transport here is data: an `Equiv α β` is a pair of functions with
round-trip laws, and a predicate / operation / decidable count on `α`
is moved to `β` by precomposition (resp. conjugation) with that data.

This is deliberately **not** univalence.  Nothing here asserts
`α ≃ β → α = β`, no such axiom is added (it is not in Lean's kernel and
a custom axiom would be exactly the forbidden move), and
`transport_depends_on_equiv` below shows transport genuinely depends on
the chosen equivalence, not merely on the two types.
-/

namespace UnivalentTransport

/-- An explicit equivalence: functions both ways with round-trip laws.
Defined here because core Lean has no `Equiv` (that is Mathlib/Std). -/
structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

namespace Equiv

/-- The identity equivalence (boundary case). -/
def refl (α : Type) : Equiv α α where
  toFun := id
  invFun := id
  left_inv := fun _a => rfl
  right_inv := fun _b => rfl

/-- Swap the two directions. -/
def symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Compose equivalences. -/
def trans {α β γ : Type} (e : Equiv α β) (f : Equiv β γ) : Equiv α γ where
  toFun := f.toFun ∘ e.toFun
  invFun := e.invFun ∘ f.invFun
  left_inv := fun a => by simp [e.left_inv, f.left_inv]
  right_inv := fun c => by simp [e.right_inv, f.right_inv]

theorem toFun_injective {α β : Type} (e : Equiv α β) :
    ∀ a₁ a₂, e.toFun a₁ = e.toFun a₂ → a₁ = a₂ := by
  intro a₁ a₂ h
  have h' := congrArg e.invFun h
  rwa [e.left_inv, e.left_inv] at h'

theorem toFun_surjective {α β : Type} (e : Equiv α β) :
    ∀ b, ∃ a, e.toFun a = b :=
  fun b => ⟨e.invFun b, e.right_inv b⟩

theorem invFun_injective {α β : Type} (e : Equiv α β) :
    ∀ b₁ b₂, e.invFun b₁ = e.invFun b₂ → b₁ = b₂ :=
  e.symm.toFun_injective

@[simp] theorem refl_toFun (α : Type) (a : α) : (refl α).toFun a = a := rfl

@[simp] theorem symm_toFun {α β : Type} (e : Equiv α β) (b : β) :
    e.symm.toFun b = e.invFun b := rfl

@[simp] theorem symm_invFun {α β : Type} (e : Equiv α β) (a : α) :
    e.symm.invFun a = e.toFun a := rfl

@[simp] theorem trans_toFun {α β γ : Type} (e : Equiv α β) (f : Equiv β γ)
    (a : α) : (e.trans f).toFun a = f.toFun (e.toFun a) := rfl

@[simp] theorem trans_invFun {α β γ : Type} (e : Equiv α β) (f : Equiv β γ)
    (c : γ) : (e.trans f).invFun c = e.invFun (f.invFun c) := rfl

/-- Composition is associative at the level of the forward map. -/
theorem trans_assoc_toFun {α β γ δ : Type}
    (e : Equiv α β) (f : Equiv β γ) (g : Equiv γ δ) (a : α) :
    ((e.trans f).trans g).toFun a = (e.trans (f.trans g)).toFun a := rfl

/-- Double symmetry returns the original forward map. -/
theorem symm_symm_toFun {α β : Type} (e : Equiv α β) (a : α) :
    e.symm.symm.toFun a = e.toFun a := rfl

end Equiv

/-! ## Transport of predicates -/

/-- Transport a predicate along an arbitrary chosen backward map.
No laws are assumed here; the `Equiv` version below supplies them.
Keeping this separate is what makes the falsifier statable. -/
def transportAlongMap {α β : Type} (g : β → α) (P : α → Prop) : β → Prop :=
  fun b => P (g b)

/-- Transport a predicate along an equivalence, by precomposition
with the inverse map. -/
def transportPred {α β : Type} (e : Equiv α β) (P : α → Prop) : β → Prop :=
  transportAlongMap e.invFun P

theorem transportPred_apply_toFun {α β : Type} (e : Equiv α β)
    (P : α → Prop) (a : α) :
    transportPred e P (e.toFun a) ↔ P a := by
  simp [transportPred, transportAlongMap, e.left_inv]

/-- Boundary control: transport along the identity equivalence is `id`. -/
theorem transportPred_refl (α : Type) (P : α → Prop) :
    transportPred (Equiv.refl α) P = P := rfl

/-- Round trip: transporting there and back recovers the predicate. -/
theorem transportPred_symm_roundtrip {α β : Type} (e : Equiv α β)
    (P : α → Prop) :
    transportPred e.symm (transportPred e P) = P := by
  funext a
  simp [transportPred, transportAlongMap, e.left_inv]

theorem transportPred_roundtrip_symm {α β : Type} (e : Equiv α β)
    (Q : β → Prop) :
    transportPred e (transportPred e.symm Q) = Q := by
  funext b
  simp [transportPred, transportAlongMap, e.right_inv]

/-- Composition of transports is transport along the composite. -/
theorem transportPred_trans {α β γ : Type} (e : Equiv α β) (f : Equiv β γ)
    (P : α → Prop) :
    transportPred (e.trans f) P = transportPred f (transportPred e P) := rfl

/-- Transport preserves universal quantification. -/
theorem transportPred_forall {α β : Type} (e : Equiv α β) (P : α → Prop) :
    (∀ b, transportPred e P b) ↔ ∀ a, P a := by
  constructor
  · intro h a
    exact (transportPred_apply_toFun e P a).mp (h (e.toFun a))
  · intro h b
    exact h (e.invFun b)

/-- Transport preserves existential quantification. -/
theorem transportPred_exists {α β : Type} (e : Equiv α β) (P : α → Prop) :
    (∃ b, transportPred e P b) ↔ ∃ a, P a := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨e.invFun b, hb⟩
  · rintro ⟨a, ha⟩
    exact ⟨e.toFun a, (transportPred_apply_toFun e P a).mpr ha⟩

/-! ## Transport of structure (a binary operation) -/

/-- Transport a binary operation by conjugation with the equivalence. -/
def transportOp {α β : Type} (e : Equiv α β) (op : α → α → α) : β → β → β :=
  fun x y => e.toFun (op (e.invFun x) (e.invFun y))

theorem transportOp_apply_toFun {α β : Type} (e : Equiv α β)
    (op : α → α → α) (a₁ a₂ : α) :
    transportOp e op (e.toFun a₁) (e.toFun a₂) = e.toFun (op a₁ a₂) := by
  simp [transportOp, e.left_inv]

/-- Boundary control: identity transport of an operation is the operation. -/
theorem transportOp_refl (α : Type) (op : α → α → α) :
    transportOp (Equiv.refl α) op = op := rfl

/-- Round trip for operations. -/
theorem transportOp_symm_roundtrip {α β : Type} (e : Equiv α β)
    (op : α → α → α) :
    transportOp e.symm (transportOp e op) = op := by
  funext a₁ a₂
  simp [transportOp, e.left_inv]

/-- Composition of operation transports. -/
theorem transportOp_trans {α β γ : Type} (e : Equiv α β) (f : Equiv β γ)
    (op : α → α → α) :
    transportOp (e.trans f) op = transportOp f (transportOp e op) := by
  funext x y
  simp [transportOp]

/-- Transport preserves associativity. -/
theorem transportOp_assoc {α β : Type} (e : Equiv α β) (op : α → α → α)
    (h : ∀ a₁ a₂ a₃, op (op a₁ a₂) a₃ = op a₁ (op a₂ a₃)) :
    ∀ x y z, transportOp e op (transportOp e op x y) z
      = transportOp e op x (transportOp e op y z) := by
  intro x y z
  simp [transportOp, e.left_inv, h]

/-- Transport preserves commutativity. -/
theorem transportOp_comm {α β : Type} (e : Equiv α β) (op : α → α → α)
    (h : ∀ a₁ a₂, op a₁ a₂ = op a₂ a₁) :
    ∀ x y, transportOp e op x y = transportOp e op y x := by
  intro x y
  simp [transportOp, h]

/-- Transport preserves a left identity element (moved along `toFun`). -/
theorem transportOp_left_id {α β : Type} (e : Equiv α β) (op : α → α → α)
    (u : α) (h : ∀ a, op u a = a) :
    ∀ x, transportOp e op (e.toFun u) x = x := by
  intro x
  simp [transportOp, e.left_inv, h, e.right_inv]

/-! ## Transport preserves counts / finiteness witnesses -/

/-- Transport a decidable predicate (as a `Bool` test). -/
def transportBool {α β : Type} (e : Equiv α β) (P : α → Bool) : β → Bool :=
  fun b => P (e.invFun b)

/-- How many elements of a list pass a decidable test. -/
def countSat {α : Type} (P : α → Bool) (xs : List α) : Nat :=
  (xs.filter P).length

/-- Mapping a list along an equivalence preserves its length:
a finiteness witness (the list itself) transports. -/
theorem map_toFun_length {α β : Type} (e : Equiv α β) (xs : List α) :
    (xs.map e.toFun).length = xs.length :=
  List.length_map _

/-- Membership transports: `b` is in the mapped list iff its preimage
is in the original list. -/
theorem mem_map_toFun_iff {α β : Type} (e : Equiv α β) (xs : List α) (b : β) :
    b ∈ xs.map e.toFun ↔ e.invFun b ∈ xs := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    rwa [e.left_inv]
  · intro h
    apply List.mem_map.mpr
    exact ⟨e.invFun b, h, e.right_inv b⟩

/-- Decidable counts are preserved exactly under transport. -/
theorem countSat_transport {α β : Type} (e : Equiv α β) (P : α → Bool)
    (xs : List α) :
    countSat (transportBool e P) (xs.map e.toFun) = countSat P xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hP : P a = true
    · simp [countSat, transportBool, e.left_inv, hP]
      exact ih
    · have hP' : P a = false := by
        cases h : P a with
        | false => rfl
        | true => exact absurd h hP
      simp [countSat, transportBool, e.left_inv, hP']
      exact ih

/-- Boundary control: identity transport preserves counts trivially,
and the empty list is a fixed point of every transport. -/
theorem countSat_nil {α β : Type} (e : Equiv α β) (P : α → Bool) :
    countSat (transportBool e P) (([] : List α).map e.toFun) = 0 := rfl

/-! ## Transport is data, not equality -/

/-- The swap equivalence on `Bool`. -/
def swapBool : Equiv Bool Bool where
  toFun := fun b => !b
  invFun := fun b => !b
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun b => by cases b <;> rfl

/-- Two equivalences between the *same* types transport the same
predicate to different predicates.  So transport cannot be recovered
from the types alone: the equivalence is essential data, and no
univalence-style "equality of types does the work" is happening here. -/
theorem transport_depends_on_equiv :
    transportPred (Equiv.refl Bool) (fun b => b = true)
      ≠ transportPred swapBool (fun b => b = true) := by
  intro h
  have h' := congrFun h true
  simp [transportPred, transportAlongMap, swapBool] at h'
  exact Bool.noConfusion h'

/-- Positive control: swap transport moves `· = true` to `· = false`. -/
theorem transportPred_swapBool (b : Bool) :
    transportPred swapBool (fun x => x = true) b ↔ b = false := by
  cases b <;> simp [transportPred, transportAlongMap, swapBool]

/-! ## Falsifier: a non-bijective map breaks round-trip transport -/

/-- The constant map `Bool → Bool` has no left inverse at all:
there is no backward map making the round trip the identity. -/
theorem const_map_no_left_inverse :
    ¬ ∃ g : Bool → Bool, ∀ a, g ((fun _b : Bool => true) a) = a := by
  rintro ⟨g, h⟩
  have h₁ := h true
  have h₂ := h false
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- Consequently naive transport along a constant "inverse" loses
information: the predicate `· = false` holds at `false`, but its naive
transport along the constant map fails at the image of `false`.
The `Equiv` round-trip laws are exactly what rule this out. -/
theorem naive_transport_const_loses :
    ¬ (transportAlongMap (fun _b : Bool => true) (fun a => a = false)
        ((fun _b : Bool => true) false) ↔ (false = false)) := by
  simp [transportAlongMap]

/-- And the round-trip identity itself fails for the constant pair. -/
theorem const_roundtrip_fails :
    ¬ ∀ a : Bool, (fun _b : Bool => true) ((fun _b : Bool => true) a) = a := by
  intro h
  have h' := h false
  simp only [] at h'
  exact Bool.noConfusion h'

end UnivalentTransport

#print axioms UnivalentTransport.transportPred_symm_roundtrip
#print axioms UnivalentTransport.transportPred_trans
#print axioms UnivalentTransport.transportOp_assoc
#print axioms UnivalentTransport.countSat_transport
#print axioms UnivalentTransport.transport_depends_on_equiv
#print axioms UnivalentTransport.const_map_no_left_inverse
