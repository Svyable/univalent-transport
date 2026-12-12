# UnivalentTransport

Structure transport along an **explicit** equivalence, in core-only Lean.
Transport is data, not equality.

Core-only Lean 4.36.0, no Mathlib dependency (core Lean has no `Equiv` —
that is Mathlib/Std — so this file defines its own). Build:

```sh
lean -DwarningAsError=true UnivalentTransport.lean
python3 check.py && python3 -O check.py
```

## Certified core

- `Equiv.refl / symm / trans` — own equivalence structure with round-trip
  laws; `toFun_injective`, `toFun_surjective`, `invFun_injective`
- `transportPred` — predicate transport by precomposition with `invFun`;
  `transportPred_apply_toFun`, `transportPred_forall`,
  `transportPred_exists`
- `transportPred_symm_roundtrip / transportPred_roundtrip_symm` — round trip
  recovers the predicate; `transportPred_trans` — composition of transports
  is transport along the composite
- `transportOp` — binary-operation transport by conjugation;
  `transportOp_assoc`, `transportOp_comm`, `transportOp_left_id` —
  structure is preserved; op round-trip and composition
- `map_toFun_length`, `mem_map_toFun_iff`, `countSat_transport` — list
  length, membership, and decidable counts are preserved exactly
  (finiteness witnesses transport)
- `transport_depends_on_equiv` — refl vs swap on `Bool` transport the same
  predicate differently: transport depends on the chosen equivalence, not
  merely on the two types
- Falsifier: `const_map_no_left_inverse`, `const_roundtrip_fails`,
  `naive_transport_const_loses` — a non-bijective (constant) map has no
  left inverse, its round trip fails, and naive transport along it loses
  information. The `Equiv` round-trip laws are exactly what rule this out.
- Boundary: `transportPred_refl`, `transportOp_refl`, `countSat_nil` —
  identity-equivalence transport is the identity.

Axiom audits are printed at the end of `UnivalentTransport.lean`
(standard axioms only: propext, Classical.choice, Quot.sound).

## Scope / kill list

Killed, explicitly not claimed:

- **Univalence as an axiom** (`α ≃ β → α = β`): not in Lean's kernel;
  adding it would be a custom axiom, which is forbidden here. Nothing in
  this repo derives or assumes equality of types from an equivalence.
- Self-referential universes / `Type : Type`.
- HoTT path computation (paths as equivalences, `transport` along identity
  proofs, higher inductive types).

What remains is the tractable, honest core: given explicit equivalence
data, predicates, operations, and counts transport, round-trip, and
compose — and without bijectivity, they provably do not.
