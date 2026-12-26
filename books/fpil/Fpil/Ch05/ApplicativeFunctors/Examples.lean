import Fpil.Ch05.ApplicativeFunctors.Basic
open «5.1. Structures and Inheritance»
/-!
# 5.2. Applicative Functors — Examples

Examples and experiments around the definitions in `Basic`.
-/
namespace «5.2. Applicative Functors».Example

/-- info: instAlternativeOption.toApplicative -/
#guard_msgs in
#synth Applicative Option

/--
info: @[instance_reducible] def instAlternativeOption.{u_1} : Alternative Option :=
{ toApplicative := instMonadOption.toApplicative, failure := fun {α} => none, orElse := fun {α} => Option.orElse }
-/
#guard_msgs in
#print instAlternativeOption

/--
info: @[instance_reducible] def instMonadOption.{u_1} : Monad Option :=
{ toFunctor := instFunctorOption, pure := fun {α} => some,
  seq := fun {α β} f x => (fun {α β} => Option.bind) f fun y => y <$> x (),
  seqLeft := fun {α β} x y =>
    (fun {α β} => Option.bind) x fun a => (fun {α β} => Option.bind) (y ()) fun x => (fun {α} => some) a,
  seqRight := fun {α β} x y => (fun {α β} => Option.bind) x fun x => y (), bind := fun {α β} => Option.bind }
-/
#guard_msgs in
#print instMonadOption

structure Pair (α β : Type) : Type where
  first : α
  second : β

instance : Functor (Pair α) where
  map f x := ⟨x.first, f x.second⟩

section
variable {x : α} {y : β}

theorem Pair.map_const : Functor.mapConst = (Functor.map : (α_1 → β) → Pair α α_1 → Pair α β) ∘ Function.const α_1 := by rfl
theorem Pair.id_map (x : Pair α β) : id <$> x = x := rfl
theorem Pair.comp_map : ∀ {α_1 β γ : Type} (g : α_1 → β) (h : β → γ) (x : Pair α α_1), (h ∘ g) <$> x = h <$> g <$> x := by
  intro _ _ _ _ _ _
  rfl

instance : LawfulFunctor (Pair α) where
  map_const := Pair.map_const
  id_map := Pair.id_map
  comp_map := Pair.comp_map

end

structure RawInput where
  name : String
  birthYear : String

structure Subtype' {α : Type} (p : α → Prop) where
  val : α
  property : p val

def FastPos : Type := {x : Nat // x > 0}

def one : FastPos := ⟨1, by decide⟩

/-- info: 1 -/
#guard_msgs in
#eval one.val

instance : OfNat FastPos (n + 1) where
  ofNat := ⟨n + 1, by simp only [gt_iff_lt, Nat.zero_lt_succ]⟩

/-- info: ite.{u} {α : Sort u} (c : Prop) [h : Decidable c] (t e : α) : α -/
#guard_msgs in
#check ite
/-- info: boolToProp -/
#guard_msgs in
#synth Coe Bool Prop
/--
info: @[instance_reducible] def boolToProp : Coe Bool Prop :=
{ coe := fun b => b = true }
-/
#guard_msgs in
#print boolToProp
/-- info: dite.{u} {α : Sort u} (c : Prop) [h : Decidable c] (t : c → α) (e : ¬c → α) : α -/
#guard_msgs in
#check dite

def Nat.asFastPos? (n : Nat) : Option FastPos :=
  if h : n > 0 then
    some ⟨n, h⟩
  else none

structure CheckedInput (thisYear : Nat) : Type where
  name : {n : String // n ≠ ""}
  birthYear : {y : Nat // y > 1900 ∧ y ≤ thisYear}

structure NonEmptyList (α : Type) where
  head : α
  tail : List α
  deriving Repr

inductive Validate (ε α : Type) : Type where
  | ok (input : α)
  | errors (errs : NonEmptyList ε)

instance : Functor (Validate ε) where
  map f
   | .ok x => .ok (f x)
   | .errors errs => .errors errs

end «5.2. Applicative Functors».Example
