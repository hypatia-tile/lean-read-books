import Fpil.Ch04.ArithmeticInMonads.Basic
open «4.1. One API, Many Applications»
open «4.2. The Monad Type Class»
open «4.3. Example: Arithmetic in Monads»
/-!
# 4.3. Example: Arithmetic in Monads — Exercise 4.3.3.4.1: Checking Contracts

<https://lean-lang.org/functional_programming_in_lean/Monads/Example___-Arithmetic-in-Monads/>

Check the monad contract for `State σ` and `Except ε`.
-/
namespace «4.3. Example: Arithmetic in Monads».Exercises.CheckingContracts

def State (σ : Type) (α : Type) : Type := σ → σ × α

def State.map (f : α → β) (s : State σ α) : State σ β :=
  fun st => let (st, a) := s st; (st, f a)

instance : Functor (State σ) where
  map := State.map

def State.pure (x : α) : State σ α :=
  fun st => (st, x)

def State.seq (f : State σ (α → β)) (s : Unit → State σ α) : State σ β :=
  fun st => let (st, f) := f st; let (st, s) := s () st; (st, f s)

instance : Applicative (State σ) where
  pure := State.pure
  seq := State.seq

def State.bind (s : State σ α) (f : α → State σ β) : State σ β :=
  fun st => let (st, s) := s st; f s st

instance : Monad (State σ) where
  bind := State.bind

theorem State.id_map (x : State σ α) : id <$> x = x := rfl

theorem State.comp_map (g : α → β) (h : β → γ) (x : State σ α) :
    (h ∘ g) <$> x = h <$> g <$> x := by rfl

instance : LawfulFunctor (State σ) where
  map_const := rfl
  id_map := State.id_map
  comp_map := State.comp_map

theorem State.seqLeft_eq (x : State σ α) (y : State σ β) : x <* y = Function.const β <$> x <*> y := rfl

theorem State.seqRight_eq (x : State σ α) (y : State σ β) : x *> y = Function.const α id <$> x <*> y := rfl

theorem State.pure_seq (g : α → β) (x : State σ α) : pure g <*> x = g <$> x := rfl

theorem State.map_pure (g : α → β) (x : α) : g <$> (pure x : State σ α) = pure (g x) := rfl

theorem State.seq_pure (g : State σ (α → β)) (x : α) : g <*> pure x = (fun h => h x) <$> g := rfl

theorem State.seq_assoc (x : State σ α) (g : State σ (α → β)) (h : State σ (β → γ)) : h <*> (g <*> x) = Function.comp <$> h <*> g <*> x := rfl

instance : LawfulApplicative (State σ) where
  seqLeft_eq := State.seqLeft_eq
  seqRight_eq := State.seqRight_eq
  pure_seq := State.pure_seq
  map_pure := State.map_pure
  seq_pure := State.seq_pure
  seq_assoc := State.seq_assoc

theorem State.bind_pure_comp (f : α → β) (x : State σ α) : (do let a ← x; pure (f a)) = f <$> x := rfl

theorem State.bind_map (f : State σ (α → β)) (x : State σ α) : (do let x_1 ← f; x_1 <$> x) = f <*> x := rfl

theorem State.pure_bind (x : α) (f : α → State σ β) : pure x >>= f = f x := rfl

theorem State.bind_assoc (x : State σ α) (f : α → State σ β) (g : β → State σ γ) : x >>= f >>= g = x >>= fun x => f x >>= g := rfl

/--
info: theorem LawfulMonad.bind_assoc.{u, v} : ∀ {m : Type u → Type v} {inst : Monad m} [self : LawfulMonad m] {α β γ : Type u}
  (x : m α) (f : α → m β) (g : β → m γ), x >>= f >>= g = x >>= fun x => f x >>= g :=
fun m {inst} [self : LawfulMonad m] => self.5
-/
#guard_msgs in
#print LawfulMonad.bind_assoc

instance : LawfulMonad (State σ) where
  bind_pure_comp := State.bind_pure_comp
  bind_map := State.bind_map
  pure_bind := State.pure_bind
  bind_assoc := State.bind_assoc

inductive Except (ε : Type) (α : Type) where
  | error (e : ε)
  | ok (a : α)

def Except.bind {ε α : Type} (x : Except ε α) (f : α → Except ε β) : Except ε β :=
  match x with
  | error e => error e
  | ok x => f x

def Except.map {ε α β : Type} (f : α → β) (x : Except ε α) : Except ε β :=
  match x with
  | error e => error e
  | ok x => ok (f x)

def Except.seq (f : Except ε (α → β)) (x : Unit → Except ε α) : Except ε β :=
  match f, x () with
  | error e, _ | _, error e => error e
  | ok f, ok x => ok (f x)

instance : Functor (Except ε) where
  map := Except.map

instance : Applicative (Except ε) where
  pure := Except.ok
  seq := Except.seq

instance : Monad (Except ε) where
  bind := Except.bind

theorem Except.id_map {ε α : Type} (x : Except ε α) : id <$> x = x := by
  cases x <;> rfl

theorem Except.comp_map {ε α : Type} (g : α → β) (h : β → γ) (x : Except ε α) : (h ∘ g) <$> x = h <$> g <$> x := by
  cases x <;> rfl

instance : LawfulFunctor (Except ε) where
  map_const := rfl
  id_map := Except.id_map
  comp_map := Except.comp_map

theorem Except.seqLeft_eq (x : Except ε α) (y : Except ε β) : x <* y = Function.const β <$> x <*> y := by
  cases x with
  | error _ => rfl
  | ok _ => cases y with
    | error _ => rfl
    | ok _ => rfl

theorem Except.seqRight_eq (x : Except ε α) (y : Except ε β) : x *> y = Function.const α id <$> x <*> y := by
  cases x with
  | error _ => rfl
  | ok _ => cases y with
    | error _ => rfl
    | ok _ => rfl

theorem Except.pure_seq (g : α → β) (x : Except ε α) : pure g <*> x = g <$> x := by
  cases x with
  | error _ => rfl
  | ok _ => rfl

theorem Except.map_pure (g : α → β) (x : α) : g <$> (pure x : Except ε α) = pure (g x) := rfl

theorem Except.seq_pure (g : Except ε (α → β)) (x : α) : g <*> pure x = (fun h => h x) <$> g := by
  cases g with
  | error _ => rfl
  | ok _ => rfl

theorem Except.seq_assoc (x : Except ε α) (g : Except ε (α → β)) (h : Except ε (β → γ)) :
    h <*> (g <*> x) = Function.comp <$> h <*> g <*> x := by
      cases h with
      | error _ => rfl
      | ok _ => cases g with
        | error _ => rfl
        | ok _ => cases x with
          | error _ => rfl
          | ok _ => rfl
instance : LawfulApplicative (Except ε) where
  seqLeft_eq := Except.seqLeft_eq
  seqRight_eq := Except.seqRight_eq
  pure_seq := Except.pure_seq
  map_pure := Except.map_pure
  seq_pure := Except.seq_pure
  seq_assoc := Except.seq_assoc

theorem Except.bind_pure_comp (f : α → β) (x : Except ε α) : (do let a ← x; pure (f a)) = f <$> x := by
  cases x with
  | error _ => rfl
  | ok _ => rfl

theorem Except.bind_map (f : Except ε (α → β)) (x : Except ε α) : (do let x_1 ← f; x_1 <$> x) = f <*> x := by
  cases f with
  | error _ => rfl
  | ok _ => cases x with
    | error _ => rfl
    | ok _ => rfl

theorem Except.pure_bind (x : α) (f : α → Except ε β) : pure x >>= f = f x := rfl

theorem Except.bind_assoc { ε α β : Type } (x : Except ε α) (f : α → Except ε β) (g : β → Except ε γ) :
    x >>= f >>= g = x >>= fun x => f x >>= g := by
      cases x with
      | error _ => rfl
      | ok x => cases f x with
        | error _ => rfl
        | ok y => cases g y with
          | error _ => rfl
          | ok _ => rfl

instance : LawfulMonad (Except ε) where
  bind_pure_comp := Except.bind_pure_comp
  bind_map := Except.bind_map
  pure_bind := Except.pure_bind
  bind_assoc := Except.bind_assoc

end «4.3. Example: Arithmetic in Monads».Exercises.CheckingContracts
