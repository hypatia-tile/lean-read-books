import Fpil.Ch04.ArithmeticInMonads.Basic
open «4.1. One API, Many Applications»
open «4.2. The Monad Type Class»
open «4.3. Example: Arithmetic in Monads»
/-!
# 4.3. Example: Arithmetic in Monads — Exercise 4.3.3.4.2: Readers with Failure

<https://lean-lang.org/functional_programming_in_lean/Monads/Example___-Arithmetic-in-Monads/>

Adapt the reader monad example so that it can also indicate failure when the
custom operator is not defined, rather than just returning zero. In other
words, given these definitions:

```
def ReaderOption (ρ : Type) (α : Type) : Type := ρ → Option α

def ReaderExcept (ε : Type) (ρ : Type) (α : Type) : Type := ρ → Except ε α
```

do the following:

- Write suitable `pure` and `bind` functions
- Check that these functions satisfy the `Monad` contract
- Write `Monad` instances for `ReaderOption` and `ReaderExcept`
- Define suitable `applyPrim` operators and test them with `evaluateM` on some
  example expressions
-/
namespace «4.3. Example: Arithmetic in Monads».Exercises.ReadersWithFailure

def ReaderT (m : Type → Type) (ρ : Type) (α : Type) : Type := ρ → m α

def ReaderT.map [Functor m] (f : α → β) (x : ReaderT m ρ α) : ReaderT m ρ β :=
  fun env => f <$> x env

instance [Functor m] : Functor (ReaderT m ρ) where
  map := ReaderT.map

def ReaderT.pure' [Applicative m] (x : α) : ReaderT m ρ α := fun _ => pure x

def ReaderT.seq [Functor m] [Applicative m] (f : ReaderT m ρ (α → β)) (x : Unit → ReaderT m ρ α) : ReaderT m ρ β :=
  fun env => f env <*> x () env

instance [Functor m] [Applicative m] : Applicative (ReaderT m ρ) where
  pure := ReaderT.pure'
  seq := ReaderT.seq

def ReaderT.bind [Monad m] (x : ReaderT m ρ α) (f : α → ReaderT m ρ β) :=
  fun env => x env >>= fun res => f res env

instance [Monad m] : Monad (ReaderT m ρ) where
  bind := ReaderT.bind

theorem ReaderT.id_map [Functor m] [LawfulFunctor m] (x : ReaderT m ρ α) : id <$> x = x := by
  funext env
  show (id <$> x) env = x env
  show id <$> x env = x env
  apply LawfulFunctor.id_map

theorem ReaderT.comp_map [Functor m] [LawfulFunctor m] (g : α → β) (h : β → γ) (x : ReaderT m ρ α) :
    (h ∘ g) <$> x = h <$> g <$> x := by
  funext env
  show ((h ∘ g) <$> x) env = (h <$> g <$> x) env
  show (h ∘ g) <$> x env = h <$> g <$> x env
  apply LawfulFunctor.comp_map

instance [Functor m] [LawfulFunctor m] : LawfulFunctor (ReaderT m ρ) where
  map_const := rfl
  id_map := ReaderT.id_map
  comp_map := ReaderT.comp_map

theorem ReaderT.seqLeft_eq [Applicative m] [LawfulApplicative m] (x : ReaderT m ρ α) (y : ReaderT m ρ β) :
    x <* y = Function.const β <$> x <*> y := rfl
theorem ReaderT.seqRight_eq [Applicative m] [LawfulApplicative m] (x : ReaderT m ρ α) (y : ReaderT m ρ β) :
    x *> y = Function.const α id <$> x <*> y := rfl

theorem ReaderT.pure_seq [Applicative m] [LawfulApplicative m] (g : α → β) (x : ReaderT m ρ α) :
    pure g <*> x = g <$> x := by
      funext env
      show (pure g <*> x) env = (g <$> x) env
      show pure g <*> (x env) = g <$> x env
      apply LawfulApplicative.pure_seq

theorem ReaderT.map_pure [Applicative m] [LawfulApplicative m] (g : α → β) (x : α) :
    g <$> (pure x : ReaderT m ρ α)  = pure (g x) := by
      funext env
      show g <$> (pure x : ReaderT m ρ α) env = (pure (g x) : ReaderT m ρ β) env
      show g <$> pure x = pure (g x)
      apply LawfulApplicative.map_pure

theorem ReaderT.seq_pure [Applicative m] [LawfulApplicative m] (g : ReaderT m ρ (α → β)) (x : α) :
    g <*> pure x = (fun h => h x) <$> g := by
      funext env
      show (g <*> pure x) env = ((fun h => h x) <$> g) env
      show g env <*> pure x = (fun h => h x) <$> g env
      apply LawfulApplicative.seq_pure

theorem ReaderT.seq_assoc [Applicative m] [LawfulApplicative m]
  (x : ReaderT m ρ α) (g : ReaderT m ρ (α → β)) (h : ReaderT m ρ (β → γ)) :
    h <*> (g <*> x) = Function.comp <$> h <*> g <*> x := by
      funext env
      show (h <*> (g <*> x)) env = (Function.comp <$> h <*> g <*> x) env
      show h env <*> (g <*> x) env = (((Function.comp <$> h) <*> g) <*> x) env 
      show _ = ((Function.comp <$> h) <*> g) env <*> x env 
      show _ = (Function.comp <$> h) env <*> g env <*> x env 
      show _ = Function.comp <$> h env <*> g env <*> x env 
      show h env <*> (g env <*> x env)  = Function.comp <$> h env <*> g env <*> x env
      apply LawfulApplicative.seq_assoc

instance [Applicative m] [LawfulApplicative m] : LawfulApplicative (ReaderT m ρ) where
  seqLeft_eq := ReaderT.seqLeft_eq
  seqRight_eq := ReaderT.seqRight_eq
  pure_seq := ReaderT.pure_seq
  map_pure := ReaderT.map_pure
  seq_pure := ReaderT.seq_pure
  seq_assoc := ReaderT.seq_assoc

theorem ReaderT.bind_pure_comp [Monad m] [LawfulMonad m] (f : α → β) (x : ReaderT m ρ α) :
    (do let α ← x; pure (f α))  = f <$> x := by
      funext _
      apply LawfulMonad.bind_pure_comp

theorem ReaderT.bind_map [Monad m] [LawfulMonad m] (f : ReaderT m ρ (α → β)) (x : ReaderT m ρ α) :
    (do let x_1 ← f; x_1 <$> x) = f <*> x := by
      funext _
      apply LawfulMonad.bind_map

theorem ReaderT.pure_bind [Monad m] [LawfulMonad m] (x : α) (f : α → ReaderT m ρ β) :
    pure x >>= f = f x := by
      funext _
      apply LawfulMonad.pure_bind

theorem ReaderT.bind_assoc [Monad m] [LawfulMonad m] (x : ReaderT m ρ α) (f : α → ReaderT m ρ β) (g : β → ReaderT m ρ γ) :
    x >>= f >>= g = x >>= fun x => f x >>= g := by
      funext _
      apply LawfulMonad.bind_assoc

instance [Monad m] [LawfulMonad m] : LawfulMonad (ReaderT m ρ) where
  bind_pure_comp := ReaderT.bind_pure_comp
  bind_map := ReaderT.bind_map
  pure_bind := ReaderT.pure_bind
  bind_assoc := ReaderT.bind_assoc

def ReaderOption (ρ : Type) (α : Type) : Type := ρ → Option α
def ReaderExcept (ε : Type) (ρ : Type) (α : Type) : Type := ρ → Except ε α

def ReaderOption.read : ReaderOption ρ ρ := fun env => some env
def ReaderExcept.read : ReaderExcept ε ρ ρ := fun env => .ok env

def ReaderOption.pure (x : α) : ReaderOption ρ α := fun _ => some x
def ReaderOption.bind (x : ReaderOption ρ α) (f : α → ReaderOption ρ β) : ReaderOption ρ β :=
  fun env => x env >>= fun ans => f ans env

def ReaderExcept.pure (x : α) : ReaderExcept ε ρ α := fun _ => .ok x
def ReaderExcept.bind (x : ReaderExcept ε ρ α) (f : α → ReaderExcept ε ρ β) : ReaderExcept ε ρ β :=
  fun env => x env >>= fun ans => f ans env

instance : Monad (ReaderOption ρ) where
  pure := ReaderOption.pure
  bind := ReaderOption.bind

instance : Monad (ReaderExcept ε ρ) where
  pure := ReaderExcept.pure
  bind := ReaderExcept.bind

abbrev Env : Type := List (String × (Int → Int → Int))

def applyPrimReaderOption (op : String) (x : Int) (y : Int) : ReaderOption Env Int :=
  .read >>= fun env =>
  match env.lookup op with
  | none => fun _ => none
  | some f => pure (f x y)

inductive ReaderErr where
  | NoSuchOption : String → ReaderErr
  deriving Repr

def applyPrimReaderExcept (op : String) (x : Int) (y : Int) : ReaderExcept ReaderErr Env Int :=
  .read >>= fun env =>
  match env.lookup op with
  | none => fun _ => .error (.NoSuchOption op)
  | some f => pure (f x y)

theorem ReaderOption.bind_pure (x : α) (f : α → ReaderOption ρ β) :
    bind (pure x) f = f v := sorry

theorem ReaderOption.pure_bind (x : α) (f : α → ReaderOption ρ β) :
    pure x >>= f = f x := sorry

theorem ReaderT.bind_assoc [Monad m] [LawfulMonad m] (x : ReaderT m ρ α) (f : α → ReaderT m ρ β) (g : β → ReaderT m ρ γ) :
    x >>= f >>= g = x >>= fun x => f x >>= g := by
      funext _
      apply LawfulMonad.bind_assoc

end «4.3. Example: Arithmetic in Monads».Exercises.ReadersWithFailure
