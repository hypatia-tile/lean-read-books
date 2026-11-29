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

def ReaderOption (ρ : Type) (α : Type) : Type := ρ → Option α
def ReaderExcept (ε : Type) (ρ : Type) (α : Type) : Type := ρ → Except ε α

def ReaderOption.pure' (x : α) : ReaderOption ρ α := fun _ => pure x
def ReaderOption.bind (x : ReaderOption ρ α) (f : α → ReaderOption ρ β) : ReaderOption ρ β :=
  fun env => x env >>= fun ans => f ans env

def ReaderExcept.pure' (x : α) : ReaderExcept ε ρ α := fun _ => pure x
def ReaderExcept.bind (x : ReaderExcept ε ρ α) (f : α → ReaderExcept ε ρ β) : ReaderExcept ε ρ β :=
  fun env => x env >>= fun ans => f ans env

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

end «4.3. Example: Arithmetic in Monads».Exercises.ReadersWithFailure
