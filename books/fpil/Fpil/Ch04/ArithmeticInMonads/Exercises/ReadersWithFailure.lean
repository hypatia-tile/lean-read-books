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

theorem ReaderOption.bind_pure (x : α) (f : α → ReaderOption ρ β) :
    (pure x) >>= f = f x := rfl

theorem ReaderOption.pure_bind (x : α) (f : α → ReaderOption ρ β) :
    pure x >>= f = f x := rfl

theorem ReaderOption.bind_assoc (x : ReaderOption ρ α) (f : α → ReaderOption ρ β) (g : β → ReaderOption ρ γ) :
    x >>= f >>= g = x >>= fun x => f x >>= g := by
      funext env
      calc (x >>= f >>= g) env = ((x >>= f) >>= g) env := rfl
      _ = (x >>= f) env >>= fun x => g x env := rfl
      _ = (x env >>= fun x => f x env) >>= fun x => g x env := rfl
      _ = x env >>= (fun x => f x env) >>= (fun x => g x env) := rfl
      _ = x env >>= fun x' => (fun x => f x env) x' >>= (fun x => g x env) := LawfulMonad.bind_assoc _ _ _
      _ = x env >>= fun x' => f x' env >>= fun x => g x env := rfl
      _ = x env >>= fun x' => (f x' >>= g) env := rfl
      _ = x env >>= fun x => (f x >>= g) env := rfl
      _ = (x >>= fun x => f x >>= g) env := rfl

theorem ReaderExcept.bind_pure (x : α) (f : α → ReaderExcept ε ρ β) :
    (pure x) >>= f = f x := rfl

theorem ReaderExcept.pure_bind (x : α) (f : α → ReaderExcept ε ρ β) :
    pure x >>= f = f x := rfl

theorem ReaderExcept.bind_assoc (x : ReaderExcept ε ρ α) (f : α → ReaderExcept ε ρ β) (g : β → ReaderExcept ε ρ γ) :
    x >>= f >>= g = x >>= fun x => f x >>= g := by
      funext env
      calc (x >>= f >>= g) env = ((x >>= f) >>= g) env := rfl
      _ = (x >>= f) env >>= fun x => g x env := rfl
      _ = (x env >>= fun x => f x env) >>= fun x => g x env := rfl
      _ = x env >>= (fun x => f x env) >>= (fun x => g x env) := rfl
      _ = x env >>= fun x' => (fun x => f x env) x' >>= (fun x => g x env) := LawfulMonad.bind_assoc _ _ _
      _ = x env >>= fun x' => f x' env >>= fun x => g x env := rfl
      _ = x env >>= fun x' => (f x' >>= g) env := rfl
      _ = x env >>= fun x => (f x >>= g) env := rfl
      _ = (x >>= fun x => f x >>= g) env := rfl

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

def exampleEnv : Env := [("max", max), ("mod", (· % ·))]

-- tests
section
open Expr
open Prim

/-- info: some 9 -/
#guard_msgs in
#eval evaluateM applyPrimReaderOption
    (prim (other "max") (prim plus (const 5) (const 4))
      (prim times (const 3)
      (const 2)))
    exampleEnv

/-- info: Except.ok 9 -/
#guard_msgs in
#eval evaluateM applyPrimReaderExcept
    (prim (other "max") (prim plus (const 5) (const 4))
      (prim times (const 3)
      (const 2)))
    exampleEnv

/-- info: none -/
#guard_msgs in
#eval evaluateM applyPrimReaderOption
    (prim (other "foo") (prim plus (const 5) (const 4))
      (prim times (const 3)
      (const 2)))
    exampleEnv

/--
info: Except.error («4.3. Example: Arithmetic in Monads».Exercises.ReadersWithFailure.ReaderErr.NoSuchOption "foo")
-/
#guard_msgs in
#eval evaluateM applyPrimReaderExcept
    (prim (other "foo") (prim plus (const 5) (const 4))
      (prim times (const 3)
      (const 2)))
    exampleEnv
end

end «4.3. Example: Arithmetic in Monads».Exercises.ReadersWithFailure
