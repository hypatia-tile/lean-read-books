import Fpil.Ch04.ArithmeticInMonads.Basic
open «4.1. One API, Many Applications»
open «4.2. The Monad Type Class»
/-!
# 4.3. Example: Arithmetic in Monads — Examples

Examples and experiments around the definitions in `Basic`.
-/
namespace «4.3. Example: Arithmetic in Monads».Example

open Expr in
open Arith in
/--
2 + 3
-/
def twoPlusThree : Expr Arith :=
  prim plus (const 2) (const 3)

open Expr in
open Arith in
/--
14 / (45 - (5 * 9))
-/
def fourteenDivided : Expr Arith :=
  prim div (const 14)
    (prim minus (const 45)
      (prim times (const 5)
        (const 9)))

def evaluateOption : Expr Arith → Option Int
  | .const i => pure i
  | .prim p lhs rhs =>
    evaluateOption lhs >>= fun lhs =>
    evaluateOption rhs >>= fun rhs =>
    match p with
    | .plus => pure (lhs + rhs)
    | .minus => pure (lhs - rhs)
    | .times => pure (lhs * rhs)
    | .div => if rhs == 0 then none else pure (lhs / rhs)

def evaluatePrim : Arith → Int → Int → Except String Int
  | .plus, lhs, rhs => pure (lhs + rhs)
  | .minus, lhs, rhs => pure (lhs - rhs)
  | .times, lhs, rhs => pure (lhs * rhs)
  | .div, lhs, 0 => .error s!"Tried to divide {lhs} by zero"
  | .div, lhs, rhs => pure (lhs / rhs)

def evaluateExcept : Expr Arith → Except String Int
  | .const i => pure i
  | .prim p lhs rhs =>
    evaluateExcept lhs >>= fun lhs =>
    evaluateExcept rhs >>= fun rhs =>
    evaluatePrim p lhs rhs

#guard evaluateOption twoPlusThree = some 5
#guard evaluateOption fourteenDivided = none

/-- info: some 5 -/
#guard_msgs in
#eval evaluateOption twoPlusThree

/-- info: none -/
#guard_msgs in
#eval evaluateOption fourteenDivided

inductive CanFail where
  | div
  deriving DecidableEq

inductive Many (α : Type) where
  | none
  | more (a : α) (s : Unit → Many α)

def Many.toList : Many α → List α
  | none => []
  | more x xs => x :: (xs ()).toList

instance [ToString α] : ToString (Many α) where
  toString x := x.toList.toString

def Many.map (f : α → β) : Many α → Many β
  | none => none
  | more x xs => more (f x) fun () => map f (xs ())

instance : Functor Many where
  map := Many.map

def Many.one (x : α) : Many α := more x (fun () => none)

def Many.union : Many α → Many α → Many α
  | none, ys => ys
  | more x xs, ys =>
    let xs := xs ()
    more x fun () => xs.union ys

def Many.seq (f : Many (α → β)) (x : Unit → Many α) : Many β :=
  match f with
  | none => none
  | more f fs =>
    (f <$> x ()).union ((fs ()).seq x)

instance : Applicative Many where
  pure := Many.one
  seq := Many.seq

def Many.bind (x : Many α) (f : α → Many β) : Many β :=
  match x with
  | none => none
  | more x xs => (f x).union ((xs ()).bind f)

instance : Monad Many where
  bind := Many.bind

def Many.fromList : List α → Many α
  | [] => none
  | x :: xs => more x fun () => fromList xs

def Many.take : Nat → Many α → List α
  | 0, _ => []
  | _, none => []
  | n + 1, more x xs => x :: (xs ()).take n

def Many.takeAll : Many α → List α
  | none => []
  | more x xs => x :: (xs ()).takeAll

#guard (Many.fromList ([(· + 1), (· * 2)] : List (Nat → Nat)) <*> Many.fromList [1, 2, 3]).takeAll
    = [2, 3, 4, 2, 4, 6]

example : Many.map id (Many.one 42) = Many.one 42 := rfl

theorem Many.id_map (x : Many α) : map id x = x :=
  match x with
  | none => rfl
  | more x xs =>
    have h : map id (xs ()) = xs () := id_map (xs ())
    show map id (more x xs) = more x xs from
      calc map id (more x xs) = more (id x) (fun () => map id (xs ())) := rfl
      _ = more x (fun () => map id (xs ())) := rfl
      _ = more x (fun () => xs ()) := congrArg (fun f => more x (fun () => f)) h

theorem Many.comp_map (g : α → β) (h : β → γ) (x : Many α) : (h ∘ g) <$> x = h <$> g <$> x :=
  match x with
  | none => rfl
  | more x xs =>
    have h1 : (h ∘ g) <$> (xs ()) = h <$> g <$> (xs ()) := comp_map g h (xs ())
    calc (h ∘ g) <$> (more x xs) = more ((h ∘ g) x) (fun () => (h ∘ g) <$> (xs ())) := rfl
    _ = more (h (g x)) (fun () => (h ∘ g) <$> (xs ())) := rfl
    _ = more (h (g x)) (fun () => h <$> g <$> (xs ())) := congrArg (fun f => more (h (g x)) (fun () => f)) h1

instance : LawfulFunctor Many where
  map_const := rfl
  id_map := Many.id_map
  comp_map := Many.comp_map

theorem Many.seqLeft_eq (x : Many α) (y : Many β) : x <* y = Function.const β <$> x <*> y :=
  match x, y with
  | none, _ => rfl
  | _, none => rfl
  | more x xs, more y ys =>
    have h1 : xs () <* more y ys = Function.const β <$> xs () <*> more y ys := seqLeft_eq (xs ()) (more y ys)
    show more x xs <* more y ys = Function.const β <$> (more x xs) <*> more y ys from
      calc more x xs <* more y ys = (Function.const β x <$> more y ys).union (xs () <* more y ys) := rfl
      _ = (Function.const β x <$> more y ys).union (Function.const β <$> xs () <*> more y ys) := congrArg (fun f => (Function.const β x <$> more y ys).union f) h1

theorem Many.seqRight_eq (x : Many α) (y : Many β) : x *> y = Function.const α id <$> x <*> y :=
  match x, y with
  | none, _ => rfl
  | _, none => rfl
  | more x xs, more y ys =>
    have h1 : xs () *> more y ys = Function.const α id <$> xs () <*> more y ys := seqRight_eq (xs ()) (more y ys)
    show more x xs *> more y ys = Function.const α id <$> (more x xs) <*> more y ys from
      calc more x xs *> more y ys = (Function.const α id x <$> more y ys).union (xs () *> more y ys) := rfl
      _ = (Function.const α id x <$> more y ys).union (Function.const α id <$> xs () <*> more y ys) := congrArg (fun f => (Function.const α id x <$> more y ys).union f) h1

theorem Many.pure_seq (g : α → β) (x : Many α) : pure g <*> x = g <$> x :=
  match x with
  | none => rfl
  | more x xs =>
    have h1 : pure g <*> xs () = g <$> xs () := pure_seq g (xs ())
    show pure g <*> more x xs = g <$> more x xs from
      calc pure g <*> more x xs = more (g x) (fun () => pure g <*> xs ()) := rfl
      _ = more (g x) (fun () => g <$> xs ()) := congrArg (fun f => more (g x) (fun () => f)) h1
      _ = g <$> more x xs := rfl

theorem Many.map_pure (g : α → β) (x : α) : g <$> (pure x : Many α) = pure (g x) :=
  have h1 : pure x = more x (fun () => none) := rfl
  congrArg (fun f => g <$> f) h1

theorem Many.seq_pure (g : Many (α → β)) (x : α) :
    g <*> pure x = (fun h => h x) <$> g :=
  match g with
  | none => rfl
  | more g gs =>
    have h1 : pure x = more x (fun () => none) := rfl
    have h2 : gs () <*> pure x = (fun h => h x) <$> gs () := seq_pure (gs ()) x
    show more g gs <*> pure x = (fun h => h x) <$> more g gs from
      calc more g gs <*> pure x = (g <$> pure x : Many β).union (gs () <*> pure x) := rfl
      _ = (g <$> more x (fun () => none)).union (gs () <*> pure x) := congrArg (fun f => (g <$> f).union (gs () <*> pure x)) h1
      _ = more (g x) (fun () => gs () <*> pure x) := rfl
      _ = more (g x) (fun () => (fun h => h x) <$> gs ()) := congrArg (fun f => more (g x) (fun () => f)) h2

/-
theorem Many.seq_assoc (x : Many α) (g : Many (α → β)) (h : Many (β → γ)) :
    h <*> (g <*> x) = Function.comp <$> h <*> g <*> x :=
  match x, g, h with
  | none, _, _ => by
      sorry
  | _, none, _ => sorry
  | _, _, none => rfl
  | more x xs, more g gs, more h hs => sorry
-/

theorem Many.union_assoc (a b c : Many α) : (a.union b).union c = a.union (b.union c) :=
  match a with
  | none => rfl
  | more x xs =>
    have h1 : ((xs ()).union b).union c = (xs ()).union (b.union c) := union_assoc (xs ()) b c
    show more x (fun () => ((xs ()).union b).union c) = more x (fun () => (xs ()).union (b.union c)) from
      congrArg (fun f => more x (fun () => f)) h1

theorem Many.map_union (f : α → β) (a b : Many α) :
    f <$> a.union b = (f <$> a).union (f <$> b) :=
  match a with
  | none => rfl
  | more x xs =>
    have h1 : f <$> (xs ()).union b = (f <$> xs ()).union (f <$> b) := map_union f (xs ()) b
    show more (f x) (fun () => f <$> (xs ()).union b) = more (f x) (fun () => (f <$> xs ()).union (f <$> b)) from
      congrArg (fun t => more (f x) (fun () => t)) h1

theorem Many.union_seq (a b : Many (α → β)) (x : Many α) :
    a.union b <*> x = (a <*> x).union (b <*> x) :=
  match a with
  | none => rfl
  | more f fs =>
    have h1 : (fs ()).union b <*> x = (fs () <*> x).union (b <*> x) := union_seq (fs ()) b x
    calc (more f fs).union b <*> x = (f <$> x).union ((fs ()).union b <*> x) := rfl
    _ = (f <$> x).union ((fs () <*> x).union (b <*> x)) := congrArg (fun t => (f <$> x).union t) h1
    _ = ((f <$> x).union (fs () <*> x)).union (b <*> x) := (union_assoc _ _ _).symm
    _ = (more f fs <*> x).union (b <*> x) := rfl

theorem Many.map_seq (f : β → γ) (g : Many (α → β)) (x : Many α) :
    f <$> (g <*> x) = (f ∘ ·) <$> g <*> x :=
  match g with
  | none => rfl
  | more g gs =>
    have h1 : f <$> (gs () <*> x) = (f ∘ ·) <$> gs () <*> x := map_seq f (gs ()) x
    calc f <$> (more g gs <*> x) = f <$> (g <$> x).union (gs () <*> x) := rfl
    _ = (f <$> g <$> x).union (f <$> (gs () <*> x)) := map_union _ _ _
    _ = ((f ∘ g) <$> x).union (f <$> (gs () <*> x)) :=
      congrArg (fun t => t.union (f <$> (gs () <*> x))) (Many.comp_map g f x).symm
    _ = ((f ∘ g) <$> x).union ((f ∘ ·) <$> gs () <*> x) := congrArg (fun t => ((f ∘ g) <$> x).union t) h1
    _ = (f ∘ ·) <$> more g gs <*> x := rfl

theorem Many.seq_assoc (x : Many α) (g : Many (α → β)) (h : Many (β → γ)) :
    h <*> (g <*> x) = Function.comp <$> h <*> g <*> x :=
  match h with
  | none => rfl
  | more h hs =>
    have h1 : hs () <*> (g <*> x) = Function.comp <$> hs () <*> g <*> x := seq_assoc x g (hs ())
    calc more h hs <*> (g <*> x) = (h <$> (g <*> x)).union (hs () <*> (g <*> x)) := rfl
    _ = ((h ∘ ·) <$> g <*> x).union (hs () <*> (g <*> x)) :=
      congrArg (fun t => t.union (hs () <*> (g <*> x))) (map_seq h g x)
    _ = ((h ∘ ·) <$> g <*> x).union (Function.comp <$> hs () <*> g <*> x) :=
      congrArg (fun t => ((h ∘ ·) <$> g <*> x).union t) h1
    _ = ((h ∘ ·) <$> g).union (Function.comp <$> hs () <*> g) <*> x := (union_seq _ _ _).symm
    _ = Function.comp <$> more h hs <*> g <*> x := rfl

instance : LawfulApplicative Many where
  seqLeft_eq := Many.seqLeft_eq
  seqRight_eq := Many.seqRight_eq
  pure_seq := Many.pure_seq
  map_pure := Many.map_pure
  seq_pure := Many.seq_pure
  seq_assoc := Many.seq_assoc

def divOption : CanFail → Int → Int → Option Int
  | .div, _, 0 => none
  | .div, x, y => pure (x / y)

def divExcept : CanFail → Int → Int → Except String Int
  | .div, x, 0 => .error s!"Tried to divide {x} by zero"
  | .div, x, y => pure (x / y)

namespace «4.3.3. Further Effects»
open Expr Prim in
def twoPlusThree : Expr (Prim CanFail) :=
  prim plus (const 2) (const 3)

#guard evaluateM divOption twoPlusThree = some 5

/-- info: Except.ok 5 -/
#guard_msgs in
#eval evaluateM divExcept twoPlusThree

open Expr Prim in
/-- info: -9 -/
#guard_msgs in
#eval evaluateM (m := Id) applyEmpty (prim plus (const 5) (const (-14)))

def addsTo (goal : Nat) : List Nat → Many (List Nat)
  | [] =>
    if goal = 0 then
      pure []
    else .none
  | x :: xs =>
    if x > goal then
      addsTo goal xs
    else
      (addsTo goal xs).union
      (addsTo (goal - 1) xs >>= fun answer =>
        pure (x :: answer))

def printList [ToString α] : List α → IO Unit
  | [] => pure ()
  | x :: xs => do
    IO.println x
    printList xs


#eval printList (addsTo 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).takeAll

inductive NeedsSearch where
  | div
  | choose

def applySearch : NeedsSearch → Int → Int → Many Int
  | .choose, x, y =>
    .fromList [x, y]
  | .div, x, y =>
    if y == 0 then
      .none
    else .one (x / y)

open Expr Prim NeedsSearch in
/-- info: [3, 6] -/
#guard_msgs in
#eval
 (evaluateM applySearch
   (prim plus (const 1)
      (prim (other choose) (const 2)
      (const 5)))).takeAll

open Expr Prim NeedsSearch in
/-- info: [] -/
#guard_msgs in
#eval
  (evaluateM applySearch
    (prim plus (const 1)
      (prim (other div) (const 2)
        (const 0)))).takeAll

open Expr Prim NeedsSearch in
/-- info: [9] -/
#guard_msgs in
#eval
  (evaluateM applySearch
    (prim (other div) (const 90)
      (prim plus (prim (other choose) (const (-5)) (const 5))
        (const 5)))).takeAll

def Reader (ρ : Type) (α : Type) : Type := ρ → α
def read : Reader ρ ρ := fun env => env
def Reader.pure (x : α) : Reader ρ α := fun _ => x
def Reader.bind (result : Reader ρ α) (next : α → Reader ρ β) : Reader ρ β :=
  fun env => next (result env) env

instance : Monad (Reader ρ) where
  pure := Reader.pure
  bind := Reader.bind

abbrev Env : Type := List (String × (Int → Int → Int))

def exampleEnv : Env := [("max", max), ("mod", (· % ·))]

def applyPrimReader (op : String) (x : Int) (y : Int) : Reader Env Int :=
  read >>= fun env =>
  match env.lookup op with
  | none => pure 0
  | some f => pure (f x y)

open Expr Prim in
/-- info: 9 -/
#guard_msgs in
#eval
  evaluateM applyPrimReader
    (prim (other "max") (prim plus (const 5) (const 4))
      (prim times (const 3)
      (const 2)))
    exampleEnv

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

end «4.3.3. Further Effects»

end «4.3. Example: Arithmetic in Monads».Example
