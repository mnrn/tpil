namespace Lst
  universe u
  def Lst (α : Type u) : Type u := List α
  def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
  def Lst.nil (α : Type u) : Lst α := List.nil
  def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs

  #check Lst
  #check Lst.cons
  #check Lst.nil
  #check Lst.append
end Lst

namespace LstCheck
  open Lst
  #check Lst.cons Nat 0 (Lst.nil Nat)

  def as : Lst Nat := Lst.nil Nat
  def bs : Lst Nat := Lst.cons Nat 5 (Lst.nil Nat)

  #check Lst.append Nat as bs
end LstCheck

namespace Placeholder
  open Lst
  #check Lst.cons _ 0 (Lst.nil _)

  def as : Lst Nat := Lst.nil _
  def bs : Lst Nat := Lst.cons _ 5 (Lst.nil _)

  #check Lst.append _ as bs
end Placeholder

namespace Implicit
  universe u
  def Lst (α : Type u) : Type u := List α

  def Lst.cons {α : Type u} (a : α) (as : Lst α) : Lst α := List.cons a as
  def Lst.nil {α : Type u} : Lst α := List.nil
  def Lst.append {α : Type u} (as bs : Lst α) : Lst α := List.append as bs

  #check Lst.cons 0 Lst.nil
  def as : Lst Nat := Lst.nil
  def bs : Lst Nat := Lst.cons 5 Lst.nil

  #check Lst.append as bs
end Implicit

namespace Ident
  universe u
  def ident {α : Type u} (x : α) := x

  #check (ident)
  #check ident 1
  #check ident "hello"
  #check @ident
end Ident

namespace Variable
  universe u

  section
    variable {α : Type u}
    variable (x : α)
    def ident := x
  end

  #check ident
  #check ident 4
  #check ident "hello"
end Variable

namespace Elaborated
  #check (List.nil)
  #check (id)
  #check (List.nil : List Nat)
  #check (id : Nat → Nat)
end Elaborated

namespace Elaborated2
  #check 2
  #check (2 : Nat)
  #check (2 : Int)
end Elaborated2

namespace Explicit
  #check @id
  #check @id Nat
  #check @id Bool
  #check @id Nat 1
  #check @id Bool true
end Explicit
