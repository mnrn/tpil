namespace Exercise1
  variable (α : Type) (p q : α → Prop)

  example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
    Iff.intro
      (λ h : ∀ x, p x ∧ q x ↦ And.intro (λ x : α ↦ show p x from (h x).left) (λ x : α ↦ show q x from (h x).right) )
      (λ h : ((∀ x, p x) ∧ (∀ x, q x)) ↦ (λ x : α ↦ And.intro (h.left x) (h.right x)))

  example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
    λ (h₁ : ∀ x, p x → q x) (h₂ : ∀ x, p x) ↦
      λ x : α ↦ show q x from (h₁ x) (h₂ x)

  example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
    λ h : (∀ x, p x) ∨ (∀ x, q x) ↦
      Or.elim h
        (λ h₁ : ∀x, p x ↦ λ x : α ↦ Or.inl $ h₁ x)
        (λ h₂ : ∀x, q x ↦ λ x : α ↦ Or.inr $ h₂ x)
end Exercise1

namespace Exercise2
open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : α → ((∀_x : α, r) ↔ r) :=
  λ y : α ↦ Iff.intro
    (λ h : ∀_x : α, r ↦ h y)
    (λ h : r ↦ λ _x : α ↦ h)

example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
  Iff.intro
    (λ h : ∀x, p x ∨ r ↦
      Or.elim (em r)
        (λ hr : r ↦ Or.inr $ show r from hr)
        (λ hnr : ¬r ↦ Or.inl $ λ x : α ↦
          show p x from Or.elim (h x)
            (λ hp : p x ↦ hp)
            (λ hr : r ↦ absurd hr hnr)))
    (λ h : (∀ x, p x) ∨ r ↦
      λ x : α ↦
        Or.elim h
          (λ h₁ : ∀x, p x ↦ Or.inl $ h₁ x)
          (λ h₂ : r ↦ Or.inr $ h₂))

example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
  Iff.intro
    (λ h : ∀x, r → p x ↦ show r → ∀x, p x from
      λ hr : r ↦ show ∀x, p x from
        λ x : α ↦ show p x from h x hr)
    (λ h : r → ∀x, p x ↦ show ∀x, r → p x from
      λ x : α ↦ show r → p x from
        λ hr : r ↦ show p x from h hr x)
end Exercise2
