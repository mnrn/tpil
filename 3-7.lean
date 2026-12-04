variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (λ h : p ∧ q ↦ And.intro h.right h.left)
    (λ h : q ∧ p ↦ And.intro h.right h.left)
example : p ∨ q ↔ q ∨ p :=
  Iff.intro
    (λ h : p ∨ q ↦ Or.elim h (λ hp : p ↦ Or.inr hp) (λ hq : q ↦ Or.inl hq))
    (λ h : q ∨ p ↦ Or.elim h (λ hq : q ↦ Or.inr hq) (λ hp : p ↦ Or.inl hp))

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro
    (λ h : (p ∧ q) ∧ r ↦ ⟨h.left.left, h.left.right, h.right⟩)
    (λ h : p ∧ (q ∧ r) ↦ ⟨⟨h.left, h.right.left⟩, h.right.right⟩)
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  Iff.intro
    (λ h : (p ∨ q) ∨ r ↦
      Or.elim h
        (λ hpq : p ∨ q ↦
          Or.elim hpq
            (λ hp : p ↦ Or.inl hp)
            (λ hq : q ↦ Or.inr $ Or.inl hq))
        (λ hr : r ↦ Or.inr $ Or.inr hr))
    (λ h : p ∨ (q ∨ r) ↦
      Or.elim h
        (λ hp : p ↦ Or.inl $ Or.inl hp)
        (λ hqr : q ∨ r ↦
          Or.elim hqr
            (λ hq : q ↦ Or.inl $ Or.inr hq)
            (λ hr : r ↦ Or.inr hr)))

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (λ h : p ∧ (q ∨ r) ↦
      have hp : p := h.left
      have hqp : q ∨ r := h.right
      Or.elim hqp
        (λ hq : q ↦ Or.inl ⟨hp, hq⟩)
        (λ hr : r ↦ Or.inr ⟨hp, hr⟩))
    (λ h : (p ∧ q) ∨ (p ∧ r) ↦
      Or.elim h
        (λ hpq : p ∧ q ↦ ⟨hpq.left, Or.inl hpq.right⟩)
        (λ hpr : p ∧ r ↦ ⟨hpr.left, Or.inr hpr.right⟩))
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    (λ h : p ∨ (q ∧ r) ↦
      Or.elim h
        (λ hp : p ↦ ⟨Or.inl hp, Or.inl hp⟩)
        (λ hqr : q ∧ r ↦ ⟨Or.inr hqr.left, Or.inr hqr.right⟩))
    (λ h : (p ∨ q) ∧ (p ∨ r) ↦
      have hpq : p ∨ q := h.left
      have hpr : p ∨ r := h.right
      Or.elim hpq
        (λ hp : p ↦ Or.inl hp)
        (λ hq : q ↦
          Or.elim hpr
            (λ hp : p ↦ Or.inl hp)
            (λ hr : r ↦ Or.inr ⟨hq, hr⟩)))

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) :=
  Iff.intro
    (λ h : (p → (q → r)) ↦ λ hpq : p ∧ q ↦ h hpq.left hpq.right)
    (λ h : (p ∧ q → r) ↦ λ (hp : p) (hq : q) ↦ h ⟨hp, hq⟩)

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) :=
  Iff.intro
    (λ h : ((p ∨ q) → r) ↦
      And.intro
        (λ hp : p ↦ (h $ Or.inl hp))
        (λ hq : q ↦ (h $ Or.inr hq)))
    (λ h : (p → r) ∧ (q → r) ↦
      λ hpq: p ∨ q ↦
        Or.elim hpq
          (λ hp : p ↦ h.left hp)
          (λ hq : q ↦ h.right hq))

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (λ h : ¬(p ∨ q) ↦
      And.intro
        (λ hp : p ↦ h $ Or.inl hp)
        (λ hq : q ↦ h $ Or.inr hq))
    (λ h : ¬p ∧ ¬q ↦ λ hpq : p ∨ q ↦
      Or.elim hpq
        (λ hp : p ↦ h.left hp)
        (λ hq : q ↦ h.right hq))


example : ¬p ∨ ¬q → ¬(p ∧ q) :=
    λ h : (¬p ∨ ¬q) ↦
      λ hpq : p ∧ q ↦
        Or.elim h
          (λ hnp : ¬p ↦ hnp hpq.left)
          (λ hnq : ¬q ↦ hnq hpq.right)

example : ¬(p ∧ ¬p) :=
  λ hpnp : (p ∧ ¬p) ↦ hpnp.right hpnp.left

example : p ∧ ¬q → ¬(p → q) :=
  λ h : p ∧ ¬q
    ↦ λ (hpq : p → q) ↦ h.right $ hpq h.left

example : ¬p → (p → q) :=
  λ (hnp: ¬p) (hp : p) ↦ False.elim $ hnp hp

example : (¬p ∨ q) → (p → q) :=
  λ (hnpq : ¬p ∨ q) (hp : p) ↦
    Or.elim hnpq
      (λ hnp : ¬p ↦ False.elim $ hnp hp)
      (λ hq : q ↦ hq)

example : p ∨ False ↔ p :=
  Iff.intro
    (λ (h : p ∨ False) ↦
      Or.elim h
        (λ hp : p ↦ hp)
        (λ hf : False ↦ False.elim hf))
    (λ (hp : p) ↦ Or.inl hp)

example : p ∧ False ↔ False :=
  Iff.intro
    (λ h : p ∧ False ↦ h.right)
    (λ hf : False ↦ ⟨False.elim hf, hf⟩)

example : (p → q) → (¬q → ¬p) :=
  λ (hpq : p → q) (hnq : ¬q) ↦ λ (hp : p) ↦ hnq $ hpq hp

open Classical

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) :=
  λ (h : p → q ∨ r) ↦
    Or.elim (em p)
      (λ hp : p ↦
        Or.elim (h hp)
        (λ hq : q ↦ Or.inl $ λ _ : p ↦ hq)
        (λ hr : r ↦ Or.inr $ λ _ : p ↦ hr))
      (λ hnp : ¬p ↦ Or.inl $ λ hp : p ↦ absurd hp hnp)

example : ¬(p ∧ q) → ¬p ∨ ¬q :=
  λ (h : ¬(p ∧ q)) ↦
    Or.elim (em p)
      (λ hp : p  ↦
        Or.elim (em q)
          (λ hq : q ↦ absurd ⟨hp, hq⟩ h)
          (λ hnq : ¬q ↦ Or.inr hnq))
      (λ hnp : ¬p ↦ Or.inl hnp)

example : ¬(p → q) → p ∧ ¬q :=
  λ (h : ¬(p → q)) ↦
    Or.elim (em p)
      (λ hp : p ↦
        And.intro hp (λ hq : q ↦ h (λ _ : p ↦ hq)))
      (λ hnp : ¬p ↦
        have hpq : p → q :=
          λ hp : p ↦ show q from absurd hp hnp
        show p ∧ ¬q from absurd hpq h)

example : (p → q) → (¬p ∨ q) :=
  λ (h : p → q) ↦
    Or.elim (em p)
      (λ hp : p ↦ Or.inr $ h hp)
      (λ hnp : ¬p ↦ Or.inl hnp)

example : (¬q → ¬p) → (p → q) :=
  λ (h : ¬q → ¬p) ↦
    λ (hp : p) ↦
      Or.elim (em q)
        (λ hq : q ↦ hq)
        (λ hnq : ¬q ↦
          have hnp : ¬p := h hnq
          show q from absurd hp hnp)

example : p ∨ ¬p :=
  Or.elim (em p)
    (λ hp: p ↦ Or.inl hp)
    (λ hnp : ¬p ↦ Or.inr hnp)

example : (((p → q) → p) → p) :=
  λ h : (p → q) → p ↦
    Or.elim (em p)
      (λ hp : p ↦ hp)
      (λ hnp : ¬p ↦
        have hpq : p → q := λ hp : p ↦ show q from absurd hp hnp
        h hpq)
