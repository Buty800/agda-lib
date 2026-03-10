{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Structures
open import Relations.Core
open import Algebra.Core

module Relations.Homotopy.Core {a ℓ} {A : Set a} (_≈_ : Rel₁ A ℓ) where 

    private
        ResultLevel : ℕ → Level → Level → Level
        ResultLevel zero    _ l2 = l2
        ResultLevel (suc n) l1 l2 = l1 ⊔ ResultLevel n l1 l2
    
    _~_ : ∀ {n} → (f g : Op n A) → Set (ResultLevel n a ℓ) 
    _~_ {zero} f g = f ≈ g
    _~_ {suc n} f g = ∀ {x} → (f x) ~ (g x) 