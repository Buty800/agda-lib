{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Structures
open import Relations.Core
open import Algebra.Core

module Relations.Homotopy.Core {a ℓ} {A : Set a} (_≈_ : Rel₁ A ℓ) where 

    private
        ResultLevel : ℕ → Level
        ResultLevel zero  = ℓ
        ResultLevel (suc n) = a ⊔ ResultLevel n
    
    _~_ : ∀ {n} → (f g : Op n A) → Set (ResultLevel n) 
    _~_ {zero} f g = f ≈ g
    _~_ {suc n} f g = ∀ {x} → (f x) ~ (g x) 