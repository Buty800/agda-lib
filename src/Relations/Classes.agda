{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Structures
open import Relations.Core 

module Relations.Classes {ℓ} where 
    
    record Setoid ℓ′ (A : Set ℓ) : Set (ℓ ⊔ lsuc ℓ′) where 
        field
            _≈_ : Rel₁ A ℓ′
            ⦃ isEquivalence ⦄ : Equivalence _≈_
        open Equivalence isEquivalence public
    
    