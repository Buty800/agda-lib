{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Algebra
open import Relations.Equality.Structures
open import Relations.Structures
open import Relations.Classes
open import Relations.Core
open import Data.Nat.Core

module Relations.Equality.Instances {ℓ ℓ′} {A : Set ℓ} {_≡_ : Rel₁ A ℓ′} ⦃ _ : Equality _≡_ ⦄ where 

    instance 
        
        -- Any Type is a Setoid over _≡_
        
        ≡-Setoid : Setoid ℓ′ A  
        ≡-Setoid .Setoid._≈_  = _≡_  

        open import Algebra.Definitions {A = A} _≡_
        open Equality ⦃...⦄

        -- Any operation forms a magma over _≡_

        ≡-Magma : {∙ : Op₂ A} → IsMagma ∙ 
        ≡-Magma {∙} .IsMagma.cong = congₙ {n = 2} ∙
