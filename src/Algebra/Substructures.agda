{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Algebra.Core
open import Relations.Unary
open import Relations.Structures
open import Relations.Classes

module Algebra.Substructures 
    {a ℓ ℓ′} {A : Set a} ⦃ _ : Setoid ℓ′ A ⦄ (P : Pred A ℓ)
    where

    open Setoid ⦃...⦄ public
    
    open import Algebra.Definitions _≈_


    private 
        ResultLevel : ℕ → Level
        ResultLevel zero = ℓ
        ResultLevel (suc n) = a ⊔ ℓ ⊔ ResultLevel n
        

    -- Closed under an operation
    ClosedUnder : {n : ℕ} → Op n A → Set (ResultLevel n)
    ClosedUnder {zero} =  P  
    ClosedUnder {suc n} f = ∀ {x} → x ∈ P → ClosedUnder (f x) 

    open import Algebra.Structures

    record IsSubmagma (∙ : Op₂ A) : Set (a ⊔ ℓ) where
        field
            closed-under-∙ : ClosedUnder ∙

    record IsSubsemigroup (∙ : Op₂ A) : Set (a ⊔ ℓ) where
        field
            ⦃ isSubmagma ⦄ : IsSubmagma ∙
        open IsSubmagma isSubmagma public

    record IsSubmonoid (∙ : Op₂ A) (ε : A) : Set (a ⊔ ℓ) where
        field
            ⦃ isSubsemigroup ⦄ : IsSubsemigroup ∙
            contains-identity  : ε ∈ P 
        open IsSubsemigroup isSubsemigroup public

    record IsSubgroup (∙ : Op₂ A) (ε : A) (⁻¹ : Op₁ A) : Set (a ⊔ ℓ) where
        field
            ⦃ isSubmonoid ⦄ : IsSubmonoid ∙ ε 
            closed-under-⁻¹ : ClosedUnder ⁻¹
        open IsSubmonoid isSubmonoid public

    record IsSubring (+ * : Op₂ A) (𝟘 𝟙 : A) (- : Op₁ A) : Set (a ⊔ ℓ) where
        field
            ⦃ +-isSubgroup ⦄ : IsSubgroup + 𝟘 -
            ⦃ *-isSubmonoid ⦄ : IsSubmonoid * 𝟙
        
        open IsSubgroup +-isSubgroup public
            renaming ( 
                closed-under-∙  to closed-under-+ ;
                contains-identity to contains-𝟘 ;
                closed-under-⁻¹ to closed-under--
            )

        open IsSubmonoid *-isSubmonoid public
            renaming (
                closed-under-∙ to closed-under-* ;
                contains-identity to contains-𝟙
            )

    record IsSubfield (+ * : Op₂ A) (𝟘 𝟙 : A) (- _⁻¹ : Op₁ A) : Set (a ⊔ ℓ ⊔ ℓ′) where
        field
            ⦃ isSubring ⦄ : IsSubring + * 𝟘 𝟙 -
            closed-under-⁻¹ : ∀ {x} → x ∈ P → x ≉ 𝟘 → x ⁻¹ ∈ P 
        open IsSubring isSubring public
