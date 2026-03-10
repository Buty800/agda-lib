{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Algebra.Core
open import Algebra.Structures
open import Relations
open Setoid ⦃...⦄ public

module Algebra.Classes 
    {a ℓ : Level} (A : Set a) ⦃ _ : Setoid ℓ A ⦄  
    where 

    record Magma : Set (a ⊔ ℓ) where 
        field
            _∙_ : Op₂ A
            ⦃ isMagma ⦄ : IsMagma _∙_
        open IsMagma isMagma public

    record Semigroup : Set (a ⊔ ℓ) where 
        field
            _∙_ : Op₂ A
            ⦃ isSemigroup ⦄ : IsSemigroup _∙_ 
        open IsSemigroup isSemigroup public
    
    record Monoid : Set (a ⊔ ℓ) where 
        field
            _∙_ : Op₂ A
            ε : A 
            ⦃ isMonoid ⦄ : IsMonoid _∙_ ε 
        open IsMonoid isMonoid public

    record Group : Set (a ⊔ ℓ) where 
        field
            _∙_ : Op₂ A
            ε : A
            _⁻¹ : Op₁ A
            ⦃ isGroup ⦄ : IsGroup _∙_ ε _⁻¹
        open IsGroup isGroup
    
    record AbelianGroup : Set (a ⊔ ℓ) where 
        field
            _∙_ : Op₂ A
            ε : A
            _⁻¹ : Op₁ A
            ⦃ isAbelianGroup ⦄ : IsAbelianGroup _∙_ ε _⁻¹
        open IsAbelianGroup isAbelianGroup
    
    record Ring : Set (a ⊔ ℓ) where 
        field
            _+_ _*_ : Op₂ A
            -_ : Op₁ A
            𝟘 𝟙 : A
            ⦃ isRing ⦄ : IsRing _+_ _*_ 𝟘 𝟙 -_ 
        open IsRing isRing public
    
    record CommutativeRing : Set (a ⊔ ℓ) where 
        field
            _+_ _*_ : Op₂ A
            -_ : Op₁ A
            𝟘 𝟙 : A
            ⦃ isCommutativeRing ⦄ : IsCommutativeRing _+_ _*_ 𝟘 𝟙 -_ 
        open IsCommutativeRing isCommutativeRing public
    
    record Field : Set (a ⊔ ℓ) where 
        field
            _+_ _*_ : Op₂ A
            -_ _⁻¹ : Op₁ A
            𝟘 𝟙 : A
            ⦃ isField ⦄ : IsField _+_ _*_ 𝟘 𝟙 -_ _⁻¹
        open IsField isField public


