{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Algebra.Core 
open import Relations
open import Data.Product using (π₁ ; π₂)
open import Functions using (_∘_)

open Setoid ⦃...⦄ public

module Algebra.Structures 
    {a ℓ : Level} {A : Set a} ⦃ _ : Setoid ℓ A ⦄ 
    where

        open import Algebra.Definitions _≈_

        -- =======================
        -- Magma 
        -- =======================

        record IsMagma (∙ : Op₂ A) : Set (a ⊔ ℓ) where 
            field
                cong : Congruent ∙ 

        -- =======================
        -- Semigroup
        -- =======================

        record IsSemigroup (∙ : Op₂ A) : Set (a ⊔ ℓ) where 
            field
                ⦃ isMagma ⦄ : IsMagma ∙ 
                assoc : Associative ∙ 
            open IsMagma isMagma public
        
        -- =======================
        -- Monoid
        -- =======================

        record IsMonoid (∙ : Op₂ A) (ε : A) : Set (a ⊔ ℓ) where
            field 
                ⦃ isSemigroup ⦄ : IsSemigroup ∙ 
                identity : Identity ε ∙ 
            open IsSemigroup isSemigroup public

            identityˡ : LeftIdentity ε ∙
            identityˡ = π₁ identity

            identityʳ : RightIdentity ε ∙
            identityʳ = π₂ identity
        
        -- =======================
        -- Group 
        -- =======================

        record IsGroup (∙ : Op₂ A) (ε : A) (⁻¹ : Op₁ A) : Set (a ⊔ ℓ) where
            field
                ⦃ isMonoid ⦄ : IsMonoid ∙ ε  
                inverse    : Inverse ε ⁻¹ ∙
            open IsMonoid isMonoid public 
            
            inverseˡ : LeftInverse ε ⁻¹ ∙ 
            inverseˡ = π₁ inverse

            inverseʳ : RightInverse ε ⁻¹ ∙
            inverseʳ = π₂ inverse

        record IsAbelianGroup (∙ : Op₂ A) (ε : A) (⁻¹ : Op₁ A) : Set (a ⊔ ℓ) where
            field
                ⦃ isGroup ⦄ : IsGroup ∙ ε ⁻¹
                comm : Commutative ∙
            open IsGroup isGroup public 
        
        -- =======================
        -- Ring 
        -- =======================
        
        record IsRing (+ * : Op₂ A) (𝟘 𝟙 : A) (- : Op₁ A) : Set (a ⊔ ℓ) where
            field
                ⦃ +-isAbelianGroup ⦄ : IsAbelianGroup + 𝟘 -
                ⦃ *-isMonoid ⦄       : IsMonoid * 𝟙 
                distrib : * DistributesOver +
            open IsAbelianGroup +-isAbelianGroup public
                renaming (
                    comm        to +-comm       ;
                    inverse     to +-inverse    ;
                    inverseˡ    to +-inverseˡ   ;
                    inverseʳ    to +-inverseʳ   ;
                    identity    to +-identity   ;
                    identityˡ   to +-identityˡ  ;
                    identityʳ   to +-identityʳ  ;
                    assoc       to +-assoc      ;
                    cong        to +-cong
                )
            open IsMonoid *-isMonoid public
                renaming (
                    identityˡ   to *-identityˡ  ;
                    identityʳ   to *-identityʳ  ;
                    assoc       to *-assoc      ;
                    cong        to *-cong  
                )
            
            distribˡ : * DistributesOverˡ +
            distribˡ = π₁ distrib

            distribʳ : * DistributesOverʳ +
            distribʳ = π₂ distrib
        
        record IsCommutativeRing (+ * : Op₂ A) (𝟘 𝟙 : A) (- : Op₁ A) : Set (a ⊔ ℓ) where
            field 
                ⦃ isRing ⦄ : IsRing + * 𝟘 𝟙 -
                *-comm : Commutative *
            open IsRing isRing public

        -- =======================
        -- Field 
        -- =======================

        record IsField (+ * : Op₂ A) (𝟘 𝟙 : A) (- ⁻¹ : Op₁ A) : Set (a ⊔ ℓ) where
            field
                ⦃ isCommutativeRing ⦄ : IsCommutativeRing + * 𝟘 𝟙 -
                *-inverse : {x : A} → (x ≉ 𝟘) → Inverse 𝟙 ⁻¹ * 
                non-trivial : 𝟘 ≉ 𝟙
            open IsCommutativeRing isCommutativeRing public

            *-inverseˡ : {x : A} → (x ≉ 𝟘) → LeftInverse 𝟙 ⁻¹ *
            *-inverseˡ = π₁ ∘ *-inverse

            *-inverseʳ : {x : A} → (x ≉ 𝟘) → RightInverse 𝟙 ⁻¹ *
            *-inverseʳ = (π₂ ∘ *-inverse)



