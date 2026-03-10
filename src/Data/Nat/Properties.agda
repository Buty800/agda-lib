{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations
open import Data.Product
open import Data.Nat.Core
open import Relations.Equality.Structures

module Data.Nat.Properties 
    {ℓ} { _≡_ : Rel₁ ℕ ℓ } ⦃ _ : Equality _≡_ ⦄ 
    where
    
    open import Algebra.Definitions _≡_ 
    open Equality ⦃ ... ⦄

    -- =================
    -- + Propeties
    -- =================

    +-suc : ∀ {x y} → (x + suc y) ≡ (suc (x + y))
    +-suc {zero} = refl
    +-suc {suc m} {n} = cong suc +-suc 

    +-assoc : Associative _+_
    +-assoc {zero} = refl
    +-assoc {suc x} {y} {z} = cong suc (+-assoc {x}) 
    
    +-identityˡ : LeftIdentity 0 _+_
    +-identityˡ = refl

    +-identityʳ : RightIdentity 0 _+_
    +-identityʳ {zero}  = refl
    +-identityʳ {suc n} =  cong suc +-identityʳ

    +-identity : Identity 0 _+_
    +-identity = +-identityˡ , +-identityʳ 

    +-comm : Commutative _+_
    +-comm {zero} {y} = sym +-identityʳ
    +-comm {suc x} {y} =
            suc x + y
        ≡⟨ refl ⟩
            suc (x + y)
        ≡⟨ cong suc (+-comm {x}) ⟩
            suc (y + x)
        ≡⟨  sym +-suc ⟩
            y + suc x
        ∎  

    -- =================
    -- * Propeties
    -- =================

    *-suc : ∀ {x y} → (x * suc y) ≡ (x + x * y)
    *-suc {zero} {y} = refl
    *-suc {suc x} {y} = 
            suc x * suc y
        ≡⟨ refl ⟩
            suc y + x * suc y
        ≡⟨ cong (suc y +_) (*-suc {x}) ⟩
            suc y + (x + x * y)
        ≡⟨ refl ⟩
            suc (y + (x + x * y)) 
        ≡⟨ cong suc (sym (+-assoc {y})) ⟩
            suc (y + x + x * y)
        ≡⟨ cong suc (cong (_+ x * y) (+-comm {y})) ⟩
            suc (x + y + x * y)
        ≡⟨ cong suc (+-assoc {x}) ⟩
            suc (x + (y + x * y))
        ≡⟨ cong suc (cong (x +_) refl) ⟩
            suc (x + suc x * y)
        ≡⟨ refl ⟩
            suc x + suc x * y
        ∎


    *-zeroˡ : LeftAbsorb 0 _*_
    *-zeroˡ = refl 

    *-zeroʳ : RightAbsorb 0 _*_
    *-zeroʳ {zero} = refl
    *-zeroʳ {suc n} = *-zeroʳ {n} 

    *-zero : Absorb 0 _*_
    *-zero .π₁ {x} = *-zeroˡ {x}
    *-zero .π₂ {x} = *-zeroʳ {x}

    *-identityˡ : LeftIdentity 1 _*_
    *-identityˡ = +-identityʳ

    *-identityʳ : RightIdentity 1 _*_
    *-identityʳ {zero} = refl
    *-identityʳ {suc x} = cong suc *-identityʳ 

    *-identity : Identity 1 _*_
    *-identity = *-identityˡ , *-identityʳ

    *-comm : Commutative _*_
    *-comm {zero} {y} = sym (*-zeroʳ {y}) 
    *-comm {suc x} {y} = 
            suc x * y
        ≡⟨ refl ⟩
            y + x * y
        ≡⟨ cong (y +_) (*-comm {x}) ⟩
            y + y * x
        ≡⟨ sym (*-suc {y}) ⟩
            y * suc x 
        ∎

    *-+-distribʳ : _*_ DistributesOverʳ _+_
    *-+-distribʳ {x} {zero} {z} = refl 
    *-+-distribʳ {x} {suc y} {z} = 
            (suc y + z) * x 
        ≡⟨ refl ⟩
            x + (y + z) * x
        ≡⟨ cong (x +_) (*-+-distribʳ {x} {y} {z}) ⟩
            x + (y * x + z * x)
        ≡⟨ sym (+-assoc {x}) ⟩
            (x + y * x) + z * x
        ≡⟨ cong (_+ z * x) refl ⟩
            suc y * x + z * x
        ∎

    *-+-distribˡ : _*_ DistributesOverˡ _+_
    *-+-distribˡ {x} {y} {z} = 
            x * (y + z)
        ≡⟨ *-comm {x} ⟩
            (y + z) * x
        ≡⟨ *-+-distribʳ {x} {y} {z} ⟩
            y * x + z * x 
        ≡⟨ congₙ _+_ (*-comm {y}) (*-comm {z}) ⟩
            x * y + x * z
        ∎

    *-+-distrib : _*_ DistributesOver _+_
    *-+-distrib .π₁ {x} {y} {z} = *-+-distribˡ {x} {y} {z}
    *-+-distrib .π₂ {x} {y} {z} = *-+-distribʳ {x} {y} {z}

    *-assoc : Associative _*_
    *-assoc {zero} = refl
    *-assoc {suc x} {y} {z} =
            suc x * y * z
        ≡⟨ refl ⟩
            (y + x * y) * z
        ≡⟨ *-+-distribʳ {z} {y} ⟩
            y * z + x * y * z
        ≡⟨ cong (y * z +_) (*-assoc {x}) ⟩
            y * z + x * (y * z)
        ≡⟨ refl ⟩
            suc x * (y * z)
        ∎