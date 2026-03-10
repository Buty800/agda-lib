{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Algebra.Core
open import Relations.Core
open import Relations.Structures
open import Data.Product
open import Data.Empty

module Algebra.Definitions 
    {ℓ ℓ′} {A : Set ℓ} ( _≈_ : Rel₁ A ℓ′ )
    where

    _≉_ : (x y : A) → Set _ 
    x ≉ y = ¬ (x ≈ y)

    Associative : Op₂ A → Set _
    Associative _∙_ = {x y z : A} → ((x ∙ y) ∙ z) ≈ (x ∙ (y ∙ z))

    Commutative : Op₂ A → Set _
    Commutative _∙_ = ∀ {x y} → (x ∙ y) ≈ (y ∙ x)

    LeftIdentity : A → Op₂ A → Set _
    LeftIdentity e _∙_ = ∀ {x} → (e ∙ x) ≈ x

    RightIdentity : A → Op₂ A → Set _
    RightIdentity e _∙_ = ∀ {x} → (x ∙ e) ≈ x

    Identity : A → Op₂ A → Set _
    Identity e _∙_ = LeftIdentity e _∙_ × RightIdentity e _∙_

    LeftAbsorb : A → Op₂ A → Set _
    LeftAbsorb e _∙_ = ∀ {x} → (e ∙ x) ≈ e 

    RightAbsorb : A → Op₂ A → Set _
    RightAbsorb e _∙_ = ∀ {x} → (x ∙ e) ≈ e

    Absorb : A → Op₂ A → Set _
    Absorb e _∙_ = LeftAbsorb e _∙_ × RightAbsorb e _∙_

    LeftInverse : A → Op₁ A → Op₂ A → Set _
    LeftInverse e _⁻¹ _∙_ = ∀ {x} → ((x ⁻¹) ∙ x) ≈ e

    RightInverse : A → Op₁ A → Op₂ A → Set _
    RightInverse e _⁻¹ _∙_ = ∀ {x} → (x ∙ (x ⁻¹)) ≈ e

    Inverse : A → Op₁ A → Op₂ A → Set _
    Inverse e _⁻¹ _∙_ = LeftInverse e _⁻¹ _∙_ × RightInverse e _⁻¹ _∙_

    _DistributesOverˡ_ : Op₂ A → Op₂ A → Set _
    _*_ DistributesOverˡ _+_ = ∀ {x y z} → (x * (y + z)) ≈ ((x * y) + (x * z))

    _DistributesOverʳ_ : Op₂ A → Op₂ A → Set _
    _*_ DistributesOverʳ _+_ = ∀ {x y z} → ((y + z) * x) ≈ ((y * x) + (z * x))

    _DistributesOver_ : Op₂ A → Op₂ A → Set _
    * DistributesOver + = (* DistributesOverˡ +) × (* DistributesOverʳ +)
    
    private
        ResultLevel : ℕ → Level → Level → Level
        ResultLevel zero    _ l2 = l2
        ResultLevel (suc n) l1 l2 = l1 ⊔ l2 ⊔ ResultLevel n l1 l2  

    Extensional : ∀ {n} → Op n A → Op n A → Set (ResultLevel n ℓ ℓ′) 
    Extensional {zero} f g = f ≈ g 
    Extensional {suc n} f g = ∀ {x y} → x ≈ y → Extensional (f x) (g y) 

    Congruent : ∀ {n} → Op n A → Set _ 
    Congruent f = Extensional f f 