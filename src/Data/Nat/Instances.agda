{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Data.Nat.Core 
open import Algebra.Structures
open import Algebra.Classes
open import Relations
open import Relations.Equality.Structures

module Data.Nat.Instances 
    {ℓ} {_≡_ : Rel₁ ℕ ℓ} ⦃ _ : Equality _≡_ ⦄ 
    where 
    
    open import Data.Nat.Properties {_≡_ = _≡_}
    open import Relations.Equality.Instances
    open Equality ⦃...⦄

    instance 

        +-isSemigroup : IsSemigroup _+_
        +-isSemigroup .IsSemigroup.assoc {x} = +-assoc {x} 
        
        +-Semigroup : Semigroup ℕ 
        +-Semigroup .Semigroup._∙_ = _+_

        +-ismonoid : IsMonoid _+_ 0
        +-ismonoid .IsMonoid.identity = +-identity

        +-Monoid : Monoid ℕ 
        +-Monoid .Monoid._∙_ = _+_
        +-Monoid .Monoid.ε = 0

        *-isSemigroup : IsSemigroup _*_
        *-isSemigroup .IsSemigroup.assoc {x} = *-assoc {x} 

        *-Semigroup : Semigroup ℕ 
        *-Semigroup .Semigroup._∙_ = _*_

        *-ismonoid : IsMonoid _*_ 1
        *-ismonoid .IsMonoid.identity = *-identity

        *-Monoid : Monoid ℕ 
        *-Monoid .Monoid._∙_ = _*_
        *-Monoid .Monoid.ε = 1
