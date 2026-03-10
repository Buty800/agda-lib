{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Algebra.Core 
open import Relations.Structures
open import Relations.Core

module Relations.Equality.Structures  
    {ℓ ℓ′} {A : Set ℓ} (_≡_ : Rel₁ A ℓ′)
    where
    open import Algebra.Definitions _≡_

    record Equality : Setω where
        field 
            ⦃ isEquivalence ⦄ : Equivalence _≡_
            transport : ∀ {p} (P : A → Set p) {x y : A} → x ≡ y → P x → P y
        
        open Equivalence isEquivalence public
        open import Relations.Reasoning {A = A} _≡_ renaming (_≈⟨_⟩_ to _≡⟨_⟩_) public

        cong : (f : Op₁ A) → Congruent f
        cong f {x} {y} x≡y = transport (λ z → f x ≡ f z) x≡y refl
        
        private
            open import Relations.Definitions
            trans-ext : ∀ {n} → Transitivity (Extensional {n})
            trans-ext {zero} = trans
            trans-ext {suc n} eq1 eq2 x≡y = trans-ext {n} (eq1 x≡y) (eq2 refl)

        congₙ : ∀ {n} (f : Op n A) → Congruent f 
        congₙ {zero} f = refl 
        congₙ {suc zero} f = cong f
        congₙ {suc (suc n)} f {x} {y} p {a} {b} q = 
            trans-ext {n} (congₙ (f x) q) (congₙ g p)
            where 
                g : Op (suc n) A
                g z = f z b
