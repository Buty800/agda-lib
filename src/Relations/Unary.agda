{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Relations.Unary where
    open import Level public
    open import Data.Product using (Σ ; _×_)
    open import Data.Empty using (⊥; ¬_) 
    open import Data.Sum using (_⊎_)

    private 
        variable 
            a ℓ : Level

    Pred : Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
    Pred A ℓ = A → Set ℓ

    module _ {A : Set a} where
        
        infix  4 _⊆_ _∈_ _∉_
        infixl 6 _∪_
        infixl 7 _∩_

        _⊆_ : Pred A ℓ → Pred A ℓ → Set (a ⊔ ℓ)
        P ⊆ Q = ∀ {x} → P x → Q x

        _∩_ : Pred A ℓ → Pred A ℓ → Pred A ℓ
        P ∩ Q = λ x → P x × Q x

        _∪_ : Pred A ℓ → Pred A ℓ → Pred A ℓ
        P ∪ Q = λ x → P x ⊎ Q x

        ∅ : Pred A lzero 
        ∅ = λ _ → ⊥

        _∈_ : A → Pred A ℓ → Set ℓ
        x ∈ P = P x 

        _∉_ : A → Pred A ℓ → Set ℓ
        x ∉ P = ¬ P x 

        Empty : Pred A ℓ → Set (a ⊔ ℓ)
        Empty P = ∀ {x} → x ∉ P

        Inhabited : Pred A ℓ → Set (a ⊔ ℓ)
        Inhabited P = Σ A P
        


