{-# OPTIONS --safe --without-K --cubical-compatible #-}

open import Relations.Core

module Relations.Equality.PropositionalEquality.Core where
       
    open import Agda.Builtin.Equality public

    private variable 
        ℓ ℓ′ : Level

    sym :  {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x 
    sym refl = refl 

    trans : {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z 
    trans refl refl = refl 
    
    cong : {A B : Set ℓ} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
    cong f refl = refl

    transport : {A : Set ℓ} (B : A → Set ℓ′) {x y : A} (p : x ≡ y) → B x → B y 
    transport _ refl x = x 
