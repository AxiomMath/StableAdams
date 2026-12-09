module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSum
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.TransportedSingleton
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}} {ι : Type}

theorem native_mcast_eq_of_heq {a b : ℕ} (e : a = b) {x : P.M a} {y : P.M b}
    (h : HEq x y) : mcast (P := P) e x = y := by
  subst b
  exact eq_of_heq h

theorem native_mcast_heq {a b : ℕ} (e : a = b) (x : P.M a) :
    HEq (mcast (P := P) e x) x := by
  subst b
  rfl

theorem native_orderedLabel_aligned {r s : ι → ℕ} (e : ∀ i, r i = s i)
    (x : ∀ i, P.M (r i)) (y : ∀ i, P.M (s i)) (l : List ι) (h : ∀ i, HEq (x i) (y i))
    (hl : (l.map r).sum = (l.map s).sum) :
    mcast (P := P) hl (orderedLabel x l) = orderedLabel y l := by
  have hx : (fun i ↦ mcast (P := P) (e i) (x i)) = y :=
    funext fun i ↦ native_mcast_eq_of_heq (e i) (h i)
  exact (orderedLabel_cast e x l hl).trans (congrArg (orderedLabel · l) hx)

theorem native_label_product_aligned {n m : ℕ} (e : n = m)
    {a b c d : P.M n} {a' b' c' d' : P.M m}
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    (h : a * b = c * d) : a' * b' = c' * d' := by
  subst m
  rw [← eq_of_heq ha, ← eq_of_heq hb, ← eq_of_heq hc, ← eq_of_heq hd]
  exact h

end StableAdams.EvenPicardSpectrum.MayRectification
