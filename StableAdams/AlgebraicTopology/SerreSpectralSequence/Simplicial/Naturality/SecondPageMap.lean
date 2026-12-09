module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.ExactCoupleHom
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.EdgeMap
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.DegenerateCouple
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.FilteredSimplicialSet
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# The map of `E²`-pages induced by a filtered simplicial map

For a simplicial map `φ : X ⟶ X'` carrying the filtration `fil` into `fil'`, `E2Map` is the induced
map `E²_{p,q}(fil) ⟶ E²_{p,q}(fil')` of the couples `FilteredCouple.ofSSet`. It is compatible with
composition (`E2Map_comp`), with the base edge maps (`edgeBase_E2Map`) and with the transgression
(`transgression_E2Map`). `E2MapSquare` and `edgeBase_E2MapSquare` are the versions for the
skeletal filtrations over the bases and a commutative square `φ ≫ g = f ≫ ψ`.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R]

/-! ### The filtered simplicial set -/

section Concrete

variable (A : ModuleCat.{u} R) {X X' : SSet.{u}} (φ : X ⟶ X') {fil : ℕ → X.Subcomplex}
  {fil' : ℕ → X'.Subcomplex} (hmono : Monotone fil) (hmono' : Monotone fil')
  (hφ : ∀ d, fil d ≤ (fil' d).preimage φ)

/-- The map `E²_{p,q}(fil) ⟶ E²_{p,q}(fil')` induced by a simplicial map `φ : X ⟶ X'` carrying the
filtration `fil` into `fil'`. -/
noncomputable def E2Map (p q : ℕ) : E2 A fil hmono p q ⟶ E2 A fil' hmono' p q :=
  (ExactCouple.ofSSetHom A φ hmono hmono' hφ).E2map p q

/-- The map `E2Map` induced by a composite is the composite of the induced maps. -/
theorem E2Map_comp {X'' : SSet.{u}} {fil'' : ℕ → X''.Subcomplex} (hmono'' : Monotone fil'')
    (φ' : X' ⟶ X'') (hφ' : ∀ d, fil' d ≤ (fil'' d).preimage φ')
    (hφφ' : ∀ d, fil d ≤ (fil'' d).preimage (φ ≫ φ')) (p q : ℕ) :
    E2Map A (φ ≫ φ') hmono hmono'' hφφ' p q =
      E2Map A φ hmono hmono' hφ p q ≫ E2Map A φ' hmono' hmono'' hφ' p q := by
  unfold E2Map
  rw [ExactCouple.ofSSetHom_comp A hmono hmono' hmono'' φ φ' hφ hφ' hφφ']
  exact ExactCouple.Hom.E2map_comp _ _ p q

variable (hbot : fil 0 = ⊥) (hbot' : fil' 0 = ⊥)
  (hfil : ∀ N : ℕ, ∀ x : X _⦋N⦌, x ∈ (fil (N + 1)).obj (op ⦋N⦌))
  (hfil' : ∀ N : ℕ, ∀ x : X' _⦋N⦌, x ∈ (fil' (N + 1)).obj (op ⦋N⦌))

include hmono hmono' hφ hbot hbot' hfil hfil'

/-- **Naturality of the base edge map**: `H(φ) ≫ edgeBase' = edgeBase ≫ E2Map`. -/
theorem edgeBase_E2Map (p : ℕ) :
    SSet.homologyMap φ A p ≫ edgeBase A fil' hmono' hbot' hfil' p =
      edgeBase A fil hmono hbot hfil p ≫ E2Map A φ hmono hmono' hφ p 0 :=
  (FilteredCouple.ofSSetHom A φ hmono hmono' hφ hbot hbot' hfil hfil').edgeBase_comm p

/-- **Naturality of the transgression**: for both filtered simplicial sets satisfying the
vanishing hypotheses of `FilteredCouple.transgression`, `E2Map ≫ τ' = τ ≫ E2Map`. -/
theorem transgression_E2Map (n : ℕ)
    (hV : ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 → IsZero (E2 A fil hmono p s))
    (hV' : ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b → IsZero (E2 A fil hmono a b))
    (hW : ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 → IsZero (E2 A fil' hmono' p s))
    (hW' : ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b → IsZero (E2 A fil' hmono' a b)) :
    E2Map A φ hmono hmono' hφ (n + 1 + 1) 0 ≫
        (FilteredCouple.ofSSet A fil' hmono' hbot' hfil').transgression n hW hW' =
      (FilteredCouple.ofSSet A fil hmono hbot hfil).transgression n hV hV' ≫
        E2Map A φ hmono hmono' hφ 0 (n + 1) :=
  (FilteredCouple.ofSSetHom A φ hmono hmono' hφ hbot hbot' hfil hfil').transgression_comm n
    hV hV' hW hW'

end Concrete

/-! ### Commutative squares -/

section Square

variable (A : ModuleCat.{u} R) {X X' Y Y' : SSet.{u}} (f : X ⟶ Y) (g : X' ⟶ Y') (φ : X ⟶ X')
  (ψ : Y ⟶ Y') (hsq : φ ≫ g = f ≫ ψ)

/-- The map `E²_{p,q} ⟶ E²_{p,q}` of the Serre couples (for the skeletal filtrations over the bases)
induced by a commutative square `φ ≫ g = f ≫ ψ` of simplicial sets. -/
noncomputable def E2MapSquare (p q : ℕ) :
    E2 A (fil f) (fil_mono f) p q ⟶ E2 A (fil g) (fil_mono g) p q :=
  E2Map A φ (fil_mono f) (fil_mono g) (fil_le_preimage_fil f g φ ψ hsq) p q

/-- **Naturality of the base edge map** for a commutative square `φ ≫ g = f ≫ ψ`. -/
theorem edgeBase_E2MapSquare (p : ℕ) :
    SSet.homologyMap φ A p ≫
        edgeBase A (fil g) (fil_mono g) (fil_zero g)
          (fun N x => mem_fil_of_lt g (Nat.lt_succ_self N) x) p =
      edgeBase A (fil f) (fil_mono f) (fil_zero f)
          (fun N x => mem_fil_of_lt f (Nat.lt_succ_self N) x) p ≫ E2MapSquare A f g φ ψ hsq p 0 :=
  edgeBase_E2Map A φ (fil_mono f) (fil_mono g) (fil_le_preimage_fil f g φ ψ hsq) (fil_zero f)
    (fil_zero g) (fun N x => mem_fil_of_lt f (Nat.lt_succ_self N) x)
    (fun N x => mem_fil_of_lt g (Nat.lt_succ_self N) x) p

end Square

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
