module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.SquareLift
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivialization of a Kan fibration over a standard simplex: restriction to inverse images

Both maps `rp : P ⟶ F ⊗ Δ[a]`, `incl : F ⊗ Δ[a] ⟶ P` and both homotopies lie over `Δ[a]`, with
the homotopies over their starting base point. Hence for every simplicial subset `C ≤ Δ[a]`
(in particular the boundary `∂Δ[a]` and the vertices), they restrict to the inverse-image pairs
`(P, p⁻¹ C)` and `(F ⊗ Δ[a], F ⊗ C)`, giving morphisms of pairs (`SSetPair`) inverse to each other
up to homotopies of pairs (`SSetPair.Homotopy`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-! ### Generic restriction of maps and homotopies to subcomplexes -/

section Generic

variable {X Y : SSet.{u}}

/-- The restriction `A ⟶ B` of `f : X ⟶ Y` when `A ≤ f⁻¹ B`. -/
noncomputable def restrictHom (f : X ⟶ Y) (A : X.Subcomplex) (B : Y.Subcomplex)
    (h : A ≤ B.preimage f) : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
  Subcomplex.homOfLE h ≫ B.fromPreimage f

@[reassoc (attr := simp)]
lemma restrictHom_ι (f : X ⟶ Y) (A : X.Subcomplex) (B : Y.Subcomplex)
    (h : A ≤ B.preimage f) : restrictHom f A B h ≫ B.ι = A.ι ≫ f := rfl

/-- The restriction of a homotopy `X ⊗ Δ[1] ⟶ Y` sending `A ⊗ Δ[1]` into `B`. -/
noncomputable def restrictHomotopyMap (H : X ⊗ Δ[1] ⟶ Y) (A : X.Subcomplex) (B : Y.Subcomplex)
    (hH : A.preimage (fst X Δ[1]) ≤ B.preimage H) :
    (A : SSet.{u}) ⊗ Δ[1] ⟶ (B : SSet.{u}) :=
  Subcomplex.lift (A.ι ▷ Δ[1] ≫ H) (by
    rintro n _ ⟨⟨x, t⟩, rfl⟩
    exact hH _ (show (x.1, t) ∈ (A.preimage (fst X Δ[1])).obj n from x.2))

@[reassoc (attr := simp)]
lemma restrictHomotopyMap_ι (H : X ⊗ Δ[1] ⟶ Y) (A : X.Subcomplex) (B : Y.Subcomplex)
    (hH : A.preimage (fst X Δ[1]) ≤ B.preimage H) :
    restrictHomotopyMap H A B hH ≫ B.ι = A.ι ▷ Δ[1] ≫ H := rfl

/-- A homotopy of pairs `(X, A) ⟶ (Y, B)` from a homotopy `h` of the ambient maps sending
`A ⊗ Δ[1]` into `B`. -/
noncomputable def pairHomotopy {A : X.Subcomplex} {B : Y.Subcomplex} {φ ψ : A.pair ⟶ B.pair}
    (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = φ.right) (h₁ : ι₁ ≫ h = ψ.right)
    (hH : A.preimage (fst X Δ[1]) ≤ B.preimage h) :
    SSetPair.Homotopy φ ψ where
  left := mkHomotopy (X := (A : SSet.{u})) (Y := (B : SSet.{u})) (f := φ.left) (g := ψ.left)
    (restrictHomotopyMap h A B hH)
    (by
      refine (cancel_mono B.ι).1 ?_
      rw [Category.assoc, restrictHomotopyMap_ι]
      exact (ι₀_comp_assoc _ _).trans ((congrArg (A.ι ≫ ·) h₀).trans
        (Arrow.w (SSetPair.forget.map φ)).symm))
    (by
      refine (cancel_mono B.ι).1 ?_
      rw [Category.assoc, restrictHomotopyMap_ι]
      exact (ι₁_comp_assoc _ _).trans ((congrArg (A.ι ≫ ·) h₁).trans
        (Arrow.w (SSetPair.forget.map ψ)).symm))
  right := mkHomotopy h h₀ h₁
  w := rfl

/-- A map lying over `q' = f ≫ q` sends every inverse image `q'⁻¹ C` onto `q⁻¹ C`. -/
lemma preimage_preimage_of_comp {Z : SSet.{u}} (f : X ⟶ Y) (q : Y ⟶ Z) (q' : X ⟶ Z)
    (hf : f ≫ q = q') (C : Z.Subcomplex) : (C.preimage q).preimage f = C.preimage q' := by
  rw [← Subcomplex.preimage_comp, hf]

/-- A homotopy `H` with `H ≫ q = fst ≫ q` sends `(q⁻¹ C) ⊗ Δ[1]` into `q⁻¹ C`. -/
lemma preimage_homotopy_of_comp {Z : SSet.{u}} (H : X ⊗ Δ[1] ⟶ X) (q : X ⟶ Z)
    (hH : H ≫ q = fst X Δ[1] ≫ q) (C : Z.Subcomplex) :
    (C.preimage q).preimage H = (C.preimage q).preimage (fst X Δ[1]) :=
  preimage_preimage_of_comp H q _ hH C |>.trans
    (preimage_preimage_of_comp (fst X Δ[1]) q _ rfl C).symm

end Generic

/-! ### The trivialization restricted to inverse-image pairs -/

variable {P : SSet.{u}} {a : ℕ} (p : P ⟶ Δ[a]) [Fibration p] (C : (Δ[a] : SSet.{u}).Subcomplex)

/-- `F ⊗ C ⊆ F ⊗ Δ[a]`, the inverse image of `C` under the projection. -/
abbrev fibProd : ((fib p : SSet.{u}) ⊗ Δ[a]).Subcomplex := C.preimage (snd _ _)

/-- **`rp` sends `p⁻¹ C` exactly onto the preimage of `F ⊗ C`.** -/
lemma preimage_rp : (fibProd p C).preimage (rp p) = C.preimage p :=
  preimage_preimage_of_comp _ _ _ (rp_snd p) C

/-- **`incl` sends `F ⊗ C` exactly onto the preimage of `p⁻¹ C`.** -/
lemma preimage_incl : (C.preimage p).preimage (incl p) = fibProd p C :=
  preimage_preimage_of_comp _ _ _ (incl_comp p) C

/-- **The homotopy `rp ≫ incl ≃ 𝟙` sends `(p⁻¹ C) ⊗ Δ[1]` into `p⁻¹ C`.** -/
lemma preimage_homotopyRpIncl :
    (C.preimage p).preimage (homotopyRpIncl p).h = (C.preimage p).preimage (fst P Δ[1]) :=
  preimage_homotopy_of_comp _ p (homotopyRpIncl_h_comp p) C

/-- **The homotopy `𝟙 ≃ incl ≫ rp` sends `(F ⊗ C) ⊗ Δ[1]` into `F ⊗ C`.** -/
lemma preimage_homotopyInclRp :
    (fibProd p C).preimage (homotopyInclRp p).h = (fibProd p C).preimage (fst _ Δ[1]) :=
  preimage_homotopy_of_comp _ (snd _ _) (homotopyInclRp_h_snd p) C

/-- `rp` as a morphism of pairs `(P, p⁻¹ C) ⟶ (F ⊗ Δ[a], F ⊗ C)`. -/
noncomputable def rpPair : (C.preimage p).pair ⟶ (fibProd p C).pair :=
  SSetPair.homMk (restrictHom (rp p) _ _ (preimage_rp p C).ge) (rp p) rfl

/-- `incl` as a morphism of pairs `(F ⊗ Δ[a], F ⊗ C) ⟶ (P, p⁻¹ C)`. -/
noncomputable def inclPair : (fibProd p C).pair ⟶ (C.preimage p).pair :=
  SSetPair.homMk (restrictHom (incl p) _ _ (preimage_incl p C).ge) (incl p) rfl

@[simp] lemma rpPair_right : (rpPair p C).right = rp p := rfl
@[simp] lemma inclPair_right : (inclPair p C).right = incl p := rfl

/-- **The homotopy of pairs `rp ≫ incl ≃ 𝟙` on `(P, p⁻¹ C)`.** -/
noncomputable def pairHomotopyRpIncl : SSetPair.Homotopy (rpPair p C ≫ inclPair p C) (𝟙 _) :=
  pairHomotopy (homotopyRpIncl p).h (homotopyRpIncl p).h₀ (homotopyRpIncl p).h₁
    (preimage_homotopyRpIncl p C).ge

/-- **The homotopy of pairs `𝟙 ≃ incl ≫ rp` on `(F ⊗ Δ[a], F ⊗ C)`.** -/
noncomputable def pairHomotopyInclRp : SSetPair.Homotopy (𝟙 _) (inclPair p C ≫ rpPair p C) :=
  pairHomotopy (homotopyInclRp p).h (homotopyInclRp p).h₀ (homotopyInclRp p).h₁
    (preimage_homotopyInclRp p C).ge

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
