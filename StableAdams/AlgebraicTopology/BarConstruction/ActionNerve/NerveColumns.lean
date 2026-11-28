module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.ActionNerve
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal action nerve as a bisimplicial diagonal

For a simplicial action `D` of a group `H` on a simplicial set `X`, the diagonal action nerve `ptDiag D`
(`s`-simplices `X_s × H^s`) is the diagonal of the bisimplicial set `nerveBis D` whose column in nerve degree
`a` is `X × H^a` (`diagNerveBisIso`). Hence a coordinate functor with a bijective, object-independent group map
whose object map is an `R`-chain quasi-isomorphism of simplicial sets induces an `R`-chain quasi-isomorphism of
diagonal action nerves (`chainQI_ptDiagHom_of_objects`), by the columnwise comparison
`quasiIso_diag_of_columnwise`. This is the homotopy-orbit comparison for equivariant maps.
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {X : SimplexCategoryᵒᵖ ⥤ Type} {H : Type} [Group H] (D : SimpActData X H)

/-- **The bisimplicial action nerve**: outer index the nerve degree `a`, column `X × H^a`. -/
def nerveBis (D : SimpActData X H) : SimplicialObject SSet.{0} where
  obj a := StableAdams.ArithmeticFractureSquare.Bar.prodConst X (Fin a.unop.len → H)
  map α :=
    { app := fun b => TypeCat.ofHom (nerveOp (D.act b) α.unop)
      naturality := fun _ _ β => ConcreteCategory.hom_ext _ _ fun p => D.nerveOp_map β α.unop p }
  map_id _ := NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun p => nerveOp_id (D.act b) p)
  map_comp α β := NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun p =>
    nerveOp_comp (D.act b) β.unop α.unop p)

/-- **`ptDiag D` is the diagonal of the bisimplicial action nerve.** -/
def diagNerveBisIso (D : SimpActData X H) : StableAdams.ArithmeticFractureSquare.SimplicialFiltration.diagFunctor.obj (nerveBis D) ≅ ptDiag D :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => ConcreteCategory.hom_ext _ _ fun p =>
    (D.nerveOp_map θ θ.unop p).symm

variable {X' : SimplexCategoryᵒᵖ ⥤ Type} {H' : Type} [Group H'] {D' : SimpActData X' H'} {D}

/-- The object map of a simplicial coordinate functor, as a map of simplicial sets. -/
def SimpCoord.objMap (Ψ : SimpCoord D D') : X ⟶ X' where
  app s := TypeCat.ofHom (Ψ.Φ s).F
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun x => (Ψ.F_natural α x).symm

/-- The bisimplicial map of a coordinate functor whose group map is object-independent. -/
def nerveBisMap (Ψ : SimpCoord D D') (φ : H →* H') (hL : ∀ s x g, (Ψ.Φ s).L x g = φ g) :
    nerveBis D ⟶ nerveBis D' where
  app a :=
    { app := fun b => TypeCat.ofHom fun (p : X.obj b × (Fin a.unop.len → H)) => ((Ψ.Φ b).F p.1, fun k => φ (p.2 k))
      naturality := fun _ _ β => by
        ext p : 3
        exact Prod.ext (Ψ.F_natural β p.1).symm rfl }
  naturality a a' α := NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨x, g⟩ := p
    change ((Ψ.Φ b).F (nerveOp (D.act b) α.unop (x, g)).1, fun k => φ ((nerveOp (D.act b) α.unop (x, g)).2 k)) =
      nerveOp (D'.act b) α.unop ((Ψ.Φ b).F x, fun k => φ (g k))
    have h := (CoordFunctor.op_nerveOp (Ψ.Φ b) α.unop (x, g)).symm
    have e : ∀ {r : ℕ} (p : (X.obj b) × (Fin r → H)), (Ψ.Φ b).op p = ((Ψ.Φ b).F p.1, fun k => φ (p.2 k)) :=
      fun p => Prod.ext rfl (funext fun k => hL b _ _)
    rw [e, e] at h
    exact h.symm)

lemma diag_nerveBisMap (Ψ : SimpCoord D D') (φ : H →* H') (hL : ∀ s x g, (Ψ.Φ s).L x g = φ g) :
    (diagNerveBisIso D).inv ≫ StableAdams.ArithmeticFractureSquare.SimplicialFiltration.diagFunctor.map (nerveBisMap Ψ φ hL) ≫
      (diagNerveBisIso D').hom = Ψ.ptDiagHom :=
  NatTrans.ext (funext fun s => by
    ext p : 3
    exact Prod.ext rfl (funext fun k => (hL s _ _).symm))

variable (R : Type) [CommRing R]

/-- **Equivariant chain quasi-isomorphisms induce chain quasi-isomorphisms of diagonal action nerves**, for a
bijective object-independent group map. -/
theorem chainQI_ptDiagHom_of_objects (Ψ : SimpCoord D D') (φ : H →* H') (hφ : Function.Bijective φ)
    (hL : ∀ s x g, (Ψ.Φ s).L x g = φ g) (hF : StableAdams.ArithmeticFractureSquare.Bar.ChainQI R Ψ.objMap) :
    StableAdams.ArithmeticFractureSquare.Bar.ChainQI R Ψ.ptDiagHom := by
  rw [← diag_nerveBisMap Ψ φ hL]
  refine StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _)
    (StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R ?_ (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _))
  refine StableAdams.ArithmeticFractureSquare.SimplicialFiltration.quasiIso_diag_of_columnwise _ fun a => ?_
  let e : StableAdams.ArithmeticFractureSquare.Bar.prodConst X' (Fin a → H) ≅ StableAdams.ArithmeticFractureSquare.Bar.prodConst X' (Fin a → H') :=
    NatIso.ofComponents (fun b => (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective φ hφ))).toIso) fun _ => rfl
  have h1 := StableAdams.ArithmeticFractureSquare.Bar.quasiIso_prodConstMap R Ψ.objMap (Fin a → H) hF
  have h2 : (nerveBisMap Ψ φ hL).app (op ⦋a⦌) = StableAdams.ArithmeticFractureSquare.Bar.prodConstMap Ψ.objMap (Fin a → H) ≫ e.hom := by
    ext b : 3
    rfl
  change StableAdams.ArithmeticFractureSquare.Bar.ChainQI R ((nerveBisMap Ψ φ hL).app (op ⦋a⦌))
  rw [h2]
  have : IsIso e.hom := e.isIso_hom
  exact StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R h1 (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R e.hom)

end StableAdams.ArithmeticFractureSquare.PointNerve
