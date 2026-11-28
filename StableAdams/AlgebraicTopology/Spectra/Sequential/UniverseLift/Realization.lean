module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Presheaf MonoidalCategory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

set_option backward.isDefEq.respectTransparency false in
theorem realULiftHomeo_simplex {X : SSet.{0}} {m : ℕ} (x : X _⦋m⦌)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    realULiftHomeo.{1, 0} X (simplex (K := SSet.uliftFunctor.{1, 0}.obj X) (ULift.up x) t) =
      simplex x t := by
  let j : X.Elementsᵒᵖ := op (X.elementsMk (op ⦋m⦌) x)
  let Y := SSet.uliftFunctor.{1, 0}
  let i := stdSimplexULiftIso.{1, 0}.app ⦋m⦌
  let g : (Δ[m] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm x
  let a : |(Δ[m] : SSet.{1})| := SSet.toTopSimplex.inv.app ⦋m⦌ ((SimplexCategory.toTopSet ⦋m⦌).symm t)
  have hleg : i.inv ≫ Y.map g =
      SSet.yonedaEquiv.symm
        (ULift.up x : (Y.obj X) _⦋m⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change ULift.up (X.map (𝟙 (op ⦋m⦌)) x) = ULift.up x
    rw [X.map_id] <;> rfl
  have hpoint : SSet.toTop.{1}.map (Y.map g) (SSet.toTop.{1}.map i.inv a) =
      simplex (K := Y.obj X) (ULift.up x) t := by
    rw [simplex_apply, ← hleg, Functor.map_comp] <;> rfl
  have hc := IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimit₁.{1, 0} X) (isColimit₂.{1, 0} X) (dIso.{1, 0} X) j
  have he := congrArg
    (fun z : TopCat.uliftFunctor.{1, 0}.obj (SSet.toTop.{0}.obj X) => z.down)
    (ConcreteCategory.congr_hom hc (SSet.toTop.{1}.map i.inv a))
  rw [← hpoint]
  change ((realULiftIso.{1, 0} X).hom
      (SSet.toTop.{1}.map (Y.map g) (SSet.toTop.{1}.map i.inv a))).down =
    (((TopCat.uliftFunctor.{1, 0}).map (SSet.toTop.{0}.map g))
      ((dIso.{1, 0} X).hom.app j (SSet.toTop.{1}.map i.inv a))).down at he
  change ((realULiftIso.{1, 0} X).hom
    (SSet.toTop.{1}.map (Y.map g) (SSet.toTop.{1}.map i.inv a))).down = simplex x t
  rw [he]
  have hi : SSet.toTop.{1}.map i.hom (SSet.toTop.{1}.map i.inv a) = a := by
    change (SSet.toTop.{1}.map i.inv ≫ SSet.toTop.{1}.map i.hom) a = a
    rw [← Functor.map_comp, i.inv_hom_id]
    exact ConcreteCategory.congr_hom (SSet.toTop.{1}.map_id (Δ[m] : SSet.{1})) a
  change (SSet.toTop.{0}.map g)
      (SSet.toTopSimplex.{0}.inv.app ⦋m⦌
        (ULift.up ((SSet.toTopSimplex.{1}.hom.app ⦋m⦌
          (SSet.toTop.{1}.map i.hom (SSet.toTop.{1}.map i.inv a))).down))) = simplex x t
  rw [hi, simplex_apply]
  have ht := ConcreteCategory.congr_hom (SSet.toTopSimplex.{1}.inv_hom_id_app ⦋m⦌)
    ((SimplexCategory.toTopSet ⦋m⦌).symm t)
  change SSet.toTopSimplex.{1}.hom.app ⦋m⦌ a = (SimplexCategory.toTopSet ⦋m⦌).symm t at ht
  rw [ht] <;> rfl

private theorem realStruct_on_simplex (E : Spectrum.{u}) (n m : ℕ)
    (x : (PtSSet.toSSet.obj (E.E n)) _⦋m⦌) (a : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    E.realStruct n (simplex x t, Spectrum.intervalHomeo.symm (simplex a t)) =
      simplex (K := PtSSet.toSSet.obj (E.E (n + 1))) (E.structApp n (op ⦋m⦌) (x, a)) t := by
  change SSet.toTop.map (E.structSimplicial n)
    ((coordEquiv _ _).symm (simplex x t, Spectrum.intervalHomeo
      (Spectrum.intervalHomeo.symm (simplex a t)))) = _
  rw [Homeomorph.apply_symm_apply]
  let p : (PtSSet.toSSet.obj (E.E n) ⊗ (Δ[1] : SSet.{u})) _⦋m⦌ := (x, a)
  have hp : (coordEquiv _ _).symm (simplex x t, simplex a t) = simplex p t := by
    rw [Equiv.symm_apply_eq, coordEquiv_apply]
    exact (coord_simplex _ _ p t).symm
  exact (congrArg (fun z => SSet.toTop.map (E.structSimplicial n) z) hp).trans
    (simplex_naturality (E.structSimplicial n) p t)

abbrev spectrumULRealHomeo (E : Spectrum.{0}) (n : ℕ) :
    |PtSSet.toSSet.obj ((spectrumULObj E).E n)| ≃ₜ |PtSSet.toSSet.obj (E.E n)| :=
  realULiftHomeo.{1, 0} (PtSSet.toSSet.obj (E.E n))

set_option backward.isDefEq.respectTransparency false in
theorem spectrumUL_realStruct (E : Spectrum.{0}) (n : ℕ)
    (x : |PtSSet.toSSet.obj ((spectrumULObj E).E n)|) (t : unitInterval) :
    spectrumULRealHomeo E (n + 1) ((spectrumULObj E).realStruct n (x, t)) =
      E.realStruct n (spectrumULRealHomeo E n x, t) := by
  let K := PtSSet.toSSet.obj ((spectrumULObj E).E n)
  let A : SSet.{1} := Δ[1]
  obtain ⟨m, z, s, hz⟩ := exists_simplex ((coordEquiv K A).symm (x, Spectrum.intervalHomeo t))
  have hcoord := congrArg (coordEquiv K A) hz
  rw [Equiv.apply_symm_apply, coordEquiv_apply, coord_simplex] at hcoord
  have hx : simplex z.1 s = x := congrArg Prod.fst hcoord
  have ht : Spectrum.intervalHomeo.{1}.symm (simplex z.2 s) = t := by
    have h := congrArg Prod.snd hcoord
    change simplex z.2 s = Spectrum.intervalHomeo.{1} t at h
    rw [h, Homeomorph.symm_apply_apply]
  let a : (Δ[1] : SSet.{0}) _⦋m⦌ :=
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2)
  have ha : Spectrum.intervalHomeo.{0}.symm (simplex a s) = t := by
    rw [← ht, simplex_stdSimplex, simplex_stdSimplex]
    simp [Spectrum.intervalHomeo, a]
  have hlevel : (spectrumULObj E).structApp n (op ⦋m⦌) (z.1, z.2) =
      ULift.up (E.structApp n (op ⦋m⦌) (z.1.down, a)) := by
    have hq : ULift.up (CircleQuotient.quot.{1}.app _ z.2).down =
        CircleQuotient.quot.{0}.app _ a := by
      change ULift.up (Circle.act (SSet.stdSimplex.objEquiv z.2).toOrderHom 1) =
        ULift.up (Circle.act (SSet.stdSimplex.objEquiv a).toOrderHom 1)
      rw [show SSet.stdSimplex.objEquiv a = SSet.stdSimplex.objEquiv z.2 from
        Equiv.apply_symm_apply _ _]
    unfold Spectrum.structApp spectrumULObj
    change ULift.up (((E.σ n).app _).toFun
      (PointedSmash.mk (ULift.up (CircleQuotient.quot.{1}.app _ z.2).down) z.1.down)) =
        ULift.up (((E.σ n).app _).toFun
          (PointedSmash.mk (CircleQuotient.quot.{0}.app _ a) z.1.down))
    rw [hq]
  conv_lhs =>
    rw [← hx, ← ht, realStruct_on_simplex, hlevel]
  change realULiftHomeo.{1, 0} _ (simplex (ULift.up _) s) = _
  rw [realULiftHomeo_simplex, ← hx]
  change simplex (K := PtSSet.toSSet.obj (E.E (n + 1)))
      (E.structApp n (op ⦋m⦌) (z.1.down, a)) s =
    E.realStruct n (realULiftHomeo.{1, 0} (PtSSet.toSSet.obj (E.E n))
      (simplex (ULift.up z.1.down) s), t)
  rw [realULiftHomeo_simplex, ← ha, realStruct_on_simplex]

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
