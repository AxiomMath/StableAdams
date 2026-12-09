module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q` is a functor with a natural unit `E → Q E`
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Spectrum

open PtTop PtSSet

section

variable {E E' E'' : Spectrum.{u}} (f : E ⟶ E') (g : E' ⟶ E'')

lemma unitPt_naturality (n : ℕ) :
    E.unitPt n ≫ singMap (realMap f n) = f.f n ≫ E'.unitPt n := by
  have h := sSetTopAdj.unit.naturality (toSSet.map (f.f n))
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext ?_)
  have hK := NatTrans.congr_app h K
  funext x
  have hx := ConcreteCategory.congr_hom hK (x : (PtSSet.toSSet.obj (E.E n)).obj K)
  change ((TopCat.toSSet.map (SSet.toTop.map (toSSet.map (f.f n)))).app K)
      (((sSetTopAdj.unit.app (toSSet.obj (E.E n))).app K) x) =
    (sSetTopAdj.unit.app (toSSet.obj (E'.E n))).app K (((toSSet.map (f.f n)).app K) x)
  exact hx.symm

lemma realMap_id (n : ℕ) : realMap (𝟙 E) n = 𝟙 _ := by
  apply PtTop.hom_ext
  change (SSet.toTop.map (toSSet.map (𝟙 (E.E n)))).hom = ContinuousMap.id _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma realMap_comp (n : ℕ) : realMap (f ≫ g) n = realMap f n ≫ realMap g n := by
  apply PtTop.hom_ext
  change (SSet.toTop.map (toSSet.map (f.f n ≫ g.f n))).hom = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

lemma qTermMap_id (n i : ℕ) : qTermMap (𝟙 E) n i = 𝟙 _ := by
  unfold qTermMap
  rw [realMap_id, CategoryTheory.Functor.map_id]
  rfl

lemma qTermMap_comp (n i : ℕ) : qTermMap (f ≫ g) n i = qTermMap f n i ≫ qTermMap g n i := by
  unfold qTermMap
  rw [realMap_comp, CategoryTheory.Functor.map_comp]
  rfl

lemma qMap_id (n : ℕ) : qMap (𝟙 E) n = 𝟙 _ := by
  apply colimit.hom_ext
  intro i
  exact (ι_qMap _ n i).trans ((congrArg (· ≫ colimit.ι (E.qDiagram n) i) (qTermMap_id n i)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

lemma qMap_comp (n : ℕ) : qMap (f ≫ g) n = qMap f n ≫ qMap g n := by
  apply colimit.hom_ext
  intro i
  refine (ι_qMap _ n i).trans ?_
  refine (congrArg (· ≫ colimit.ι (E''.qDiagram n) i) (qTermMap_comp f g n i)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (qTermMap f n i ≫ ·) (ι_qMap g n i).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ qMap g n) (ι_qMap f n i).symm).trans ?_
  exact Category.assoc _ _ _

/-- Naturality of the unit `E → Q E`. -/
lemma qUnit_naturality (n : ℕ) : f.f n ≫ E'.qUnit n = E.qUnit n ≫ qMap f n := by
  unfold qUnit
  have h0 := ι_qMap f n 0
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ eqToHom (E'.qTerm_zero n).symm ≫
    colimit.ι (E'.qDiagram n) 0) (unitPt_naturality f n).symm) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (E.unitPt n ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (eqToHom (E.qTerm_zero n).symm ≫ ·) h0.symm)
  exact congrArg (singMap (realMap f n) ≫ ·) (Category.id_comp _)

end

/-- The Ω-spectrum replacement functor `Q`. -/
@[simps]
noncomputable def qFunctor : Spectrum.{u} ⥤ Spectrum.{u} where
  obj E := E.qSpectrum
  map f := qMapHom f
  map_id E := Spectrum.hom_ext fun n => qMap_id n
  map_comp f g := Spectrum.hom_ext fun n => qMap_comp f g n

/-- The natural transformation `𝟭 ⟶ Q`. -/
noncomputable def qUnitNat : 𝟭 Spectrum.{u} ⟶ qFunctor where
  app E := E.qUnitHom
  naturality _ _ f := Spectrum.hom_ext fun n => qUnit_naturality f n

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
