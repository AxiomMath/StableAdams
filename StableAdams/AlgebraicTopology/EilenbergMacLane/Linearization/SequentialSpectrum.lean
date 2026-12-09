module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.SmashStrength
public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.LaxMonoidal
public import StableAdams.AlgebraicTopology.GammaSpace.Basic

@[expose] public section

open CategoryTheory Simplicial

universe u
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory

variable (R : Type u) [CommRing R]

def linearSpectrum (E : Spectrum.{u}) : Spectrum.{u} where
  E n := (ptLinearize R).obj (E.E n)
  σ n := ptStrength R ptCircle (E.E n) ≫ (ptLinearize R).map (E.σ n)

def linearSpectrumMap {E E' : Spectrum.{u}} (f : E ⟶ E') :
    linearSpectrum R E ⟶ linearSpectrum R E' where
  f n := (ptLinearize R).map (f.f n)
  comm n := by
    change (ptStrength R ptCircle (E.E n) ≫ (ptLinearize R).map (E.σ n)) ≫
        (ptLinearize R).map (f.f (n + 1)) =
      PtSSet.smashMap (𝟙 ptCircle) ((ptLinearize R).map (f.f n)) ≫
        ptStrength R ptCircle (E'.E n) ≫ (ptLinearize R).map (E'.σ n)
    rw [Category.assoc, ← Functor.map_comp, f.comm, Functor.map_comp,
      ← Category.assoc, ← ptStrength_natural, Category.assoc]

def linearSpectrumFunctor : Spectrum.{u} ⥤ Spectrum.{u} where
  obj := linearSpectrum R
  map := linearSpectrumMap R
  map_id E := Spectrum.hom_ext fun n ↦ (ptLinearize R).map_id (E.E n)
  map_comp f g := Spectrum.hom_ext fun n ↦ (ptLinearize R).map_comp (f.f n) (g.f n)

def ptGenerator (X : PtSSet.{u}) : X ⟶ (ptLinearize R).obj X where
  app n := (generator (R := R)).app (X.obj n)
  naturality n m θ := (generator (R := R)).naturality (X.map θ)

def spectrumGenerator (E : Spectrum.{u}) : E ⟶ linearSpectrum R E where
  f n := ptGenerator R (E.E n)
  comm n := by
    apply NatTrans.ext
    funext m
    apply PointedSmash.hom_ext
    intro c x
    change e (((E.σ n).app m).toFun (PointedSmash.mk c x)) =
      Lmap ((E.σ n).app m)
        ((smashStrength R (ptCircle.obj m) ((E.E n).obj m)).toFun
          (PointedSmash.mk c (e x)))
    rw [smashStrength_generator, Lmap_e]

theorem spectrumGenerator_natural {E E' : Spectrum.{u}} (f : E ⟶ E') :
    f ≫ spectrumGenerator R E' = spectrumGenerator R E ≫ linearSpectrumMap R f := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext m
  exact (generator (R := R)).naturality ((f.f n).app m)

end StableAdams.EilenbergMacLaneRingSpectrum
