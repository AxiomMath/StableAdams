module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Realization
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.RealizedStructureAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet RealizationPiZero ProdSimplex

def realSmashPoint (X Y : PtSSet.{u}) (x : |toSSet.obj X|) (y : |toSSet.obj Y|) :
    |toSSet.obj (smash X Y)| :=
  (realizationSmashHomeo X Y).symm (TopSmash.mk (show KSpace (_ × _) from (x, y)))

theorem realSmashPoint_natural {X X' Y Y' : PtSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : |toSSet.obj X|) (y : |toSSet.obj Y|) :
    SSet.toTop.map (toSSet.map (smashMap f g)) (realSmashPoint X Y x y) =
      realSmashPoint X' Y' (SSet.toTop.map (toSSet.map f) x)
        (SSet.toTop.map (toSSet.map g) y) := by
  have hn (w : |toSSet.obj (smash X Y)|) :
      realizationSmashHomeo X' Y' (SSet.toTop.map (toSSet.map (smashMap f g)) w) =
        TopSmash.map (SSet.toTop.map (toSSet.map f)).hom (SSet.toTop.map (toSSet.map g)).hom
          (Spectrum.realBase_naturality f) (Spectrum.realBase_naturality g)
          (realizationSmashHomeo X Y w) := by
    obtain ⟨z, rfl⟩ := toTop_smashQuot_surjective X Y w
    have hs : smashQuot X Y ≫ toSSet.map (smashMap f g) =
        (toSSet.map f ⊗ₘ toSSet.map g) ≫ smashQuot X' Y' := rfl
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hs, Functor.map_comp,
      ConcreteCategory.comp_apply, realizationSmashHomeo_smashQuot,
      realizationSmashHomeo_smashQuot, TopSmash.map_mk]
    congr 1
    rw [cgwhProductHomeo_naturality]
    rfl
  apply (realizationSmashHomeo X' Y').injective
  rw [hn]
  simp only [realSmashPoint, Homeomorph.apply_symm_apply, TopSmash.map_mk]
  rfl

theorem realSmashPoint_assoc (X Y Z : PtSSet.{u})
    (x : |toSSet.obj X|) (y : |toSSet.obj Y|) (z : |toSSet.obj Z|) :
    SSet.toTop.map (toSSet.map (smashAssoc X Y Z))
      (realSmashPoint (smash X Y) Z (realSmashPoint X Y x y) z) =
      realSmashPoint X (smash Y Z) x (realSmashPoint Y Z y z) := by
  apply (realizationSmashHomeo X (smash Y Z)).injective
  apply (TopSmash.mapHomeo (Homeomorph.refl _) (realizationSmashHomeo Y Z)
    rfl (realizationSmashHomeo_realBase Y Z)).injective
  have h := realizationSmash_assoc X Y Z
    (realSmashPoint (smash X Y) Z (realSmashPoint X Y x y) z)
  change realR X Y Z _ = realR X Y Z _
  rw [h]
  simp only [realL, realR, realSmashPoint, Homeomorph.apply_symm_apply, TopSmash.map_mk]
  change topAssoc (realBase X) (realBase Y) (realBase Z)
    (TopSmash.mk (show KSpace (_ × _) from
      ((realizationSmashHomeo X Y) ((realizationSmashHomeo X Y).symm (TopSmash.mk (x, y))), z))) =
    TopSmash.mk (show KSpace (_ × _) from
      (x, (realizationSmashHomeo Y Z) ((realizationSmashHomeo Y Z).symm (TopSmash.mk (y, z)))))
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rfl

theorem realSmashPoint_assocInv (X Y Z : PtSSet.{u})
    (x : |toSSet.obj X|) (y : |toSSet.obj Y|) (z : |toSSet.obj Z|) :
    SSet.toTop.map (toSSet.map (PtSSet.assocInv X Y Z))
      (realSmashPoint X (smash Y Z) x (realSmashPoint Y Z y z)) =
      realSmashPoint (smash X Y) Z (realSmashPoint X Y x y) z := by
  rw [← realSmashPoint_assoc X Y Z x y z, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp]
  rw [show smashAssoc X Y Z ≫ PtSSet.assocInv X Y Z = 𝟙 _ from
    (smashAssocIso X Y Z).hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem realStruct_smash (E : Spectrum.{u}) (n : ℕ) (a : |toSSet.obj (E.E n)|) (t : I) :
    E.realStruct n (a, t) =
      SSet.toTop.map (toSSet.map (E.σ n)) (realSmashPoint ptCircle (E.E n)
        (CircleRealization.edge t) a) := by
  have h := OmegaSpectrumReplacement.realAdjoint_eq_realized_structure E n a t
  have ht : CircleRealization.circleHomeo.symm (Quot.mk _ t) = CircleRealization.edge t :=
    (Homeomorph.symm_apply_eq _).2 (CircleRealization.circleHomeo_edge t).symm
  rw [ht] at h
  exact h

theorem external_realStruct (E : Spectrum.{u}) (n : ℕ) (a : |toSSet.obj (E.E n)|) (s u : I) :
    (suspension E).realStruct n (suspensionChart E n a s, u) =
      suspensionChart E (n + 1) (E.realStruct n (a, u)) s := by
  rw [realStruct_smash]
  change SSet.toTop.map (toSSet.map (PtSSet.assocInv _ _ _ ≫ smashMap (E.σ n) (𝟙 ptCircle)))
    (realSmashPoint ptCircle (smash (E.E n) ptCircle) (CircleRealization.edge u)
      (realSmashPoint (E.E n) ptCircle a (CircleRealization.edge s))) = _
  rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    realSmashPoint_assocInv, realSmashPoint_natural,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  change realSmashPoint (E.E (n + 1)) ptCircle
    (SSet.toTop.map (toSSet.map (E.σ n))
      (realSmashPoint ptCircle (E.E n) (CircleRealization.edge u) a))
    (CircleRealization.edge s) = _
  rw [← realStruct_smash]
  rfl

end StableAdams.SequentialMappingCone.OrderedStableSuspension
