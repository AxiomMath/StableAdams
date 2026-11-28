module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdge
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone
 StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges

theorem endpoint_family_eq {E F : Spectrum.{u}}
    {H K : tensor E interval ⟶ F} {i j : Fin 2}
    (h : tensorEndpoint E i ≫ H = tensorEndpoint E j ≫ K)
    (m : SimplexCategoryᵒᵖ) :
    (homEquiv H).app m (endpoint i m) = (homEquiv K).app m (endpoint j m) := by
  apply Subtype.ext
  funext n
  apply MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext a
  change ((H.f n).app k) (PointedSmash.mk a (some (endpoint i k))) =
    ((K.f n).app k) (PointedSmash.mk a (some (endpoint j k)))
  exact congrArg (fun f : E ⟶ F ↦ ((f.f n).app k) a) h

def gluedMap {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F)
    (h0 : tensorEndpoint E 0 ≫ H = tensorEndpoint E 1 ≫ K)
    (h1 : tensorEndpoint E 1 ≫ H = tensorEndpoint E 0 ≫ K) :
    shape (Equiv.swap 0 1) ⟶ mapSSet E F :=
  pushout.desc (homEquiv H) (homEquiv K) (by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro i
    obtain ⟨i⟩ := i
    fin_cases i
    · exact endpoint_family_eq h0 m
    · exact endpoint_family_eq h1 m)

theorem first_gluedMap {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F) (h0 h1) :
    first (Equiv.swap 0 1) ≫ gluedMap H K h0 h1 = homEquiv H :=
  pushout.inl_desc _ _ _

theorem second_gluedMap {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F) (h0 h1) :
    second (Equiv.swap 0 1) ≫ gluedMap H K h0 h1 = homEquiv K :=
  pushout.inr_desc _ _ _

def gluedFamily {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F)
    (h0 : tensorEndpoint E 0 ≫ H = tensorEndpoint E 1 ≫ K)
    (h1 : tensorEndpoint E 1 ≫ H = tensorEndpoint E 0 ≫ K) :
    tensor E (shape (Equiv.swap 0 1)) ⟶ F :=
  homEquiv.symm (gluedMap H K h0 h1)

theorem first_gluedFamily {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F) (h0 h1) :
    tensorMapRight E (first (Equiv.swap 0 1)) ≫ gluedFamily H K h0 h1 = H := by
  apply homEquiv.injective
  rw [homEquiv_naturality_left]
  simp only [gluedFamily, Equiv.apply_symm_apply, first_gluedMap]

theorem second_gluedFamily {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F) (h0 h1) :
    tensorMapRight E (second (Equiv.swap 0 1)) ≫ gluedFamily H K h0 h1 = K := by
  apply homEquiv.injective
  rw [homEquiv_naturality_left]
  simp only [gluedFamily, Equiv.apply_symm_apply, second_gluedMap]

theorem gluedFamily_unique {E F : Spectrum.{u}} (H K : tensor E interval ⟶ F) (h0 h1)
    (G : tensor E (shape (Equiv.swap 0 1)) ⟶ F)
    (hH : tensorMapRight E (first (Equiv.swap 0 1)) ≫ G = H)
    (hK : tensorMapRight E (second (Equiv.swap 0 1)) ≫ G = K) :
    G = gluedFamily H K h0 h1 := by
  apply homEquiv.injective
  simp only [gluedFamily, Equiv.apply_symm_apply]
  apply pushout.hom_ext
  · change first (Equiv.swap 0 1) ≫ homEquiv G = first (Equiv.swap 0 1) ≫ _
    rw [first_gluedMap, ← homEquiv_naturality_left, hH]
  · change second (Equiv.swap 0 1) ≫ homEquiv G = second (Equiv.swap 0 1) ≫ _
    rw [second_gluedMap, ← homEquiv_naturality_left, hK]

end StableAdams.MappingTorusLoopClass
