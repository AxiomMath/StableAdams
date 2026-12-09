module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (E : Rig n ⥤ TopCat.{u}) (b : Bse E)

def fibreDiagram : Rig n ⥤ TopCat.{u} where
  obj S := TopCat.of (Fib E S b)
  map {S T} f := TopCat.ofHom
    ⟨fun x => ⟨E.map f x.1, (pr_map E f x.1).trans x.2⟩,
      ((E.map f).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id S := by
    ext x
    exact ConcreteCategory.congr_hom (E.map_id S) x.1
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom (E.map_comp f g) x.1

theorem fibreDiagram_map_val {S T : Rig n} (f : S ⟶ T) (x : Fib E S b) :
    ((fibreDiagram E b).map f x).1 = E.map f x.1 := rfl

theorem fibre_zero_val (x : Fib E (zero n) b) : x.1 = b := by
  have e : retr0 (zero n) = 𝟙 (zero n) := RigidSubset.hom_ext rfl
  have hx := x.2
  change E.map (retr0 (zero n)) x.1 = b at hx
  simpa only [e, E.map_id, ConcreteCategory.id_apply] using hx

instance : Subsingleton (Fib E (zero n) b) :=
  ⟨fun x y => Subtype.ext ((fibre_zero_val E b x).trans (fibre_zero_val E b y).symm)⟩

variable {E b} {Yf : CWFactors.{u} n}

variable {E' : Rig n ⥤ TopCat.{u}} (φ : E ⟶ E')

end StableAdams.SectionedSmashFibration
