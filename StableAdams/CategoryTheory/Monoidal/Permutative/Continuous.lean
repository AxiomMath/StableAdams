module

public import StableAdams.CategoryTheory.Monoidal.Permutative.Basic
public import StableAdams.CategoryTheory.Monoidal.Braided.ShuffleCoherence
public import StableAdams.Topology.Category.CGWH.WeakHausdorff.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Continuous permutative categories

A continuous internal permutative category is a permutative category whose
object and arrow sets are compactly generated spaces, with continuous source, target and
identity maps, and with composition, tensor and symmetry continuous out of the CGWH finite
limits, i.e. out of the k-ification of the subspace limit topology.
Weak Hausdorffness of `Ob` and `Mor` is recorded as
`IsWeakHausdorff`.

Every shuffle arrow is a continuous function of the object tuple.
-/

open CategoryTheory MonoidalCategory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

/-- A category internal to compactly generated weak Hausdorff spaces: compactly generated weak
Hausdorff object and arrow spaces, continuous source, target and identity, and composition
continuous out of the k-ified pullback. -/
structure ContArrowCat extends ArrowCat.{u} where
  [topOb : TopologicalSpace Ob]
  [topMor : TopologicalSpace Mor]
  cgOb : UCompactlyGeneratedSpace.{u} Ob
  cgMor : UCompactlyGeneratedSpace.{u} Mor
  whOb : IsWeakHausdorff Ob
  whMor : IsWeakHausdorff Mor
  continuous_src : Continuous src
  continuous_tgt : Continuous tgt
  continuous_ident : Continuous ident
  continuous_comp : @Continuous {p : Mor × Mor // tgt p.1 = src p.2} Mor
    (compactlyGenerated.{u} {p : Mor × Mor // tgt p.1 = src p.2}) topMor
    (fun p => comp p.1.1 p.1.2 p.2)

attribute [instance] ContArrowCat.topOb ContArrowCat.topMor

/-- A permutative category internal to compactly generated (weak Hausdorff) spaces, without
the basepoint and identity-arrow cofibration axioms: an internal category whose tensor and
symmetry are continuous out of the k-ified products. -/
structure ContPermCat extends PermCat.{u}, ContArrowCat.{u} where
  continuous_tensorOb : @Continuous (Ob × Ob) Ob (compactlyGenerated.{u} (Ob × Ob)) topOb
    (fun p => tensorOb p.1 p.2)
  continuous_tensorMor : @Continuous (Mor × Mor) Mor (compactlyGenerated.{u} (Mor × Mor)) topMor
    (fun p => tensorMor p.1 p.2)
  continuous_sym : @Continuous (Ob × Ob) Mor (compactlyGenerated.{u} (Ob × Ob)) topMor
    (fun p => sym p.1 p.2)

namespace ContPermCat

variable (P : ContPermCat.{u})

attribute [instance] topOb topMor

/-! ### Operations on families parametrized by a compactly generated space -/

section Families

variable {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
variable {P}

lemma continuous_tensorOb_fam {g h : T → P.Ob} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => P.tensorOb (g t) (h t) := by
  have : @Continuous T _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) fun t => (g t, h t) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 (hg.prodMk hh)
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) _ _ _
    P.continuous_tensorOb this

lemma continuous_tensorMor_fam {g h : T → P.Mor} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => P.tensorMor (g t) (h t) := by
  have : @Continuous T _ _ (compactlyGenerated.{u} (P.Mor × P.Mor)) fun t => (g t, h t) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 (hg.prodMk hh)
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (P.Mor × P.Mor)) _ _ _
    P.continuous_tensorMor this

lemma continuous_sym_fam {g h : T → P.Ob} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun t => P.sym (g t) (h t) := by
  have : @Continuous T _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) fun t => (g t, h t) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 (hg.prodMk hh)
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (P.Ob × P.Ob)) _ _ _
    P.continuous_sym this

lemma continuous_comp_fam {g h : T → P.Mor} (hg : Continuous g) (hh : Continuous h)
    (hgh : ∀ t, P.tgt (g t) = P.src (h t)) :
    Continuous fun t => P.comp (g t) (h t) (hgh t) := by
  let k : T → {p : P.Mor × P.Mor // P.tgt p.1 = P.src p.2} := fun t => ⟨(g t, h t), hgh t⟩
  have hk : Continuous k := (hg.prodMk hh).subtype_mk _
  have : @Continuous T _ _ (compactlyGenerated.{u} {p : P.Mor × P.Mor // P.tgt p.1 = P.src p.2}) k :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 hk
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} _) _ _ _ P.continuous_comp this

omit [UCompactlyGeneratedSpace T] in
lemma continuous_ident_fam {g : T → P.Ob} (hg : Continuous g) :
    Continuous fun t => P.ident (g t) := P.continuous_ident.comp hg

variable {a b c : T → P.Obj}

lemma continuous_hom_comp {f : ∀ t, a t ⟶ b t} {g : ∀ t, b t ⟶ c t}
    (hf : Continuous fun t => ((f t : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (hg : Continuous fun t => ((g t : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    Continuous fun t => ((f t ≫ g t : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  continuous_comp_fam hf hg _

lemma continuous_hom_whiskerRight {f : ∀ t, a t ⟶ b t}
    (hf : Continuous fun t => ((f t : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (hc : Continuous fun t => (c t : P.Ob)) :
    Continuous fun t => ((f t ▷ c t : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  continuous_tensorMor_fam hf (continuous_ident_fam hc)

lemma continuous_associator_hom (ha : Continuous fun t => (a t : P.Ob))
    (hb : Continuous fun t => (b t : P.Ob)) (hc : Continuous fun t => (c t : P.Ob)) :
    Continuous fun t => (((α_ (a t) (b t) (c t)).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  simp only [PermCat.associator_hom_val]
  exact continuous_ident_fam (continuous_tensorOb_fam (continuous_tensorOb_fam ha hb) hc)

lemma continuous_associator_inv (ha : Continuous fun t => (a t : P.Ob))
    (hb : Continuous fun t => (b t : P.Ob)) (hc : Continuous fun t => (c t : P.Ob)) :
    Continuous fun t => (((α_ (a t) (b t) (c t)).inv : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  simp only [PermCat.associator_inv_val]
  exact continuous_ident_fam (continuous_tensorOb_fam ha (continuous_tensorOb_fam hb hc))

lemma continuous_braiding_hom (ha : Continuous fun t => (a t : P.Ob))
    (hb : Continuous fun t => (b t : P.Ob)) :
    Continuous fun t => (((β_ (a t) (b t)).hom : _ ⟶ _) : ArrowCat.Hom _ _ _).val :=
  continuous_sym_fam ha hb

end Families

/-! ### Continuity of shuffles in the object tuple -/

section Shuffles

open Shuffle

variable {P} {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
variable {ι : Type*} (x : T → ι → P.Obj) (hx : ∀ k, Continuous fun t => (x t k : P.Ob))
include hx

lemma continuous_tensorFam (l : List ι) :
    Continuous fun t => (tensorFam (x t) l : P.Ob) := by
  induction l with
  | nil => exact continuous_const
  | cons k l ih => exact continuous_tensorOb_fam (hx k) ih

lemma continuous_swapFam : ∀ (i : ℕ) (l : List ι),
    Continuous fun t => ((swapFam (x t) i l : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  | 0, [] => continuous_ident_fam continuous_const
  | 0, [_] => continuous_ident_fam (continuous_tensorFam x hx _)
  | 0, a :: b :: l => by
    have hl := continuous_tensorFam x hx l
    exact continuous_hom_comp (continuous_associator_inv (hx a) (hx b) hl)
      (continuous_hom_comp (continuous_hom_whiskerRight (continuous_braiding_hom (hx a) (hx b)) hl)
        (continuous_associator_hom (hx b) (hx a) hl))
  | _ + 1, [] => continuous_ident_fam continuous_const
  | i + 1, a :: l => continuous_tensorMor_fam (continuous_ident_fam (hx a))
      (continuous_swapFam i l)

/-- Shuffles are continuous functions of the object tuple, for each fixed word. -/
theorem continuous_wordFam : ∀ (w : List ℕ) (l : List ι),
    Continuous fun t => ((wordFam (x t) w l : _ ⟶ _) : ArrowCat.Hom _ _ _).val
  | [], l => continuous_ident_fam (continuous_tensorFam x hx l)
  | i :: w, l => continuous_comp_fam (continuous_swapFam x hx i l)
      (continuous_wordFam w (swapAt i l)) _

end Shuffles

end ContPermCat

end StableAdams.SectionedFibrationClassification
