module

public import StableAdams.Topology.Homotopy.SimplyConnected.Attachment
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyExtensionProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity of realized mono-leg pushouts of simplicial sets (any universe)

* `closedPair_toTop_ι`: the realization `|A| ↪ |K|` of a simplicial subset is a closed pair (closed
  embedding, `isClosedEmbedding_toTop_ι`; HEP, the realized-mono HEP `StableAdams.GammaSpaceHomotopyTheory.HEP.hep`);
* **`pushoutHomeo`**: any pushout square `E ←i— L —r→ X` in `TopCat.{u}` with `i` a closed pair is
  homeomorphic to the attachment `CatAttach` of `E` along `i` and `r`;
* **`isPushout_simplyConnected`**: such a pushout is simply connected when `E`, `X` are simply connected
  and `L` is path connected;
* **`real_pushout_simplyConnected`**: for any `K : SSet.{u}`, simplicial subset `A ⊆ K` and map
  `r : A ⟶ B`, `|K ⊔_A B|` is simply connected when `|K|`, `|B|` are and `|A|` is path connected.
-/

open CategoryTheory Limits Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment

noncomputable section

universe u

namespace StableAdams.RetractiveQuotientConnectivity

/-- **The realization of a simplicial subset is a closed pair.** -/
theorem closedPair_toTop_ι {K : SSet.{u}} (A : K.Subcomplex) : ClosedPair (SSet.toTop.map A.ι) :=
  ⟨StableAdams.ArithmeticFractureSquare.RealizationIntersections.isClosedEmbedding_toTop_ι A,
    fun _Z _ g H hH => StableAdams.GammaSpaceHomotopyTheory.HEP.hep A.ι g H hH⟩

section PushoutHomeo

variable {L E X P : TopCat.{u}} {i : L ⟶ E} {r : L ⟶ X} {inl : E ⟶ P} {inr : X ⟶ P}
  (cj : ClosedPair i) (h : IsPushout i r inl inr)

local notation "c" => pairsG cj
local notation "a" => mapsG r.hom

/-- The attachment to the pushout. -/
def toPushout : C(CatAttach (isEmbedding_of_closedPair c) a, P) :=
  catAttachDesc (isEmbedding_of_closedPair c) a inr.hom (fun _ => inl.hom)
    (fun _ z => ConcreteCategory.congr_hom h.w z)

/-- The pushout to the attachment. -/
def fromPushout : P ⟶ TopCat.of (CatAttach (isEmbedding_of_closedPair c) a) :=
  h.desc (TopCat.ofHom (catInCell (isEmbedding_of_closedPair c) a PUnit.unit))
    (TopCat.ofHom (catInBase (isEmbedding_of_closedPair c) a))
    (by ext z; exact catInCell_j (isEmbedding_of_closedPair c) a PUnit.unit z)

/-- **The pushout is homeomorphic to the attachment.** -/
def pushoutHomeo : P ≃ₜ CatAttach (isEmbedding_of_closedPair c) a where
  toFun := fromPushout cj h
  invFun := toPushout cj h
  left_inv p := by
    have e : fromPushout cj h ≫ TopCat.ofHom (toPushout cj h) = 𝟙 P := by
      apply h.hom_ext
      · rw [← Category.assoc, fromPushout, h.inl_desc, Category.comp_id]; rfl
      · rw [← Category.assoc, fromPushout, h.inr_desc, Category.comp_id]; rfl
    exact ConcreteCategory.congr_hom e p
  right_inv q := by
    have e : (fromPushout cj h).hom.comp (toPushout cj h) = ContinuousMap.id _ := by
      apply catAttach_ext (isEmbedding_of_closedPair c) a
      · ext x
        change (fromPushout cj h) (inr x) = _
        exact ConcreteCategory.congr_hom (h.inr_desc _ _ _) x
      · intro _
        ext x
        change (fromPushout cj h) (inl x) = _
        exact ConcreteCategory.congr_hom (h.inl_desc _ _ _) x
    exact DFunLike.congr_fun e q
  continuous_toFun := (fromPushout cj h).hom.continuous
  continuous_invFun := (toPushout cj h).continuous

include cj h in
/-- **A pushout along a closed pair of simply connected spaces over a path-connected subspace is simply
connected.** -/
theorem isPushout_simplyConnected [SimplyConnectedSpace E] [SimplyConnectedSpace X]
    [PathConnectedSpace L] : SimplyConnectedSpace P := by
  have := attach_simplyConnected cj r.hom
  exact (pushoutHomeo cj h).toHomotopyEquiv.simplyConnectedSpace

end PushoutHomeo

/-- **The realized mono-leg pushout of simplicial sets is simply connected.** -/
theorem real_pushout_simplyConnected {K B : SSet.{u}} (A : K.Subcomplex) (r : (A : SSet.{u}) ⟶ B)
    [SimplyConnectedSpace (SSet.toTop.obj K)] [SimplyConnectedSpace (SSet.toTop.obj B)]
    [PathConnectedSpace (SSet.toTop.obj (A : SSet.{u}))] :
    SimplyConnectedSpace (SSet.toTop.obj (pushout A.ι r)) :=
  isPushout_simplyConnected (closedPair_toTop_ι A) ((IsPushout.of_hasPushout A.ι r).map SSet.toTop)

end StableAdams.RetractiveQuotientConnectivity

end
