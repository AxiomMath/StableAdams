module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.Hom
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.PermutativeCategory
public import StableAdams.CategoryTheory.Monoidal.Permutative.Topological
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.Sigma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The continuous permutative functor of a morphism of graded topological data

A morphism `F : GradedTopData.Hom D E` induces the continuous permutative functor
`F.toContPermFunctor : ContPermFunctor D.toContPermCat E.toContPermCat`, acting by `⟨i, x⟩ ↦
⟨i, F.fX i x⟩` on objects and `⟨i, (x, g)⟩ ↦ ⟨i, (F.fX i x, F.fG i g)⟩` on arrows. Morphisms of
graded topological data compose pointwise (`Hom.id`, `Hom.comp`).
-/

open StableAdams.SectionedFibrationClassification TopologicalSpace

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedTopData

namespace Hom

variable {D E : GradedTopData} (F : D.Hom E)

/-- The action on objects `∐ Xⁱ → ∐ Yⁱ`. -/
def obMap (a : D.Ob) : E.Ob := ⟨a.1, F.fX a.1 a.2⟩

/-- The action on arrows `∐ Xⁱ ×_k G_i → ∐ Yⁱ ×_k H_i`. -/
def morMap (m : D.Mor) : E.Mor := E.mkM m.1 (F.fX m.1 (mx m)) (F.fG m.1 (mg m))

@[simp] lemma obMap_mk (i : ℕ) (x : D.X i) : F.obMap ⟨i, x⟩ = ⟨i, F.fX i x⟩ := rfl

@[simp] lemma morMap_mkM (i : ℕ) (x : D.X i) (g : D.G i) :
    F.morMap (D.mkM i x g) = E.mkM i (F.fX i x) (F.fG i g) := rfl

lemma continuous_obMap : Continuous F.obMap :=
  continuous_sigma fun i => continuous_sigmaMk.comp (F.continuous_fX i)

lemma continuous_morMap : Continuous F.morMap := by
  refine continuous_sigma fun i => ?_
  have hq : Continuous fun q : KSpace (D.X i × D.G i) => (show D.X i × D.G i from q) :=
    KTest.continuous_kspace_val'
  have h : Continuous fun q : KSpace (D.X i × D.G i) => (show KSpace (E.X i × E.G i) from
      (F.fX i (show D.X i × D.G i from q).1, F.fG i (show D.X i × D.G i from q).2)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (E.X i × E.G i) _).1
      (((F.continuous_fX i).comp (continuous_fst.comp hq)).prodMk
        ((F.continuous_fG i).comp (continuous_snd.comp hq)))
  exact (@continuous_sigmaMk ℕ (fun n => KSpace (E.X n × E.G n)) _ i).comp h

lemma src_morMap (f : D.Mor) : E.src (F.morMap f) = F.obMap (D.src f) := rfl

lemma tgt_morMap (f : D.Mor) : E.tgt (F.morMap f) = F.obMap (D.tgt f) := by
  obtain ⟨i, x, g, rfl⟩ := exists_mkM f
  show (⟨i, E.act i (F.fX i x) (F.fG i g)⟩ : E.Ob) = ⟨i, F.fX i (D.act i x g)⟩
  rw [F.fX_act]

lemma morMap_ident (a : D.Ob) : F.morMap (D.ident a) = E.ident (F.obMap a) := by
  obtain ⟨i, x⟩ := a
  show E.mkM i (F.fX i x) (F.fG i 1) = E.mkM i (F.fX i x) 1
  rw [map_one]

lemma morMap_comp (f g : D.Mor) (h : D.tgt f = D.src g) :
    F.morMap (D.comp f g h) =
      E.comp (F.morMap f) (F.morMap g) (by rw [F.tgt_morMap, F.src_morMap, h]) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  obtain ⟨hij, -⟩ := D.eq_of_tgt_eq_src h
  subst hij
  show E.mkM i (F.fX i x) (F.fG i (a * b)) = E.mkM i (F.fX i x) (F.fG i a * F.fG i b)
  rw [map_mul]

lemma obMap_unit : F.obMap D.unit = E.unit := by
  show (⟨0, F.fX 0 (D.pt 0)⟩ : E.Ob) = ⟨0, E.pt 0⟩
  rw [F.fX_pt]

lemma obMap_tensor (a b : D.Ob) :
    F.obMap (D.tensorOb a b) = E.tensorOb (F.obMap a) (F.obMap b) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  show (⟨i + j, F.fX (i + j) (D.tX i j x y)⟩ : E.Ob) = ⟨i + j, E.tX i j (F.fX i x) (F.fX j y)⟩
  rw [F.fX_tX]

lemma morMap_tensor (f g : D.Mor) :
    F.morMap (D.tensorMor f g) = E.tensorMor (F.morMap f) (F.morMap g) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  show E.mkM (i + j) (F.fX (i + j) (D.tX i j x y)) (F.fG (i + j) (D.tG i j a b)) =
    E.mkM (i + j) (E.tX i j (F.fX i x) (F.fX j y)) (E.tG i j (F.fG i a) (F.fG j b))
  rw [F.fX_tX, F.fG_tG]

lemma morMap_sym (a b : D.Ob) : F.morMap (D.sym a b) = E.sym (F.obMap a) (F.obMap b) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  show E.mkM (i + j) (F.fX (i + j) (D.tX i j x y)) (F.fG (i + j) (D.sig i j x y)) =
    E.mkM (i + j) (E.tX i j (F.fX i x) (F.fX j y)) (E.sig i j (F.fX i x) (F.fX j y))
  rw [F.fX_tX, F.fG_sig]

/-- The continuous permutative functor `∐ Xⁱ ×_k G_i ⇒ ∐ Yⁱ ×_k H_i` of a morphism of graded
topological data. -/
def toContPermFunctor : ContPermFunctor D.toContPermCat E.toContPermCat where
  obMap := F.obMap
  morMap := F.morMap
  continuous_obMap := F.continuous_obMap
  continuous_morMap := F.continuous_morMap
  src_morMap := F.src_morMap
  tgt_morMap := F.tgt_morMap
  morMap_ident := F.morMap_ident
  morMap_comp := F.morMap_comp
  obMap_unit := F.obMap_unit
  obMap_tensor := F.obMap_tensor
  morMap_tensor := F.morMap_tensor
  morMap_sym := F.morMap_sym

lemma toContPermFunctor_obMap : F.toContPermFunctor.obMap = F.obMap := rfl

lemma toContPermFunctor_morMap : F.toContPermFunctor.morMap = F.morMap := rfl

@[simp] lemma toContPermFunctor_obMap_mk (i : ℕ) (x : D.X i) :
    F.toContPermFunctor.obMap ⟨i, x⟩ = (⟨i, F.fX i x⟩ : E.Ob) := rfl

@[simp] lemma toContPermFunctor_morMap_mkM (i : ℕ) (x : D.X i) (g : D.G i) :
    F.toContPermFunctor.morMap (D.mkM i x g) = E.mkM i (F.fX i x) (F.fG i g) := rfl

lemma toContPermFunctor_morMap_mk (i : ℕ) (x : D.X i) (g : D.G i) :
    F.toContPermFunctor.morMap ⟨i, show KSpace (D.X i × D.G i) from (x, g)⟩ =
      (⟨i, show KSpace (E.X i × E.G i) from (F.fX i x, F.fG i g)⟩ : E.Mor) := rfl

/-! ### Identity and composition -/

end Hom

end GradedTopData

end StableAdams.AlgebraicPermutativeCategories
