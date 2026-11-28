module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PrefixExtension
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FiberwiseInvariance
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.TwoSidedGrothendieck
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.NatTransHomotopy
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.SuffixExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending insertions through a prefix, arbitrary universes

Let `C : Type u` with `Category.{v} C` be a relative category, `I : Ins t' t` an
identity-column insertion at a position `m > 0` (not the first one) into a word starting
negatively, and `s` a nonempty word.

* `toGrMM_sInsRU`, `toGrPM_sInsRU`: under the Grothendieck isomorphisms (cases `(-, -)` and
  `(+, -)`) the insertion `sInsR s I` on the right factor is the change of coefficients by
  `insF I` (`psiRU`, `psiRPU`);
* `weak_insF_catRU`: if `insF I z y` is weak on nerves for every `z`, so is
  `insF (catInsR s I) x y` for every `x`.

The change-of-coefficient functor is `UniverseGeneralHammockComparison.GrOneU.qMapU`, with
weakness `UniverseGeneralHammockComparison.GrOneU.weak_qMapU_id` (the universe transport of
`FreeFactorHammockSplitting.GrOne.weak_qMap_id`); the point category is `Pt.{max u v, v}` (as in
the general-universe `HammockTwoSidedGrothendieck.HamGr.GrMP/GrPM`); strict inverses give
invertible nerve maps by `UniverseGeneralHammockComparison.GrOneU.isIso_nerveMap_of_invU`.
-/

open CategoryTheory Opposite MonoidalCategory

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.InsU

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamGr StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.GrOneU

/-! ### The Grothendieck side -/

section Gr

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {t' t : SWord} (I : Ins t' t) (hm : 0 < I.m) (ht' : 0 < t'.n) (ht : 0 < t.n)
  (hl' : t'.s (fp ht') = false) (hl : t.s (fp ht) = false) (y : C)

include hm in
/-- The insertion as a strict map of covariant coefficients `Q_{t'} ⟶ Q_t`. -/
def psiRU : Qcov (W := W) t' ht' y hl' ⟶ 𝟭 (WCat W) ⋙ Qcov (W := W) t ht y hl where
  app z := (insF I z.obj y).toCatHom
  naturality _ _ u := Cat.Hom.ext
    (covFFun_insF I hm ht' ht hl' hl u.hom u.property).symm

variable {I hm ht' ht hl' hl y}

include hm in
lemma vaTo_dU {z z' : C} {A : Ham W t' z y} {A' : Ham W t' z' y}
    (va : ∀ b : Vtx t', A.G.obj b ⟶ A'.G.obj b) (k : Vtx t) :
    HEq (vaTo (A' := A') (z' := z') va (toV (I.d k)))
      (vaTo (A' := (insF I z' y).obj A') (z' := z') (A := (insF I z y).obj A)
        (fun b => va (toV (I.d b))) k) := by
  unfold vaTo
  split_ifs with h1 h2 h2
  · exact he _ _ (obF_insF I hm A k).symm
  · exact absurd ((d_zero_iff I hm k).1 h1) h2
  · exact absurd ((d_zero_iff I hm k).2 h2) h1
  · exact (hl _ _).trans (hl _ _).symm

variable (I hm ht' ht hl' hl y)

include hm in
/-- **Case `(-, -)`: under `Gr_W(P, Q)` the right insertion is the change of coefficients.** -/
theorem toGrMM_sInsRU (s : SWord) (hs : 0 < s.n) (x : C) (hls : s.s (lp hs) = false) :
    toGrMM W s t' hs ht' x y hls hl' ⋙ qMapU (𝟭 _) (𝟙 _) (psiRU I hm ht' ht hl' hl y) =
      sInsR s I x y ⋙ toGrMM W s t hs ht x y hls hl := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine tw_ext rfl ?_ ?_
  · exact (hr _ _).trans HEq.rfl
  · refine (StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins.hl _ _).trans ?_
    refine hamHom_hext rfl rfl ?_ HEq.rfl _ _ fun k => vaTo_dU (hm := hm) _ k
    exact heq_of_eq (covF_insF I hm ht' ht hl' hl _ (f : SHom X Y).hu X.A).symm

include hm in
/-- The insertion on the right factor of `P × Q` (case `(+, -)`). -/
def psiRPU (s : SWord) (hs : 0 < s.n) (x : C) (hls : s.s (lp hs) = true) :
    PQcov W s t' hs ht' x y hls hl' ⟶ 𝟭 (WCat W) ⋙ PQcov W s t hs ht x y hls hl where
  app z := ((𝟭 _).prod (insF I z.obj y)).toCatHom
  naturality a b u := Cat.Hom.ext (by
    change (covLFun hs hls u.hom).prod (covFFun ht' hl' u.hom u.property) ⋙
        (𝟭 _).prod (insF I b.obj y) =
      (𝟭 _).prod (insF I a.obj y) ⋙
        (covLFun hs hls u.hom).prod (covFFun ht hl u.hom u.property)
    rw [prod_comp_prod, prod_comp_prod, covFFun_insF I hm ht' ht hl' hl u.hom u.property]
    rfl)

include hm in
/-- **Case `(+, -)`: under `Gr_W(*, P × Q)` the right insertion is the change of coefficients.** -/
theorem toGrPM_sInsRU (s : SWord) (hs : 0 < s.n) (x : C) (hls : s.s (lp hs) = true) :
    toGrPM W s t' hs ht' x y hls hl' ⋙ qMapU (𝟭 _) (𝟙 _) (psiRPU I hm ht' ht hl' hl y s hs x hls) =
      sInsR s I x y ⋙ toGrPM W s t hs ht x y hls hl := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine tw_ext rfl ?_ ?_
  · exact (hr _ _).trans HEq.rfl
  · refine (StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.Ins.hl _ _).trans ?_
    refine prod_hom_heq ?_ rfl _ _ HEq.rfl ?_
    · exact Prod.ext rfl (covF_insF I hm ht' ht hl' hl _ (f : SHom X Y).hu X.A).symm
    · refine hamHom_hext rfl rfl ?_ HEq.rfl _ _ fun k => vaTo_dU (hm := hm) _ k
      exact heq_of_eq (covF_insF I hm ht' ht hl' hl _ (f : SHom X Y).hu X.A).symm

end Gr

/-! ### Weakness through a prefix -/

section Weak

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- A product with an identity of a functor weak on nerves is weak on nerves. -/
lemma weak_id_prodU {A B B' : Type u'} [Category.{v'} A] [Category.{v'} B] [Category.{v'} B']
    (F : B ⥤ B') (hF : SSetW.IsWeakEquivalence (nerveMap F)) :
    SSetW.IsWeakEquivalence (nerveMap ((𝟭 A).prod F)) := by
  refine StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj (asIso (SkeletalCoendPresentation.Generic.nerveProdMap A B))
    (asIso (SkeletalCoendPresentation.Generic.nerveProdMap A B'))
    (g := MonoidalCategoryStruct.tensorHom (𝟙 (nerve A)) (nerveMap F)) rfl ?_
  exact SSetW.isWeakEquivalence_tensorHom (SSetW.isWeakEquivalence_id _) hF

variable {t' t : SWord} (I : Ins t' t) (hm : 0 < I.m) (ht' : 0 < t'.n) (ht : 0 < t.n)
  (hl' : t'.s (fp ht') = false) (hl : t.s (fp ht) = false)

include hm hl hl' in
/-- **Weakness of an insertion extends through a nonempty prefix**: if `insF I z y` is weak on
nerves for every `z`, so is the insertion `insF (catInsR s I) x y` into `s t'`. -/
theorem weak_insF_catRU (s : SWord) (hs : 0 < s.n) (x y : C)
    (H : ∀ z : C, SSetW.IsWeakEquivalence (nerveMap (insF (W := W) I z y))) :
    SSetW.IsWeakEquivalence (nerveMap (insF (W := W) (catInsR s I) x y)) := by
  cases hls : s.s (lp hs)
  · have hK := isIso_nerveMap_of_invU (splitF W s t' x y ⋙ toGrMM W s t' hs ht' x y hls hl')
      (fromGrMM W s t' hs ht' x y hls hl' ⋙ glueF W s t' x y)
      (hammock_word_splitting_MM W s t' hs ht' x y hls hl').2
      (hammock_word_splitting_MM W s t' hs ht' x y hls hl').1
    have hK' := isIso_nerveMap_of_invU (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hl)
      (fromGrMM W s t hs ht x y hls hl ⋙ glueF W s t x y)
      (hammock_word_splitting_MM W s t hs ht x y hls hl).2
      (hammock_word_splitting_MM W s t hs ht x y hls hl).1
    have e : insF (W := W) (catInsR s I) x y ⋙ (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hl) =
        (splitF W s t' x y ⋙ toGrMM W s t' hs ht' x y hls hl') ⋙
          qMapU (𝟭 _) (𝟙 _) (psiRU I hm ht' ht hl' hl y) := by
      rw [← Functor.assoc, insF_splitF_R s I x y hm, Functor.assoc, Functor.assoc, toGrMM_sInsRU]
    have hq := weak_qMapU_id (F := Pcontra (W := W) s hs x hls)
      (F' := Pcontra (W := W) s hs x hls) (𝟙 _) (psiRU I hm ht' ht hl' hl y)
      (fun w => SSetW.isWeakEquivalence_id _) (fun w => H w.obj)
    have hc : SSetW.IsWeakEquivalence (nerveMap (insF (W := W) (catInsR s I) x y) ≫
        nerveMap (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hl)) := by
      change SSetW.IsWeakEquivalence (nerveMap (insF (W := W) (catInsR s I) x y ⋙
        (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hl)))
      rw [e]
      exact (@SSetW.isWeakEquivalence_of_isIso _ _
        (nerveMap (splitF W s t' x y ⋙ toGrMM W s t' hs ht' x y hls hl')) hK).comp hq
    exact SSetW.IsWeakEquivalence.of_comp_left (@SSetW.isWeakEquivalence_of_isIso _ _ _ hK') hc
  · have hK := isIso_nerveMap_of_invU (splitF W s t' x y ⋙ toGrPM W s t' hs ht' x y hls hl')
      (fromGrPM W s t' hs ht' x y hls hl' ⋙ glueF W s t' x y)
      (hammock_word_splitting_PM W s t' hs ht' x y hls hl').2
      (hammock_word_splitting_PM W s t' hs ht' x y hls hl').1
    have hK' := isIso_nerveMap_of_invU (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hl)
      (fromGrPM W s t hs ht x y hls hl ⋙ glueF W s t x y)
      (hammock_word_splitting_PM W s t hs ht x y hls hl).2
      (hammock_word_splitting_PM W s t hs ht x y hls hl).1
    have e : insF (W := W) (catInsR s I) x y ⋙ (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hl) =
        (splitF W s t' x y ⋙ toGrPM W s t' hs ht' x y hls hl') ⋙
          qMapU (𝟭 _) (𝟙 _) (psiRPU I hm ht' ht hl' hl y s hs x hls) := by
      rw [← Functor.assoc, insF_splitF_R s I x y hm, Functor.assoc, Functor.assoc, toGrPM_sInsRU]
    have hq := weak_qMapU_id
      (F := (Functor.const (WCat W)ᵒᵖ).obj (Cat.of Pt.{max u v, v}))
      (F' := (Functor.const (WCat W)ᵒᵖ).obj (Cat.of Pt.{max u v, v}))
      (𝟙 _) (psiRPU I hm ht' ht hl' hl y s hs x hls)
      (fun w => SSetW.isWeakEquivalence_id _) (fun w => weak_id_prodU _ (H w.obj))
    have hc : SSetW.IsWeakEquivalence (nerveMap (insF (W := W) (catInsR s I) x y) ≫
        nerveMap (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hl)) := by
      change SSetW.IsWeakEquivalence (nerveMap (insF (W := W) (catInsR s I) x y ⋙
        (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hl)))
      rw [e]
      exact (@SSetW.isWeakEquivalence_of_isIso _ _
        (nerveMap (splitF W s t' x y ⋙ toGrPM W s t' hs ht' x y hls hl')) hK).comp hq
    exact SSetW.IsWeakEquivalence.of_comp_left (@SSetW.isWeakEquivalence_of_isIso _ _ _ hK') hc

end Weak

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.InsU
