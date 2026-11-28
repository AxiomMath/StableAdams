module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ColimitIso
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Proper

@[expose] public section

/-!
# Relative functors and the degreewise family of word diagrams


* `word_relMap`, **`normMap_relMap`**: the word of a chain retains the entrywise relative functor
  exactly, so normalization commutes with relative functors (`RWord.map`);
* for a simplicial category with a degreewise marking `M` (`SignedWordHammockDiagram.SignedWord.DegMarking`, a
  simplicial relative category): `Hq M x y`, `q ↦ H(C_q, U_q)(x, y)` with the simplex operators
  acting by the normalized relative functors `θ^*`; `famCocone`: the normalization maps form a
  cocone of bisimplicial sets over `s ↦ A_s(C_q, U_q)` (`SignedWordHammockDiagram.SignedWord.degAFunctor`), and it is
  a colimit (`famCocone_isColimit`);
* **`isProper_diag`**, **`diagCocone_isColimit`**: `P_s = diag_{p,q} N_p Z_s(C_q, U_q; x, y)` is a
  proper `Π` diagram whose actual colimit is `diag_{p,q} H(C_q, U_q)(x, y)_p` (`diagColimIso`).
-/

open CategoryTheory Limits Quiver Opposite

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordFamily

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColim StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColimIso
 StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordProper

/-! ### Relative functors -/

section Rel

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative] {x y : C}
  {D : Type u'} [Category.{v'} D] (V : MorphismProperty D) [V.IsMultiplicative]
  (F : C ⥤ D) (hF : W ≤ V.inverseImage F) {s : SWord} {p : ℕ}
  (c : Fin (p + 1) ⥤ Ham W s x y)

lemma chain_relMap (i : Vtx s) :
    chain (c ⋙ relMap V F hF s x y) i = chainMap F hF (chain c i) := rfl

lemma col_relMap (q : Fin s.n) :
    col (c ⋙ relMap V F hF s x y) q = colMap F hF (col c q) := by
  by_cases h : s.s q = true
  · rw [col_fwd _ _ h, col_fwd c _ h]
    change Column.fwd _ = Column.fwd _
    congr 1
    refine NatTrans.ext (funext fun k => ?_)
    change (Paths.lift ((relMap V F hF s x y).obj (c.obj k)).G).map (fwdGen s q h).toPath =
      F.map ((Paths.lift (c.obj k).G).map (fwdGen s q h).toPath)
    erw [Paths.lift_toPath, Paths.lift_toPath]
    rfl
  · have h' : s.s q = false := by simpa using h
    rw [col_bwd _ _ h', col_bwd c _ h']
    have key : ∀ (β β' : (chain (c ⋙ relMap V F hF s x y) (toV q.succ)).F ⟶
        (chain (c ⋙ relMap V F hF s x y) (toV q.castSucc)).F) (hβ : ∀ k, V (β.app k))
        (hβ' : ∀ k, V (β'.app k)), β = β' → Column.bwd β hβ = Column.bwd β' hβ' := by
      rintro β _ hβ _ rfl; rfl
    refine key _ _ _ _ (NatTrans.ext (funext fun k => ?_))
    change (Paths.lift ((relMap V F hF s x y).obj (c.obj k)).G).map (bwdGen s q h').toPath =
      F.map ((Paths.lift (c.obj k).G).map (bwdGen s q h').toPath)
    erw [Paths.lift_toPath, Paths.lift_toPath]
    rfl

lemma pf_relMap (a : ℕ) : ∀ (d : ℕ) (h : a + d ≤ s.n),
    pf (c ⋙ relMap V F hF s x y) a d h = (mapQ F hF).mapPath (pf c a d h)
  | 0, _ => rfl
  | d + 1, h => by
    change (pf (c ⋙ relMap V F hF s x y) a d (by omega)).cons
        (col (c ⋙ relMap V F hF s x y) ⟨a + d, by omega⟩) =
      ((mapQ F hF).mapPath (pf c a d (by omega))).cons ((mapQ F hF).map (col c ⟨a + d, by omega⟩))
    exact (congrArg (fun r => Path.cons r (col (c ⋙ relMap V F hF s x y) ⟨a + d, by omega⟩))
      (pf_relMap a d (by omega))).trans
      (congrArg (Path.cons ((mapQ F hF).mapPath (pf c a d (by omega)))) (col_relMap V F hF c _))

/-- **The word retains the entrywise relative functor.** -/
theorem word_relMap : word (c ⋙ relMap V F hF s x y) = HammockColumnNormalization.Hammock.wordMap F hF (word c) := by
  apply eq_of_heq
  unfold word HammockColumnNormalization.Hammock.wordMap
  refine (Quiver.Path.cast_heq _ _ _).trans ?_
  refine HEq.trans ?_ (Quiver.Path.cast_heq _ _ _).symm
  rw [pf_relMap, prefunctor_mapPath_cast]
  exact (Quiver.Path.cast_heq _ _ _).symm

/-- **Normalization commutes with relative functors.** -/
theorem normMap_relMap (n : SimplexCategoryᵒᵖ) (c : (nerve (Ham W s x y)).obj n) :
    (normMap V s (F.obj x) (F.obj y)).app n
        (c ⋙ relMap V F hF s x y : (nerve (Ham V s (F.obj x) (F.obj y))).obj n) =
      RWord.map F hF ((normMap W s x y).app n c) := by
  apply Subtype.ext
  change HammockColumnNormalization.Hammock.norm (word (c ⋙ relMap V F hF s x y)) =
    HammockColumnNormalization.Hammock.norm (HammockColumnNormalization.Hammock.wordMap F hF (HammockColumnNormalization.Hammock.norm (word c)))
  rw [norm_map_norm]
  exact congrArg HammockColumnNormalization.Hammock.norm (word_relMap V F hF (p := n.unop.len) c)

end Rel

/-! ### Simplicial relative categories -/

section Fam

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : DegMarking C) (x y : C)

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

lemma RWord_map_congr {D : Type*} [Category D] {W' : MorphismProperty D} [W'.IsMultiplicative]
    {E : Type*} [Category E] {V' : MorphismProperty E} [V'.IsMultiplicative] {F F' : D ⥤ E}
    (h : F = F') (hF : W' ≤ V'.inverseImage F) (hF' : W' ≤ V'.inverseImage F') {q : ℕ} {X Y : D}
    (w : RWord W' q X Y) : HEq (RWord.map F hF w) (RWord.map F' hF' w) := by
  subst h; rfl

/-- **`q ↦ H(C_q, U_q)(x, y)`**, the simplex operators acting by the normalized relative
functors `θ^*`. -/
noncomputable def Hq : SimplexCategoryᵒᵖ ⥤ SSet.{max u v} where
  obj q := hom (M.U q.unop.len) (toDeg q.unop.len x) (toDeg q.unop.len y)
  map {q q'} θ := homMap (opF θ.unop) (M.compat θ.unop) (toDeg q.unop.len x) (toDeg q.unop.len y)
  map_id q := by
    ext n w
    apply eq_of_heq
    refine (RWord_map_congr (opF_id (C := C) q.unop.len) _ (fun _ _ _ h => h) w).trans ?_
    exact heq_of_eq (RWord.map_id w)
  map_comp {q q' q''} θ θ' := by
    ext n w
    apply eq_of_heq
    refine (RWord_map_congr (opF_comp (C := C) θ'.unop θ.unop) _
      (fun _ _ f h => M.compat θ'.unop _ (M.compat θ.unop f h)) w).trans ?_
    exact heq_of_eq (RWord.map_map _ _ _ _ w)

/-- The normalization maps in every degree `q`. -/
noncomputable def famι (s : SWordCat) : degA M s x y ⟶ Hq M x y where
  app q := normMap (M.U q.unop.len) s (toDeg q.unop.len x) (toDeg q.unop.len y)
  naturality {q q'} θ := by
    ext n c
    exact normMap_relMap (M.U q'.unop.len) (opF θ.unop) (M.compat θ.unop) n c

/-- **The family normalization cocone** over `s ↦ A_s(C_q, U_q; x, y)`. -/
noncomputable def famCocone : Cocone (degAFunctor M x y) where
  pt := Hq M x y
  ι :=
    { app := fun s => famι M x y s
      naturality := fun a b α => by
        refine NatTrans.ext (funext fun q => ?_)
        exact ((normCocone (M.U q.unop.len) (toDeg q.unop.len x) (toDeg q.unop.len y)).w α).trans
          (Category.comp_id _).symm }

/-- **The family normalization cocone is a colimit**, degreewise by `normCocone_isColimit`. -/
noncomputable def famCocone_isColimit : IsColimit (famCocone M x y) :=
  evaluationJointlyReflectsColimits _ fun q =>
    (normCocone_isColimit (M.U q.unop.len) (toDeg q.unop.len x) (toDeg q.unop.len y)).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun _ => rfl)

/-- `P_s = diag_{p,q} N_p Z_s(C_q, U_q; x, y)`. -/
noncomputable abbrev P : SWordCat ⥤ SSet.{max u v} := degAFunctor M x y ⋙ Bisimplicial.diag

/-- The diagonal of the family cocone. -/
noncomputable abbrev diagCocone : Cocone (P M x y) := Bisimplicial.diag.mapCocone (famCocone M x y)

/-- **The actual colimit of `P_s` is `diag_{p,q} H(C_q, U_q)(x, y)_p`.** -/
noncomputable def diagCocone_isColimit : IsColimit (diagCocone M x y) :=
  evaluationJointlyReflectsColimits _ fun n =>
    (isColimitOfPreserves ((evaluation _ _).obj n)
      (isColimitOfPreserves ((evaluation _ _).obj n) (famCocone_isColimit M x y))).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun _ => rfl)

/-- The induced isomorphism `colim_{s ∈ Π} P_s ≅ diag_{p,q} H(C_q, U_q)(x, y)_p`. -/
noncomputable def diagColimIso : colimit (P M x y) ≅ Bisimplicial.diag.obj (Hq M x y) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (diagCocone_isColimit M x y)

/-- **`P` is a proper `Π` diagram**, degreewise by `isProper_A`. -/
theorem isProper_diag : IsProper (P M x y) := by
  constructor
  · intro a b α hα
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [CategoryTheory.mono_iff_injective]
    exact map_injective (W := M.U n.unop.len) (x := toDeg n.unop.len x) (y := toDeg n.unop.len y)
      α hα (p := n.unop.len)
  · intro a₁ a₂ b α₁ α₂ hα₁ hα₂ n
    exact (isProper_A (W := M.U n.unop.len) (x := toDeg n.unop.len x)
      (y := toDeg n.unop.len y)).2 α₁ α₂ hα₁ hα₂ n

end Fam

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordFamily
