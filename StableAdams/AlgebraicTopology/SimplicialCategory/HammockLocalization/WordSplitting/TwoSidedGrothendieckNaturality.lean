module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.RelativeFunctor
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.Functoriality
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.TwoSidedGrothendieck
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Hammock word splitting is compatible with relative functors

For a relative functor `F : (C, W) → (D, W')`:

* `wMap F hF : W ⥤ W'` on the marked arrows, `sMap F hF` on the split categories;
* `splitF_sMap`: splitting at the middle object commutes with `F` (strictly);
* in the four sign cases, the comparison functors `toGrPP`, `toGrMM`, `toGrPM`, `toGrMP` commute
  strictly with `F`: `toGr ⋙ grMap = sMap ⋙ toGr`, where `grMap` is the functor of two-sided
  Grothendieck constructions induced by `wMap F hF` and the fibrewise functors `F_*`, whose
  compatibility with the endpoint actions is `SkeletalCoendPresentation.HamRel.*_hamMap`
  (`toGrPP_rel`, `toGrMM_rel`, `toGrPM_rel`, `toGrMP_rel`);
* `hammock_word_splitting_rel_*`: hence the isomorphisms `Z_{st}(x, y) ≅ Gr` of
  `HammockTwoSidedGrothendieck.HamGr.hammock_word_splitting_*` commute with `F_*`;
* everything is strictly functorial in `F` (`hamMap_id`, `hamMap_comp`, `sMap_comp`), so a strict
  simplicial family of relative categories (each simplicial operator a relative functor) acts
  compatibly; `SkeletalCoendPresentation.HamFamily` instantiates this for the degreewise categories `C_q`.
-/

open CategoryTheory Opposite

universe v u v' u'

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamGrRel

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamGr StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamRel StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.GrMap
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type u'} [Category.{v'} D] {W' : MorphismProperty D} [W'.IsMultiplicative]
  (F : C ⥤ D) (hF : W ≤ W'.inverseImage F)

/-! ### Marked arrows and split categories -/

/-- `F` on the marked arrows. -/
def wMap : WCat W ⥤ WCat W' where
  obj z := ⟨F.obj z.obj⟩
  map u := ⟨F.map u.hom, hF _ u.property⟩
  map_id _ := by apply WideSubcategory.hom_ext; exact F.map_id _
  map_comp _ _ := by apply WideSubcategory.hom_ext; exact F.map_comp _ _

variable {s t : SWord} {x y : C}

/-- `F` on the split categories. -/
def sMap : SObj W s t x y ⥤ SObj W' s t (F.obj x) (F.obj y) where
  obj X := ⟨F.obj X.z, hamObj F hF X.B, hamObj F hF X.A⟩
  map {X Y} f :=
    { u := F.map (f : SHom X Y).u
      hu := hF _ f.hu
      vb := fun a => F.map ((f : SHom X Y).vb a)
      mb := fun a => hF _ (f.mb a)
      nb := fun e => by
        change F.map (X.B.G.map e) ≫ _ = _ ≫ F.map (Y.B.G.map e)
        rw [← F.map_comp, f.nb e, F.map_comp]
      sb := by rw [f.sb, eqToHom_map]; rfl
      tb := by rw [f.tb]; simp only [Functor.map_comp, eqToHom_map]; rfl
      va := fun b => F.map ((f : SHom X Y).va b)
      ma := fun b => hF _ (f.ma b)
      na := fun e => by
        change F.map (X.A.G.map e) ≫ _ = _ ≫ F.map (Y.A.G.map e)
        rw [← F.map_comp, f.na e, F.map_comp]
      sa := by rw [f.sa]; simp only [Functor.map_comp, eqToHom_map]; rfl
      ta := by rw [f.ta, eqToHom_map]; rfl }
  map_id X := SHom.ext' (F.map_id _) (fun _ => F.map_id _) (fun _ => F.map_id _)
  map_comp f g := SHom.ext' (F.map_comp _ _) (fun _ => F.map_comp _ _) (fun _ => F.map_comp _ _)

/-- **Splitting at the middle object commutes with relative functors.** -/
theorem splitF_sMap :
    splitF W s t x y ⋙ sMap F hF = hamMap F hF (cat s t) x y ⋙ splitF W' s t (F.obj x) (F.obj y) :=
  rfl

theorem sMap_id : sMap (𝟭 C) (fun _ _ _ h => h) = 𝟭 (SObj W s t x y) := rfl

theorem sMap_comp {E : Type*} [Category E] {W'' : MorphismProperty E} [W''.IsMultiplicative]
    (G : D ⥤ E) (hG : W' ≤ W''.inverseImage G) :
    sMap (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) =
      sMap (s := s) (t := t) (x := x) (y := y) F hF ⋙ sMap G hG := rfl

/-! ### The comparison arrows commute with `F` -/

section Comp

omit [W.IsMultiplicative] in
lemma heq_map_eqToHom_comp {A A' B : C} (h : A' = A) (f : A ⟶ B) :
    HEq (F.map (eqToHom h ≫ f)) (F.map f) := by subst h; simp

omit [W.IsMultiplicative] in
lemma heq_map_comp_eqToHom {A B B' : C} (f : A ⟶ B) (h : B = B') :
    HEq (F.map (f ≫ eqToHom h)) (F.map f) := by subst h; simp

omit [W'.IsMultiplicative] in
lemma heq_eqToHoms {A B A' B' : D} (h : A = B) (h' : A' = B') (hA : A = A') :
    HEq (eqToHom h) (eqToHom h') := by subst hA h h'; rfl

variable {X Y : SObj W s t x y} (f : X ⟶ Y)

/-- The image arrow. -/
abbrev fF : SHom (W := W') ((sMap F hF).obj X) ((sMap F hF).obj Y) := (sMap F hF).map f

lemma toCovL_hamMap (hs : 0 < s.n) (hl : s.s (lp hs) = true) :
    HEq ((hamMap F hF s x Y.z).map (toCovL hs hl (f : SHom X Y).vb f.mb f.nb f.sb f.tb))
      (toCovL hs hl (fF F hF f).vb (fF F hF f).mb (fF F hF f).nb (fF F hF f).sb
        (fF F hF f).tb) := by
  refine hamHom_hext rfl rfl (heq_of_eq (covL_hamObj F hF hs hl _ X.B)) HEq.rfl _ _ fun i => ?_
  change HEq (F.map (vbTo (f : SHom X Y).vb i)) (vbTo (fF F hF f).vb i)
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    rw [vbTo_last, vbTo_last, eqToHom_map]
    exact heq_eqToHoms _ _ (obL_hamObj F hF X.B Y.z _)
  · rw [vbTo_ne _ hi, vbTo_ne _ hi]
    exact (heq_map_eqToHom_comp F _ _).trans (heq_eqToHom_comp _ _).symm

lemma toContraL_hamMap (hs : 0 < s.n) (hl : s.s (lp hs) = false) :
    HEq ((hamMap F hF s x X.z).map (toContraL hs hl f.hu (f : SHom X Y).vb f.mb f.nb f.sb f.tb))
      (toContraL hs hl (fF F hF f).hu (fF F hF f).vb (fF F hF f).mb (fF F hF f).nb
        (fF F hF f).sb (fF F hF f).tb) := by
  refine hamHom_hext rfl rfl HEq.rfl (heq_of_eq (contraL_hamObj F hF hs hl _ f.hu Y.B)) _ _
    fun i => ?_
  change HEq (F.map (vbToC (f : SHom X Y).vb i)) (vbToC (fF F hF f).vb i)
  by_cases hi : (show Fin (s.n + 1) from i) = Fin.last s.n
  · obtain rfl : i = Fin.last s.n := hi
    rw [vbToC_last, vbToC_last, eqToHom_map]
    exact heq_eqToHoms _ _ rfl
  · rw [vbToC_ne _ hi, vbToC_ne _ hi]
    exact (heq_map_comp_eqToHom F _ _).trans (heq_comp_eqToHom _ _).symm

lemma toContraF_hamMap (ht : 0 < t.n) (hl : t.s (fp ht) = true) :
    HEq ((hamMap F hF t X.z y).map (toContraF ht hl (f : SHom X Y).va f.ma f.na f.sa f.ta))
      (toContraF ht hl (fF F hF f).va (fF F hF f).ma (fF F hF f).na (fF F hF f).sa
        (fF F hF f).ta) := by
  refine hamHom_hext rfl rfl HEq.rfl (heq_of_eq (contraF_hamObj F hF ht hl _ Y.A)) _ _
    fun i => ?_
  change HEq (F.map (vaToC (f : SHom X Y).va i)) (vaToC (fF F hF f).va i)
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [vaToC_zero, vaToC_zero, eqToHom_map]
    exact heq_eqToHoms _ _ rfl
  · rw [vaToC_ne _ hi, vaToC_ne _ hi]
    exact (heq_map_comp_eqToHom F _ _).trans (heq_comp_eqToHom _ _).symm

lemma toCovF_hamMap (ht : 0 < t.n) (hl : t.s (fp ht) = false) :
    HEq ((hamMap F hF t Y.z y).map (toCovF ht hl f.hu (f : SHom X Y).va f.ma f.na f.sa f.ta))
      (toCovF ht hl (fF F hF f).hu (fF F hF f).va (fF F hF f).ma (fF F hF f).na
        (fF F hF f).sa (fF F hF f).ta) := by
  refine hamHom_hext rfl rfl (heq_of_eq (covF_hamObj F hF ht hl _ f.hu X.A)) HEq.rfl _ _
    fun i => ?_
  change HEq (F.map (vaTo (f : SHom X Y).va i)) (vaTo (fF F hF f).va i)
  by_cases hi : (show Fin (t.n + 1) from i) = 0
  · obtain rfl : i = (0 : Fin (t.n + 1)) := hi
    rw [vaTo_zero, vaTo_zero, eqToHom_map]
    exact heq_eqToHoms _ _ (obF_hamObj F hF X.A Y.z _)
  · rw [vaTo_ne _ hi, vaTo_ne _ hi]
    exact (heq_map_eqToHom_comp F _ _).trans (heq_eqToHom_comp _ _).symm

end Comp

/-! ### The four Grothendieck isomorphisms commute with `F` -/

section Cases

variable (s t) (hs : 0 < s.n) (ht : 0 < t.n) (x y)

section PP

variable (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = true)

/-- The functor `Gr_W(Q, P) ⥤ Gr_{W'}(Q', P')` induced by `F`. -/
def grPP : GrPP W s t hs ht x y hls hlt ⥤ GrPP W' s t hs ht (F.obj x) (F.obj y) hls hlt :=
  grMap (wMap F hF) (fun w => hamMap F hF t w.obj y)
    (fun u => contraFFun_hamMap F hF ht hlt u.hom) (fun w => hamMap F hF s x w.obj)
    (fun u => covLFun_hamMap F hF hs hls u.hom)

/-- **Case `(+, +)` is compatible with relative functors.** -/
theorem toGrPP_rel : toGrPP W s t hs ht x y hls hlt ⋙ grPP F hF s t x y hs ht hls hlt =
    sMap F hF ⋙ toGrPP W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine hom_ext_heq rfl ?_ ?_
  · exact (heq_comp_eqToHom _ _).trans (toContraF_hamMap F hF f ht hlt)
  · exact (heq_eqToHom_comp _ _).trans (toCovL_hamMap F hF f hs hls)

end PP

section MM

variable (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = false)

/-- The functor `Gr_W(P, Q) ⥤ Gr_{W'}(P', Q')` induced by `F`. -/
def grMM : GrMM W s t hs ht x y hls hlt ⥤ GrMM W' s t hs ht (F.obj x) (F.obj y) hls hlt :=
  grMap (wMap F hF) (fun w => hamMap F hF s x w.obj)
    (fun u => contraLFun_hamMap F hF hs hls u.hom u.property) (fun w => hamMap F hF t w.obj y)
    (fun u => covFFun_hamMap F hF ht hlt u.hom u.property)

/-- **Case `(-, -)` is compatible with relative functors.** -/
theorem toGrMM_rel : toGrMM W s t hs ht x y hls hlt ⋙ grMM F hF s t x y hs ht hls hlt =
    sMap F hF ⋙ toGrMM W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine hom_ext_heq rfl ?_ ?_
  · exact (heq_comp_eqToHom _ _).trans (toContraL_hamMap F hF f hs hls)
  · exact (heq_eqToHom_comp _ _).trans (toCovF_hamMap F hF f ht hlt)

end MM

/-- The terminal category is preserved. -/
def ptF : Pt.{u, v} ⥤ Pt.{u', v'} where
  obj _ := Pt.mk
  map _ := PUnit.unit

lemma prod_comp_prod {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category A₁] [Category A₂] [Category A₃]
    [Category B₁] [Category B₂] [Category B₃] (P : A₁ ⥤ A₂) (P' : A₂ ⥤ A₃) (Q : B₁ ⥤ B₂)
    (Q' : B₂ ⥤ B₃) : P.prod Q ⋙ P'.prod Q' = (P ⋙ P').prod (Q ⋙ Q') := rfl

lemma heq_comp_eqToHom_fst {A B : Type*} [Category A] [Category B] {X Y Y' : A × B}
    (g : X ⟶ Y) (h : Y = Y') : HEq (g ≫ eqToHom h).1 g.1 := by subst h; simp

lemma heq_comp_eqToHom_snd {A B : Type*} [Category A] [Category B] {X Y Y' : A × B}
    (g : X ⟶ Y) (h : Y = Y') : HEq (g ≫ eqToHom h).2 g.2 := by subst h; simp

section PM

variable (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false)

/-- The functor `Gr_W(*, P × Q) ⥤ Gr_{W'}(*, P' × Q')` induced by `F`. -/
def grPM : GrPM W s t hs ht x y hls hlt ⥤ GrPM W' s t hs ht (F.obj x) (F.obj y) hls hlt :=
  grMap (wMap F hF) (fun _ => ptF) (fun _ => rfl)
    (fun w => (hamMap F hF s x w.obj).prod (hamMap F hF t w.obj y))
    (fun u => (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod
      (covLFun_hamMap F hF hs hls u.hom) (covFFun_hamMap F hF ht hlt u.hom u.property)).trans
        (prod_comp_prod _ _ _ _).symm))

/-- **Case `(+, -)` is compatible with relative functors.** -/
theorem toGrPM_rel : toGrPM W s t hs ht x y hls hlt ⋙ grPM F hF s t x y hs ht hls hlt =
    sMap F hF ⋙ toGrPM W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine hom_ext_heq rfl HEq.rfl ?_
  refine prod_hom_heq rfl rfl _ _ ?_ ?_
  · exact (heq_eqToHom_comp_fst _ _).trans (toCovL_hamMap F hF f hs hls)
  · exact (heq_eqToHom_comp_snd _ _).trans (toCovF_hamMap F hF f ht hlt)

end PM

section MP

variable (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true)

/-- The functor `Gr_W(P × Q, *) ⥤ Gr_{W'}(P' × Q', *)` induced by `F`. -/
def grMP : GrMP W s t hs ht x y hls hlt ⥤ GrMP W' s t hs ht (F.obj x) (F.obj y) hls hlt :=
  grMap (wMap F hF) (fun w => (hamMap F hF s x w.obj).prod (hamMap F hF t w.obj y))
    (fun u => (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod
      (contraLFun_hamMap F hF hs hls u.hom u.property) (contraFFun_hamMap F hF ht hlt u.hom)).trans
        (prod_comp_prod _ _ _ _).symm))
    (fun _ => ptF) (fun _ => rfl)

/-- **Case `(-, +)` is compatible with relative functors.** -/
theorem toGrMP_rel : toGrMP W s t hs ht x y hls hlt ⋙ grMP F hF s t x y hs ht hls hlt =
    sMap F hF ⋙ toGrMP W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine hom_ext_heq rfl ?_ HEq.rfl
  refine prod_hom_heq rfl rfl _ _ ?_ ?_
  · exact (heq_comp_eqToHom_fst _ _).trans (toContraL_hamMap F hF f hs hls)
  · exact (heq_comp_eqToHom_snd _ _).trans (toContraF_hamMap F hF f ht hlt)

end MP

end Cases

/-! ### Assembled statements and functoriality in the relative functor -/

section Assembled

variable (s t) (hs : 0 < s.n) (ht : 0 < t.n) (x y)
  {E : Type*} [Category E] {W'' : MorphismProperty E} [W''.IsMultiplicative]
  (G : D ⥤ E) (hG : W' ≤ W''.inverseImage G)

/-- **Case `(+, +)`, compatibility with relative
functors**: `Z_{st}(x, y) ≅ Gr` commutes with `F_*`. -/
theorem hammock_word_splitting_rel_PP (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = true) :
    (splitF W s t x y ⋙ toGrPP W s t hs ht x y hls hlt) ⋙ grPP F hF s t x y hs ht hls hlt =
      hamMap F hF (cat s t) x y ⋙
        (splitF W' s t (F.obj x) (F.obj y) ⋙ toGrPP W' s t hs ht (F.obj x) (F.obj y) hls hlt) :=
  calc (splitF W s t x y ⋙ toGrPP W s t hs ht x y hls hlt) ⋙ grPP F hF s t x y hs ht hls hlt
        = splitF W s t x y ⋙ (toGrPP W s t hs ht x y hls hlt ⋙ grPP F hF s t x y hs ht hls hlt) :=
          rfl
    _ = (splitF W s t x y ⋙ sMap F hF) ⋙ toGrPP W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
          rw [toGrPP_rel]; rfl
    _ = _ := by rw [splitF_sMap]; rfl

/-- **Case `(-, -)`, compatibility with relative
functors**: `Z_{st}(x, y) ≅ Gr` commutes with `F_*`. -/
theorem hammock_word_splitting_rel_MM (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = false) :
    (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hlt) ⋙ grMM F hF s t x y hs ht hls hlt =
      hamMap F hF (cat s t) x y ⋙
        (splitF W' s t (F.obj x) (F.obj y) ⋙ toGrMM W' s t hs ht (F.obj x) (F.obj y) hls hlt) :=
  calc (splitF W s t x y ⋙ toGrMM W s t hs ht x y hls hlt) ⋙ grMM F hF s t x y hs ht hls hlt
        = splitF W s t x y ⋙ (toGrMM W s t hs ht x y hls hlt ⋙ grMM F hF s t x y hs ht hls hlt) :=
          rfl
    _ = (splitF W s t x y ⋙ sMap F hF) ⋙ toGrMM W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
          rw [toGrMM_rel]; rfl
    _ = _ := by rw [splitF_sMap]; rfl

/-- **Case `(+, -)`, compatibility with relative
functors**: `Z_{st}(x, y) ≅ Gr` commutes with `F_*`. -/
theorem hammock_word_splitting_rel_PM (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false) :
    (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hlt) ⋙ grPM F hF s t x y hs ht hls hlt =
      hamMap F hF (cat s t) x y ⋙
        (splitF W' s t (F.obj x) (F.obj y) ⋙ toGrPM W' s t hs ht (F.obj x) (F.obj y) hls hlt) :=
  calc (splitF W s t x y ⋙ toGrPM W s t hs ht x y hls hlt) ⋙ grPM F hF s t x y hs ht hls hlt
        = splitF W s t x y ⋙ (toGrPM W s t hs ht x y hls hlt ⋙ grPM F hF s t x y hs ht hls hlt) :=
          rfl
    _ = (splitF W s t x y ⋙ sMap F hF) ⋙ toGrPM W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
          rw [toGrPM_rel]; rfl
    _ = _ := by rw [splitF_sMap]; rfl

/-- **Case `(-, +)`, compatibility with relative
functors**: `Z_{st}(x, y) ≅ Gr` commutes with `F_*`. -/
theorem hammock_word_splitting_rel_MP (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true) :
    (splitF W s t x y ⋙ toGrMP W s t hs ht x y hls hlt) ⋙ grMP F hF s t x y hs ht hls hlt =
      hamMap F hF (cat s t) x y ⋙
        (splitF W' s t (F.obj x) (F.obj y) ⋙ toGrMP W' s t hs ht (F.obj x) (F.obj y) hls hlt) :=
  calc (splitF W s t x y ⋙ toGrMP W s t hs ht x y hls hlt) ⋙ grMP F hF s t x y hs ht hls hlt
        = splitF W s t x y ⋙ (toGrMP W s t hs ht x y hls hlt ⋙ grMP F hF s t x y hs ht hls hlt) :=
          rfl
    _ = (splitF W s t x y ⋙ sMap F hF) ⋙ toGrMP W' s t hs ht (F.obj x) (F.obj y) hls hlt := by
          rw [toGrMP_rel]; rfl
    _ = _ := by rw [splitF_sMap]; rfl

end Assembled

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamGrRel
