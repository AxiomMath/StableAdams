module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LaxTopEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.FiberImageSimplex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The top of the lax simplex of a chain of every length

`n`-ary forms of `laxSimp_mk₁_top_arrow`, `transportedGrothCone_arrow` and of the private
`localizedTop_arrow`, and the resulting hypothesis-free form
`nativeMaylocalizedFiber_image_fibreChain` of `nativeMaylocalizedFiber_image_simplex`.
-/

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev CofDiagram := pushCat.{0, 1} CofSp
private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)
private abbrev Y (p : ℕ) := specY (WJp p)

/-! ### Generic lax cones -/

/-- The top of the lax simplex of a chain of any length is its `pushTop` chain. -/
theorem topv_laxSimp {B : Type 1} [SmallCategory B] {F : B ⥤ Cat.{0, 1}} (L : LaxCone F)
    {n : ℕ} (c : ComposableArrows B n) :
    topv (laxSimp L c) = pushTop L c :=
  eq_of_heq ((topv_eq_ev _).trans (heq_of_eq (LVFam.ev_toSimp _ _)))

theorem pushTop_map_arrow {B : Type 1} [SmallCategory B] {F : B ⥤ Cat.{0, 1}} (L : LaxCone F)
    {n : ℕ} (c : ComposableArrows B n) {i j : Fin (n + 1)} (h : i ⟶ j) :
    Arrow.mk ((pushTop L c).map h) =
      Arrow.mk (eqToHom (by rw [toTop_comp c h, Fm_comp]; rfl :
          (Fm F (toTop c i)).obj (L.A (c.obj i)) =
            (Fm F (toTop c j)).obj ((Fm F (c.map h)).obj (L.A (c.obj i)))) ≫
        (Fm F (toTop c j)).map (L.φ (c.map h))) := rfl

private theorem arrow_mk_transport_id' {C : Type*} [Category C] (Φ : C ⥤ C)
    (hΦ : Φ = 𝟭 C) {S A B : C} (f : A ⟶ B) (h : S = Φ.obj A) :
    Arrow.mk (eqToHom h ≫ Φ.map f) = Arrow.mk f := by
  cases hΦ
  subst S
  simp

private theorem arrow_mk_transport_eqToHom {B : Type 1} [SmallCategory B] (F : B ⥤ Cat.{0, 1})
    {b₁ b₂ : B} (g : b₁ ⟶ b₂) (e : b₁ = b₂) (hg : g = eqToHom e)
    {s t : F.obj b₁} (f : s ⟶ t) {S : F.obj b₂} (hS : S = (Fm F g).obj s) :
    HEq (Arrow.mk (eqToHom hS ≫ (Fm F g).map f)) (Arrow.mk f) := by
  subst e
  have hF : Fm F g = 𝟭 (F.obj b₁).α := (congrArg (Fm F) hg).trans (Fm_id F b₁)
  exact heq_of_eq (arrow_mk_transport_id' (Fm F g) hF f hS)

private theorem obj_transport_eqToHom {B : Type 1} [SmallCategory B] (F : B ⥤ Cat.{0, 1})
    {b₁ b₂ : B} (g : b₁ ⟶ b₂) (e : b₁ = b₂) (hg : g = eqToHom e) (s : F.obj b₁) :
    HEq ((Fm F g).obj s) s := by
  subst e
  have hF : Fm F g = 𝟭 (F.obj b₁).α := (congrArg (Fm F) hg).trans (Fm_id F b₁)
  rw [hF]
  rfl

private theorem map_eq_eqToHom_of_const {D B : Type 1} [SmallCategory D] [SmallCategory B]
    (T : D ⥤ B) {n : ℕ} (c : ComposableArrows D n) (b : B)
    (hb : c ⋙ T = (Functor.const _).obj b) {i j : Fin (n + 1)} (h : i ⟶ j) :
    ∃ e : T.obj (c.obj i) = T.obj (c.obj j), T.map (c.map h) = eqToHom e := by
  have h1 := Functor.congr_hom hb h
  refine ⟨(Functor.congr_obj hb i).trans (Functor.congr_obj hb j).symm, ?_⟩
  change T.map (c.map h) = _ at h1
  rw [h1]
  simp

/-- **Edges of the top over a constant tag.** If the chain `c` has constant image under `T`, the
edge `i ⟶ j` of the `pushTop` chain of a lax cone over `T ⋙ F` is (as an arrow, up to the
identification of the fibres) the structure map `φ (c_i ⟶ c_j)`. -/
theorem pushTop_map_arrow_of_const {D B : Type 1} [SmallCategory D] [SmallCategory B]
    (T : D ⥤ B) {F : B ⥤ Cat.{0, 1}} (L : LaxCone (T ⋙ F)) {n : ℕ} (c : ComposableArrows D n)
    (b : B) (hb : c ⋙ T = (Functor.const _).obj b) {i j : Fin (n + 1)} (h : i ⟶ j) :
    HEq (Arrow.mk ((pushTop L c).map h)) (Arrow.mk (L.φ (c.map h))) := by
  obtain ⟨e, he⟩ := map_eq_eqToHom_of_const T c b hb (homOfLE (Fin.le_last j))
  exact arrow_mk_transport_eqToHom F (T.map (toTop c j)) e he (L.φ (c.map h)) _

theorem pushTop_obj_of_const {D B : Type 1} [SmallCategory D] [SmallCategory B]
    (T : D ⥤ B) {F : B ⥤ Cat.{0, 1}} (L : LaxCone (T ⋙ F)) {n : ℕ} (c : ComposableArrows D n)
    (b : B) (hb : c ⋙ T = (Functor.const _).obj b) (i : Fin (n + 1)) :
    HEq ((pushTop L c).obj i) (L.A (c.obj i)) := by
  obtain ⟨e, he⟩ := map_eq_eqToHom_of_const T c b hb (homOfLE (Fin.le_last i))
  exact obj_transport_eqToHom F (T.map (toTop c i)) e he (L.A (c.obj i))

theorem transportedGrothCone_obj {D B : Type 1} [SmallCategory D] [SmallCategory B]
    {F : B ⥤ Cat.{0, 1}} (G : D ⥤ Grothendieck F) (T : D ⥤ B)
    (h : G ⋙ Grothendieck.forget F = T) (s : D) :
    HEq (((h ▸ laxConeOfGrothFunctor G : LaxCone (T ⋙ F))).A s) (G.obj s).fiber := by
  cases h
  rfl

/-! ### Transport of chains between equal tags -/

/-- Transport of a chain of the fibre category along an equality of tags. -/
def chainCast {b b' : CoCart.FinS.{1}} (e : b = b') {n : ℕ}
    (x : ComposableArrows (CofDiagram.obj b) n) : ComposableArrows (CofDiagram.obj b') n :=
  e ▸ x

theorem chainCast_heq {b b' : CoCart.FinS.{1}} (e : b = b') {n : ℕ}
    (x : ComposableArrows (CofDiagram.obj b) n) : HEq (chainCast e x) x := by
  cases e; rfl

theorem chainCast_obj {b b' : CoCart.FinS.{1}} (e : b = b') {n : ℕ}
    (x : ComposableArrows (CofDiagram.obj b) n) (i : Fin (n + 1)) :
    HEq ((chainCast e x).obj i) (x.obj i) := by
  cases e; rfl

theorem chainCast_map_arrow {b b' : CoCart.FinS.{1}} (e : b = b') {n : ℕ}
    (x : ComposableArrows (CofDiagram.obj b) n) {i j : Fin (n + 1)} (h : i ⟶ j) :
    HEq (Arrow.mk ((chainCast e x).map h)) (Arrow.mk (x.map h)) := by
  cases e; rfl

/-- The `n`-ary form of the private `localizedTop_arrow`. -/
theorem localize_chainCast (p : ℕ) {b b' : CoCart.FinS.{1}} (e : b = b') {n : ℕ}
    (x : ComposableArrows (CofDiagram.obj b) n) :
    HEq (((localize p).app b).app (op ⦋n⦌) x)
      (((localize p).app b').app (op ⦋n⦌) (chainCast e x)) := by
  cases e; rfl

section native

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
/-- The last tag of a constant-tag chain. -/
theorem mayOperatorBarTag_last_of_constantTag {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1)) :
    (firstTag (mayOperatorBarTag X)).obj (c.obj (Fin.last n)) = CoCart.pt 1 :=
  Functor.congr_obj hb (Fin.last n)

/-- Edges of the top of the lax simplex of a constant-tag chain: the fibre components of the
Grothendieck arrows of the chain. -/
theorem nativeMayLaxTop_map_arrow (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    HEq (Arrow.mk ((topv (laxSimp (mayOperatorBarLaxCone X h) c)).map f))
      (Arrow.mk (mayOperatorBarGrothArrow X (c.map f)).fiber) := by
  rw [topv_laxSimp]
  refine (pushTop_map_arrow_of_const _ (mayOperatorBarLaxCone X h) c _ hb f).trans ?_
  exact transportedGrothCone_arrow (mayOperatorBarGrothFunctor X h) _
    (mayOperatorBarGrothFunctor_base X h) (c.map f)

/-- Objects of the top of the lax simplex of a constant-tag chain. -/
theorem nativeMayLaxTop_obj (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    (i : Fin (n + 1)) :
    HEq ((topv (laxSimp (mayOperatorBarLaxCone X h) c)).obj i) (mayOperatorBarGrothObj X (c.obj i)).fiber := by
  rw [topv_laxSimp]
  refine (pushTop_obj_of_const _ (mayOperatorBarLaxCone X h) c _ hb i).trans ?_
  exact transportedGrothCone_obj (mayOperatorBarGrothFunctor X h) _
    (mayOperatorBarGrothFunctor_base X h) (c.obj i)

/-- **The fibre chain of a constant-tag chain**: the chain of the fibre category over `pt 1`
formed by the fibre components of the Grothendieck arrows of `c`
(`nativeMayFibreChain_obj`, `nativeMayFibreChain_map_arrow`). -/
def nativeMayFibreChain (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1)) :
    ComposableArrows (CofDiagram.obj (CoCart.pt 1)) n :=
  chainCast (mayOperatorBarTag_last_of_constantTag X c hb) (pushTop (mayOperatorBarLaxCone X h) c)

theorem nativeMayFibreChain_heq_top (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1)) :
    HEq (topv (laxSimp (mayOperatorBarLaxCone X h) c)) (nativeMayFibreChain X h c hb) := by
  rw [topv_laxSimp]
  exact (chainCast_heq _ _).symm

theorem nativeMayFibreChain_obj (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    (i : Fin (n + 1)) :
    HEq ((nativeMayFibreChain X h c hb).obj i) (mayOperatorBarGrothObj X (c.obj i)).fiber := by
  refine (chainCast_obj _ _ i).trans ?_
  have := nativeMayLaxTop_obj X h c hb i
  rwa [topv_laxSimp] at this

theorem nativeMayFibreChain_map_arrow (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    HEq (Arrow.mk ((nativeMayFibreChain X h c hb).map f))
      (Arrow.mk (mayOperatorBarGrothArrow X (c.map f)).fiber) := by
  refine (chainCast_map_arrow _ _ f).trans ?_
  have := nativeMayLaxTop_map_arrow X h c hb f
  rwa [topv_laxSimp] at this

/-- The top of the localized image of a constant-tag chain is the localization of its fibre
chain (the `n`-ary form of `mayF4LocalizedTop_terminal`/`_initial`). -/
theorem mayOperatorBarSpectrumOverBase_top_fibreChain (p : ℕ) (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1)) :
    HEq (topv ((mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c))
      (((localize p).app (CoCart.pt 1)).app (op ⦋n⦌) (nativeMayFibreChain X h c hb)) := by
  refine (heq_of_eq (mayOperatorBarSpectrumOverBase_top_simplex X p h c)).trans ?_
  rw [topv_laxSimp]
  exact localize_chainCast p (mayOperatorBarTag_last_of_constantTag X c hb) _

/-- Hypothesis-free form of `nativeMaylocalizedFiber_image_simplex`. -/
theorem nativeMaylocalizedFiber_image_fibreChain (p : ℕ) (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1)) :
    (mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋n⦌)
        (((localize p).app (CoCart.pt 1)).app (op ⦋n⦌) (nativeMayFibreChain X h c hb)) :=
  nativeMaylocalizedFiber_image_simplex X p h c hb _
    (mayOperatorBarSpectrumOverBase_top_fibreChain X p h c hb)

end native

section original

variable (p : ℕ) [Fact p.Prime]

private abbrev one := FinPt.of 1
private abbrev unary := evalU (FinPt.of 1)
private abbrev Xp (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev laws (p : ℕ) [Fact p.Prime] := originalMayStrictLaws p

end original

end StableAdams.EvenPicardSpectrum.MayRectification
