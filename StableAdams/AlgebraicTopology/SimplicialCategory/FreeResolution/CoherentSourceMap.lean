module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.HomEquiv
public import StableAdams.AlgebraicTopology.SimplicialNerve.OrdinaryNerveMap
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.ConstantRelativeCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NestedWord
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NestedWordFaces
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.NestedWordReindexing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coherent source map `σ_C : N C → N_hc R_• C`

For a chain `c : J ⥤ C` of a finite linear
order, `cohFun c : SimplicialThickening J ⥤ R_• C` is the simplicial functor which on the hom of
`T[J](i, j)` sends a flag `S_0 ⊆ ⋯ ⊆ S_q` of endpoint-subsets of `[i, j]` to the nested word
`V_q(c; S) = U c (q + 1) S i j` (`FreeResolutionCoherentNerve.CohSrc.U`). It is simplicial in the flag
(`U_face`, `U_degen`, `sset_natural_of_δ_σ`), preserves units (`U_self`) and union composition
(`U_split`, `U_congr`).

* `sigma X : nerve C ⟶ SimplicialNerve (RC X)`, `x ↦ cohFun (uliftChain x)`, natural in all
  ordinal maps, including repetitions (`U_image`);
* `epsF X : RC X ⥤ ConstSC X`, the augmentation to the discrete simplicial category, and
  `nhcMap`, the coherent nerve on simplicial functors;
* `sigma_eps`: `N_hc(ε) ∘ σ_C` is the canonical map `N C → N_hc C^{disc}`
  (`MappingComplexComponents.nerveToCoherent`), the discrete-enrichment nerve comparison;
* `rMap G`, `sigma_natural`: naturality in functors of `C`.
-/

open CategoryTheory Opposite MonoidalCategory EnrichedCategory SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

variable {X : Cat.{u, u}}

/-! ### The simplicial functor of a chain -/

section Thick

variable {J : Type u} [LinearOrder J] [Fintype J] (c : J ⥤ X)

/-- The flag of a simplex of a thickening hom. -/
def flag {i j : SimplicialThickening J} {K : SimplexCategoryᵒᵖ} (y : (nerve (i ⟶ j)).obj K) :
    Fin (K.unop.len + 1) → Set J := fun k => (y.obj k).I

lemma flag_mono {i j : SimplicialThickening J} {K : SimplexCategoryᵒᵖ}
    (y : (nerve (i ⟶ j)).obj K) : Monotone (flag y) :=
  fun _ _ h => leOfHom (y.map (homOfLE h)).hom

/-- The words of a chain on the simplices of a thickening hom. -/
def sMap (i j : SimplicialThickening J) (K : SimplexCategoryᵒᵖ) (y : (nerve (i ⟶ j)).obj K) :
    (rHom (X := X) (c.obj i.as) (c.obj j.as)).obj K :=
  U c (K.unop.len + 1) (flag y) i.as j.as (SimplicialThickening.Path.le (y.obj 0))

lemma sMap_δ (i j : SimplicialThickening J) (n : ℕ) (k : Fin (n + 2))
    (y : (nerve (i ⟶ j)).obj (op (SimplexCategory.mk (n + 1)))) :
    sMap c i j _ ((nerve (i ⟶ j)).δ k y) = (rHom (X := X) (c.obj i.as) (c.obj j.as)).δ k
      (sMap c i j _ y) := by
  change U c (n + 1) (flag y ∘ k.succAbove) i.as j.as _ =
    homMap ((resolution X).δ k) (toX_opMap_obj X _) (U c (n + 2) (flag y) i.as j.as _)
  rw [homMap_congr (resolution_δ_eq_dd X n k) (toX_opMap_obj X _) (toX_dd (n + 1) k.val),
    U_face c (n + 1) k (flag y) (flag_mono y)]

lemma sMap_σ (i j : SimplicialThickening J) (n : ℕ) (k : Fin (n + 1))
    (y : (nerve (i ⟶ j)).obj (op (SimplexCategory.mk n))) :
    sMap c i j _ ((nerve (i ⟶ j)).σ k y) = (rHom (X := X) (c.obj i.as) (c.obj j.as)).σ k
      (sMap c i j _ y) := by
  change U c (n + 2) (flag y ∘ k.predAbove) i.as j.as _ =
    homMap ((resolution X).σ k) (toX_opMap_obj X _) (U c (n + 1) (flag y) i.as j.as _)
  rw [homMap_congr (resolution_σ_eq_ss X n k) (toX_opMap_obj X _) (toX_ss n k.val),
    U_degen c n k (flag y)]

/-- The hom maps of the simplicial functor of a chain. -/
def sHomMap (i j : SimplicialThickening J) :
    nerve (i ⟶ j) ⟶ rHom (X := X) (c.obj i.as) (c.obj j.as) where
  app K := TypeCat.ofHom (sMap c i j K)
  naturality K K' θ := by
    ext y
    exact sset_natural_of_δ_σ (A := nerve (i ⟶ j)) (fun n => sMap c i j _)
      (sMap_δ c i j) (sMap_σ c i j) _ _ _ le_rfl θ.unop y

/-- **The simplicial functor `T[J] ⥤ R_• C` of a chain.** -/
def cohFun : EnrichedFunctor SSet (SimplicialThickening J) (RC X) where
  obj i := c.obj i.as
  map i j := sHomMap c i j
  map_id i := by
    ext K y
    exact U_self c _ _ i.as _
  map_comp i j k := by
    ext K ⟨y₁, y₂⟩
    change U c (K.unop.len + 1) (fun l => (y₁.obj l).I ∪ (y₂.obj l).I) i.as k.as _ =
      homComp X (U c (K.unop.len + 1) (flag y₁) i.as j.as _)
        (U c (K.unop.len + 1) (flag y₂) j.as k.as _)
    rw [U_split c _ _ i.as j.as k.as (SimplicialThickening.Path.le (y₁.obj 0)) (SimplicialThickening.Path.le (y₂.obj 0))
      (fun _ => Or.inl (y₁.obj 0).right)]
    congr 1
    · refine U_congr c _ _ _ _ _ _ fun l r _ hr => ⟨fun h => ?_, Or.inl⟩
      rcases h with h | h
      · exact h
      · exact absurd ((y₂.obj l).left_le r h) (not_le.2 hr)
    · refine U_congr c _ _ _ _ _ _ fun l r hr _ => ⟨fun h => ?_, Or.inr⟩
      rcases h with h | h
      · exact absurd ((y₁.obj l).le_right r h) (not_le.2 hr)
      · exact h

lemma cohFun_map_app (i j : SimplicialThickening J) (K : SimplexCategoryᵒᵖ)
    (y : (nerve (i ⟶ j)).obj K) :
    ((cohFun c).map i j).app K y = U c (K.unop.len + 1) (flag y) i.as j.as (SimplicialThickening.Path.le (y.obj 0)) := rfl

end Thick

/-! ### The coherent source map -/

variable (X) in
/-- **The coherent source map** `σ_C : N C ⟶ N_hc R_• C`. -/
def sigma : nerve X ⟶ SimplicialNerve (RC X) where
  app K := TypeCat.ofHom fun x => cohFun (MappingComplexComponents.uliftChain x)
  naturality K K' f := by
    ext x
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
    ext L y
    change U (MappingComplexComponents.uliftChain ((nerve X).map f x)) (L.unop.len + 1) (flag y) i.as j.as _ =
      U (MappingComplexComponents.uliftChain x) (L.unop.len + 1) (fun k => f.unop.toOrderHom.uliftMap '' flag y k)
        (f.unop.toOrderHom.uliftMap i.as) (f.unop.toOrderHom.uliftMap j.as) _
    exact U_image f.unop.toOrderHom.uliftMap f.unop.toOrderHom.uliftMap.monotone
      (MappingComplexComponents.uliftChain x) _ _ _ _ _

lemma sigma_app_map {n : ℕ} (x : ComposableArrows X n)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) (K : SimplexCategoryᵒᵖ)
    (y : (nerve (i ⟶ j)).obj K) :
    (((sigma X).app (op (SimplexCategory.mk n)) x).map i j).app K y =
      U (MappingComplexComponents.uliftChain x) (K.unop.len + 1) (flag y) i.as j.as (SimplicialThickening.Path.le (y.obj 0)) := rfl

/-! ### The augmentation and the discrete comparison -/

/-- Full evaluation of a `q`-simplex. -/
def evalH {q : ℕ} {x y : X} (f : HomAt X (q + 1) x y) : x ⟶ y :=
  homAtEquiv X 0 x y (homMap (NormalizedFreeResolution.FreeRes.aug X q) (toX_opMap_obj X _) f)

lemma eqToHom_self_comp {D : Type*} [Category D] {a b : D} (p : a = a) (q : b = b)
    (g : a ⟶ b) : eqToHom p ≫ g ≫ eqToHom q = g := by simp

lemma homAtEquiv_zero_id (x : X) : homAtEquiv X 0 x x (homId X 0 x) = 𝟙 (ofX X 0 x) := by
  exact eqToHom_self_comp _ _ _

lemma homAtEquiv_zero_mk {x y : X} (g : x ⟶ y) :
    homAtEquiv X 0 x y ⟨⟨x, y, g⟩, rfl, rfl⟩ = g := by
  exact eqToHom_self_comp (D := Fpow 0 X) _ _ g

lemma homAtEquiv_zero_comp {x y z : X} (f : HomAt X 0 x y) (g : HomAt X 0 y z) :
    homAtEquiv X 0 x z (homComp X f g) = homAtEquiv X 0 x y f ≫ homAtEquiv X 0 y z g := by
  obtain ⟨⟨a, b, f⟩, rfl, rfl⟩ := f
  obtain ⟨⟨c, d, g⟩, hc, rfl⟩ := g
  change eqToHom _ ≫ (f ≫ eqToHom _ ≫ g) ≫ eqToHom _ =
    (eqToHom _ ≫ f ≫ eqToHom _) ≫ (eqToHom _ ≫ g ≫ eqToHom _)
  simp

variable (X) in
/-- **The augmentation** `ε : R_• C ⥤ C`, `C` with its discrete enrichment. -/
def epsF : EnrichedFunctor SSet (RC X) (ConstSC (X : Type u)) where
  obj x := (show X from x)
  map x y :=
    { app K := TypeCat.ofHom fun f => evalH (x := (show X from x)) (y := (show X from y)) f
      naturality K K' θ := by
        ext f
        change evalH (homMap ((resolution X).map θ) (toX_opMap_obj X _) f) = evalH f
        unfold evalH
        congr 1
        apply homMap_ext
        change mk X ((opMap X θ.unop.toOrderHom ≫ NormalizedFreeResolution.FreeRes.aug X K'.unop.len).toFunctor.map
          f.1.2.2) = mk X ((NormalizedFreeResolution.FreeRes.aug X K.unop.len).toFunctor.map f.1.2.2)
        rw [aug_naturality X _ θ.unop.toOrderHom.monotone] }
  map_id x := by
    ext K w
    exact (congrArg (homAtEquiv X 0 _ _) (homMap_id _ _)).trans (homAtEquiv_zero_id _)
  map_comp x y z := by
    ext K w
    exact (congrArg (homAtEquiv X 0 _ _) (homMap_comp _ _ w.1 w.2)).trans
      (homAtEquiv_zero_comp _ _)

/-- **The coherent nerve on simplicial functors.** -/
def nhcMap {C D : Type u} [Category.{u} C] [Category.{u} D] [SimplicialCategory C]
    [SimplicialCategory D] (G : EnrichedFunctor SSet C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app K := TypeCat.ofHom fun F => F.comp SSet G
  naturality K K' f := by
    ext F
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => Category.comp_id _

/-- **`N_hc(ε) ∘ σ_C` is the discrete coherent simplex of the chain**, i.e. the canonical map
`N C ⟶ N_hc C^{disc}`. -/
theorem sigma_eps : (sigma X ≫ nhcMap (epsF X) : nerve (ConstSC (X : Type u)) ⟶ _) =
    @MappingComplexComponents.nerveToCoherent (ConstSC (X : Type u)) _ _ := by
  ext K x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  by_cases h : i.as ≤ j.as
  · ext L y
    change evalH (U (MappingComplexComponents.uliftChain x) (L.unop.len + 1) (flag y) i.as j.as _) =
      (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain x) i j).app L y
    rw [MappingComplexComponents.chainMap_of_le _ h, evalH, U_eval _ _ (flag y) (flag_mono y), U_zero,
      homAtEquiv_zero_mk]
    rfl
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

/-! ### Naturality in functors -/

/-- **`R_• G : R_• C ⥤ R_• D`** for a functor `G`. -/
def rMap {Y : Cat.{u, u}} (G : X ⟶ Y) : EnrichedFunctor SSet (RC X) (RC Y) where
  obj x := G.toFunctor.obj (show X from x)
  map x y :=
    { app K := TypeCat.ofHom (homAtMap G (K.unop.len + 1))
      naturality K K' θ := by
        ext f
        exact homAtMap_hmap G θ.unop.toOrderHom f }
  map_id x := by
    ext K w
    exact (levMap G (K.unop.len + 1)).map_id (show Lev X _ from (show X from x))
  map_comp x y z := by
    ext K w
    exact (levMap G (K.unop.len + 1)).map_comp (X := (show X from x)) (Y := (show X from y))
      (Z := (show X from z)) w.1 w.2

/-- **Naturality of `σ` in functors of `C`.** -/
theorem sigma_natural {Y : Cat.{u, u}} (G : X ⟶ Y) :
    nerveMap G.toFunctor ≫ sigma Y = sigma X ≫ nhcMap (rMap G) := by
  ext K x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  ext L y
  exact (U_map (MappingComplexComponents.uliftChain x) G _ (flag y) i.as j.as _).symm

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc
