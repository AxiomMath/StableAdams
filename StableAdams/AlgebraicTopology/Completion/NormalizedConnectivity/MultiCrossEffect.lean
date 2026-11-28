module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossEffectIdempotent
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.EilenbergSubcomplex
public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTerm
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Product
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossTerm
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossTermPassiveFactor
import StableAdams.Algebra.Homology.ModuleCat.IdempotentStaircase
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Multi-factor cross effects of `R[U (∏ᵢ Nᵢ)]`

Let `N : ι → SimplicialObject (ModuleCat R)` be a family of simplicial modules over a commutative
ring `R`, `E = piS N = ∏ᵢ Nᵢ`, and `C` a simplicial set (a *passive* factor). On the chains of
`U E × C` let `χC C V` be induced by "zero the coordinates in `V`" (and the identity on `C`), and

`εC C S = Σ_{V ⊆ S} (-1)^{|V|} χC C V`

the projection onto the joint cross effect of the coordinates in `S` (for `C` a point and `S`
the whole index set this is `⊗ᵢ I(Nᵢ)`).

**`homologyMap_εC_eq_zero`** (the multi-factor cross-effect estimate): if `H_k(N (Nᵢ)) = 0` for
`k ≤ bᵢ` and every `i ∈ S`, then `εC C S` induces zero on `H_k` for every
`k < Σ_{i ∈ S} (bᵢ + 1)`, for every passive `C`.

Proof: induction on `S`. For `S ∪ {a}`, `εC` is conjugate (`α`, `β`) to
`εS ≫ (1 - zero_a)` on the chains of `(U E × C) × U Nₐ`; replace `Nₐ` by its Eilenberg minimal model
(`eil`, a quasi-isomorphism), pass to the external product `U Nₐ' ⊠ (U E × C)` by
Eilenberg–Zilber (`ezProd`), and apply the idempotent staircase lemma: the columns `p ≤ bₐ` vanish
(`Nₐ'_p = 0`), and in every column the map is conjugate to `εC C' S` with the passive factor
`C' = Nₐ'_p × C`, which kills homology below `Σ_{i∈S}(bᵢ+1)` by induction.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology SSet
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthAll StableAdams.GammaSpaceHomotopyTheory

/-! ### Linearity helpers -/

section Lin

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {ι : Type*} [DecidableEq ι]

lemma εS_conj {X Y : 𝒞} (χ : Finset ι → (X ⟶ X)) (g : Y ⟶ X) (h : X ⟶ Y) (S : Finset ι) :
    g ≫ εS χ S ≫ h = εS (fun V => g ≫ χ V ≫ h) S := by
  simp only [εS, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]

lemma εS_naturality {X Y : 𝒞} (χ : Finset ι → (X ⟶ X)) (χ' : Finset ι → (Y ⟶ Y)) (t : X ⟶ Y)
    (h : ∀ V, χ V ≫ t = t ≫ χ' V) (S : Finset ι) : εS χ S ≫ t = t ≫ εS χ' S := by
  simp only [εS, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, h]

variable {V' : Type*} [Category V'] [Preadditive V'] {ιc : Type*} {c : ComplexShape ιc}

lemma hom_sum_f {C D : HomologicalComplex V' c} {α : Type*} (s : Finset α)
    (f : α → (C ⟶ D)) (i : ιc) : (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HomologicalComplex.add_f_apply, ih]

lemma εS_f {C : HomologicalComplex V' c} (χ : Finset ι → (C ⟶ C)) (S : Finset ι) (i : ιc) :
    (εS χ S).f i = εS (fun V => (χ V).f i) S := by
  simp only [εS, hom_sum_f, HomologicalComplex.zsmul_f_apply]

end Lin

section TotLin

variable {R : Type u} [CommRing R]
  {B B' : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

lemma totMap_add (φ ψ : B ⟶ B') : totMap (φ + ψ) = totMap φ + totMap ψ := by
  ext n x : 3
  rfl

lemma totMap_zero : totMap (0 : B ⟶ B') = 0 := by
  ext n x : 3
  rfl

lemma totMap_zsmul (m : ℤ) (φ : B ⟶ B') : totMap (m • φ) = m • totMap φ := by
  ext n x : 3
  funext p
  change (m • ((φ.f p.1.1).f p.1.2)).hom (x p) = (m • ((totMap φ).f n)).hom x p
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rfl

lemma totMap_sub (φ ψ : B ⟶ B') : totMap (φ - ψ) = totMap φ - totMap ψ := by
  rw [sub_eq_add_neg, totMap_add, sub_eq_add_neg, ← neg_one_zsmul, totMap_zsmul, neg_one_zsmul]

lemma totMap_sum {α : Type*} (s : Finset α) (f : α → (B ⟶ B')) :
    totMap (∑ a ∈ s, f a) = ∑ a ∈ s, totMap (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, totMap_add, ih]

lemma totMap_εS {ι : Type*} [DecidableEq ι] (χ : Finset ι → (B ⟶ B)) (S : Finset ι) :
    totMap (εS χ S) = εS (fun V => totMap (χ V)) S := by
  simp only [εS, totMap_sum, totMap_zsmul]

end TotLin

/-! ### The cross-effect projections on chains -/

variable {R : Type u} [CommRing R] {ι : Type} [DecidableEq ι]
  (N : ι → SimplicialObject (ModuleCat.{u} R))

/-- `U E`, `E = ∏ᵢ Nᵢ`. -/
abbrev UE : SSet.{u} := U (piS N)

/-- `U(zeroOn V) × 𝟙_C`. -/
abbrev φY (C : SSet.{u}) (V : Finset ι) : UE N ⊗ C ⟶ UE N ⊗ C := Umap (zeroOn N V) ⊗ₘ 𝟙 C

/-- `χC C V`: "zero the coordinates in `V`" on the chains of `U E × C`. -/
abbrev χC (C : SSet.{u}) (V : Finset ι) :
    (UE N ⊗ C).chainComplex (ModuleCat.of R R) ⟶ (UE N ⊗ C).chainComplex (ModuleCat.of R R) :=
  chainComplexMap (φY N C V) (ModuleCat.of R R)

/-- **The multi-factor cross-effect projection** on the chains of `U E × C`. -/
abbrev εC (C : SSet.{u}) (S : Finset ι) :
    (UE N ⊗ C).chainComplex (ModuleCat.of R R) ⟶ (UE N ⊗ C).chainComplex (ModuleCat.of R R) :=
  εS (χC N C) S

lemma Umap_zeroOn_union (V W : Finset ι) :
    Umap (zeroOn N (V ∪ W)) = Umap (zeroOn N V) ≫ Umap (zeroOn N W) := by
  rw [zeroOn_union]; rfl

lemma φY_union (C : SSet.{u}) (V W : Finset ι) : φY N C (V ∪ W) = φY N C V ≫ φY N C W := by
  rw [φY, Umap_zeroOn_union, tensorHom_comp_tensorHom, Category.comp_id]

lemma φY_empty (C : SSet.{u}) : φY N C ∅ = 𝟙 _ := by
  rw [φY, zeroOn_empty]
  exact id_tensorHom_id _ _

/-! ### The retraction onto `(U E × C) × U Nₐ` -/

section Retraction

variable (C : SSet.{u}) (a : ι)

/-- `α : (y, c) ↦ ((y with `a` zeroed, c), y a)`. -/
def αR : UE N ⊗ C ⟶ (UE N ⊗ C) ⊗ U (N a) where
  app p := ↾fun z => ((((zeroOn N {a}).app p).hom z.1, z.2), z.1 a)
  naturality p p' θ := by
    ext z : 3
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact NatTrans.naturality_apply (Umap (zeroOn N {a})) θ z.1

/-- `β : ((y, c), x) ↦ (y with `a`-coordinate `x`, c)`. -/
def βR : (UE N ⊗ C) ⊗ U (N a) ⟶ UE N ⊗ C where
  app p := ↾fun z => ((Function.update (show ∀ i, (N i).obj p from z.1.1) a z.2 :
      (piS N).obj p), z.1.2)
  naturality p p' θ := by
    ext z : 3
    refine Prod.ext ?_ rfl
    funext i
    change Function.update (fun j => ((N j).map θ).hom (z.1.1 j)) a (((N a).map θ).hom z.2) i =
      ((N i).map θ).hom (Function.update (show ∀ i, (N i).obj p from z.1.1) a z.2 i)
    by_cases h : i = a
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- `zero_a` on the last factor. -/
abbrev ζR : (UE N ⊗ C) ⊗ U (N a) ⟶ (UE N ⊗ C) ⊗ U (N a) := 𝟙 _ ⊗ₘ zM (N a)

lemma αR_φ_βR {V : Finset ι} (hV : a ∉ V) :
    αR N C a ≫ (φY N C V ⊗ₘ 𝟙 (U (N a))) ≫ βR N C a = φY N C V := by
  apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro z
  refine Prod.ext ?_ rfl
  funext i
  change Function.update (fun j => if j ∈ V then 0 else (if j ∈ ({a} : Finset ι) then 0 else
    z.1 j)) a (z.1 a) i = if i ∈ V then 0 else z.1 i
  by_cases h : i = a
  · subst h; simp [hV]
  · simp [h]

lemma αR_φ_ζR_βR (V : Finset ι) :
    αR N C a ≫ (φY N C V ⊗ₘ 𝟙 (U (N a))) ≫ ζR N C a ≫ βR N C a = φY N C (insert a V) := by
  apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro z
  refine Prod.ext ?_ rfl
  funext i
  change Function.update (fun j => if j ∈ V then 0 else (if j ∈ ({a} : Finset ι) then 0 else
    z.1 j)) a 0 i = if i ∈ insert a V then 0 else z.1 i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

/-- `χ''`: zeroing on the first factor of `(U E × C) × U Nₐ`, on chains. -/
abbrev χR (V : Finset ι) : ((UE N ⊗ C) ⊗ U (N a)).chainComplex (ModuleCat.of R R) ⟶
    ((UE N ⊗ C) ⊗ U (N a)).chainComplex (ModuleCat.of R R) :=
  chainComplexMap (φY N C V ⊗ₘ 𝟙 (U (N a))) (ModuleCat.of R R)

lemma term_eq {V : Finset ι} (haV : a ∉ V) :
    chainComplexMap (αR N C a) (ModuleCat.of R R) ≫
      (χR N C a V ≫ (𝟙 _ - chainComplexMap (ζR N C a) (ModuleCat.of R R))) ≫
        chainComplexMap (βR N C a) (ModuleCat.of R R) = χC N C V - χC N C (insert a V) := by
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    ← chainComplexMap_comp', Category.assoc]
  rw [αR_φ_βR N C a haV, αR_φ_ζR_βR N C a V]

/-- **The reduction**: `εC C (insert a S)` is conjugate to `εS χR S ≫ (1 - zero_a)`. -/
lemma εC_insert_eq {S : Finset ι} (ha : a ∉ S) :
    εC (R := R) N C (insert a S) = chainComplexMap (αR N C a) (ModuleCat.of R R) ≫
      (εS (χR N C a) S ≫ (𝟙 _ - chainComplexMap (ζR N C a) (ModuleCat.of R R))) ≫
        chainComplexMap (βR N C a) (ModuleCat.of R R) := by
  have e1 : εS (χR N C a) S ≫ (𝟙 _ - chainComplexMap (ζR N C a) (ModuleCat.of R R)) =
      εS (fun V => χR N C a V ≫ (𝟙 _ - chainComplexMap (ζR N C a) (ModuleCat.of R R))) S := by
    simp only [εS, Preadditive.sum_comp, Preadditive.zsmul_comp]
  rw [e1, εS_conj, εC, εS, εS, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun V hV => ?_
  have haV : a ∉ V := fun h => ha (Finset.mem_powerset.1 hV h)
  rw [term_eq N C a haV, Finset.card_insert_of_notMem haV, pow_succ, mul_neg_one, neg_smul,
    zsmul_sub]
  abel

end Retraction


/-! ### Generic homology lemmas -/

section HomGen

variable {K L : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Vanishing on homology transfers along a map inducing isomorphisms on homology. -/
lemma homologyMap_eq_zero_of_naturality {Ψ' : K ⟶ K} {Ψ : L ⟶ L} (t : K ⟶ L)
    (ht : Ψ' ≫ t = t ≫ Ψ) (n : ℕ) (hq : IsIso (HomologicalComplex.homologyMap t n))
    (h : HomologicalComplex.homologyMap Ψ' n = 0) : HomologicalComplex.homologyMap Ψ n = 0 := by
  have w := congrArg (fun φ => HomologicalComplex.homologyMap φ n) ht
  simp only [HomologicalComplex.homologyMap_comp, h, zero_comp] at w
  exact (cancel_epi _).1 (w.symm.trans (comp_zero).symm)

lemma homologyMap_eq_zero_of_mid {K₁ K₂ K₃ K₄ : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₂) (h : K₂ ⟶ K₃) (k : K₃ ⟶ K₄) (n : ℕ)
    (hg : HomologicalComplex.homologyMap g n = 0) :
    HomologicalComplex.homologyMap ((f ≫ g ≫ h) ≫ k) n = 0 := by
  simp only [HomologicalComplex.homologyMap_comp, hg, zero_comp, comp_zero]

lemma isIso_homologyMap_of_quasiIso (t : K ⟶ L) [QuasiIso t] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap t n) :=
  (quasiIsoAt_iff_isIso_homologyMap _ n).1 (QuasiIso.quasiIsoAt n)

end HomGen

section IdemGen

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {X : 𝒞}

lemma idem_comp_one_sub {e z : X ⟶ X} (he : e ≫ e = e) (hz : z ≫ z = z) (hze : z ≫ e = e ≫ z) :
    (e ≫ (𝟙 X - z)) ≫ (e ≫ (𝟙 X - z)) = e ≫ (𝟙 X - z) := by
  have h1 : (𝟙 X - z) ≫ e = e ≫ (𝟙 X - z) := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, hze, Category.id_comp,
      Category.comp_id]
  have h2 : (𝟙 X - z) ≫ (𝟙 X - z) = 𝟙 X - z := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, hz, Category.id_comp,
      Category.comp_id, sub_self, sub_zero]
  rw [Category.assoc, ← Category.assoc (𝟙 X - z), h1, Category.assoc, h2, ← Category.assoc, he]

end IdemGen

/-! ### The induction step -/

section Step

variable (C : SSet.{u}) (a : ι) (b : ι → ℕ)

/-- The Eilenberg minimal model of `Nₐ`. -/
abbrev Amin : SimplicialObject (ModuleCat.{u} R) := eil (N a) (b a)

/-- `χ'`: zeroing on the first factor of `(U E × C) × U Nₐ'`. -/
abbrev χM (V : Finset ι) : ((UE N ⊗ C) ⊗ U (Amin N a b)).chainComplex (ModuleCat.of R R) ⟶
    ((UE N ⊗ C) ⊗ U (Amin N a b)).chainComplex (ModuleCat.of R R) :=
  chainComplexMap (φY N C V ⊗ₘ 𝟙 (U (Amin N a b))) (ModuleCat.of R R)

/-- `zero_a` on the minimal model factor. -/
abbrev ζM : ((UE N ⊗ C) ⊗ U (Amin N a b)).chainComplex (ModuleCat.of R R) ⟶
    ((UE N ⊗ C) ⊗ U (Amin N a b)).chainComplex (ModuleCat.of R R) :=
  chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ zM (Amin N a b)) (ModuleCat.of R R)

/-- The bicomplex of `U Nₐ' ⊠ (U E × C)`. -/
abbrev BB : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (bicomplexFunctor R).obj (extProd (U (Amin N a b)) (UE N ⊗ C))

/-- `χ` on the bicomplex. -/
abbrev χB (V : Finset ι) : BB (R := R) N C a b ⟶ BB N C a b :=
  (bicomplexFunctor R).map (extProdMap (𝟙 (U (Amin N a b))) (φY N C V))

/-- `zero_a` on the bicomplex. -/
abbrev ζB : BB (R := R) N C a b ⟶ BB N C a b :=
  (bicomplexFunctor R).map (extProdMap (zM (Amin N a b)) (𝟙 (UE N ⊗ C)))

lemma extProdMap_id' (G H : SSet.{u}) : extProdMap (𝟙 G) (𝟙 H) = 𝟙 (extProd G H) := by
  apply NatTrans.ext; funext m
  apply NatTrans.ext; funext k
  apply ConcreteCategory.hom_ext; intro z
  rfl

lemma χB_empty : χB (R := R) N C a b ∅ = 𝟙 _ := by
  rw [χB, φY_empty, extProdMap_id', CategoryTheory.Functor.map_id]

lemma χB_union (V W : Finset ι) : χB (R := R) N C a b (V ∪ W) = χB N C a b V ≫ χB N C a b W := by
  rw [χB, χB, χB, ← Functor.map_comp, extProdMap_comp, φY_union, Category.comp_id]

lemma χB_ζB (V : Finset ι) : χB (R := R) N C a b V ≫ ζB N C a b = ζB N C a b ≫ χB N C a b V := by
  rw [χB, ζB, ← Functor.map_comp, ← Functor.map_comp, extProdMap_comp, extProdMap_comp,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

lemma ζB_idem : ζB (R := R) N C a b ≫ ζB N C a b = ζB N C a b := by
  rw [ζB, ← Functor.map_comp, extProdMap_comp, zM_zM, Category.comp_id]

/-- The idempotent on the bicomplex. -/
abbrev ΨB (S : Finset ι) : BB (R := R) N C a b ⟶ BB N C a b :=
  εS (χB N C a b) S ≫ (𝟙 _ - ζB N C a b)

lemma ΨB_idem (S : Finset ι) : ΨB (R := R) N C a b S ≫ ΨB N C a b S = ΨB N C a b S :=
  idem_comp_one_sub (εS_idem (χB_empty N C a b) (χB_union N C a b) S) (ζB_idem N C a b)
    (εS_naturality _ _ _ (fun V => χB_ζB N C a b V) S).symm

/-- The column identification `Nₐ'_p × (U E × C) ≅ U E × (Nₐ'_p × C)`. -/
def colIso (D : Type u) (Y C : SSet.{u}) : colSSet D (Y ⊗ C) ≅ Y ⊗ colSSet D C where
  hom := { app k := ↾fun z => (z.2.1, (z.1, z.2.2)) }
  inv := { app k := ↾fun z => (z.2.1, (z.1, z.2.2)) }

lemma colIso_conj (p : ℕ) (V : Finset ι) :
    (extProdMap (𝟙 (U (Amin N a b))) (φY N C V)).app (op ⦋p⦌) =
      (colIso ((U (Amin N a b)).obj (op ⦋p⦌)) (UE N) C).hom ≫
        φY N (colSSet ((U (Amin N a b)).obj (op ⦋p⦌)) C) V ≫
          (colIso ((U (Amin N a b)).obj (op ⦋p⦌)) (UE N) C).inv := by
  apply NatTrans.ext; funext k
  apply ConcreteCategory.hom_ext; intro z
  rfl

lemma ζB_f_of_le {p : ℕ} (hp : p ≤ b a) : (ζB (R := R) N C a b).f p = 𝟙 _ := by
  rw [ζB, bicomplex_map_f]
  have e : (extProdMap (zM (Amin N a b)) (𝟙 (UE N ⊗ C))).app (op ⦋p⦌) = 𝟙 _ := by
    apply NatTrans.ext; funext k
    apply ConcreteCategory.hom_ext; intro z
    exact Prod.ext (eil_trivial (N a) (b a) hp z.1).symm rfl
  rw [e]
  exact chainComplexMap_id' R _

lemma χB_f (p : ℕ) (V : Finset ι) :
    (χB (R := R) N C a b V).f p =
      chainComplexMap (colIso ((U (Amin N a b)).obj (op ⦋p⦌)) (UE N) C).hom (ModuleCat.of R R) ≫
        χC N (colSSet ((U (Amin N a b)).obj (op ⦋p⦌)) C) V ≫
          chainComplexMap (colIso ((U (Amin N a b)).obj (op ⦋p⦌)) (UE N) C).inv
            (ModuleCat.of R R) := by
  rw [χB, bicomplex_map_f, colIso_conj, chainComplexMap_comp', chainComplexMap_comp']

variable {N b}

/-- **The staircase hypotheses**, from the induction hypothesis on `S` (all passive factors). -/
lemma homologyMap_totMap_ΨB {S : Finset ι} {β : ℕ}
    (IH : ∀ (C' : SSet.{u}) (k : ℕ), k < β →
      HomologicalComplex.homologyMap (εC (R := R) N C' S) k = 0)
    (n : ℕ) (hn : n < (b a + 1) + β) :
    HomologicalComplex.homologyMap (totMap (ΨB (R := R) N C a b S)) n = 0 := by
  refine homologyMap_totMap_eq_zero_of_stair _ (ΨB_idem N C a b S) (b a + 1) β ?_ ?_ n hn
  · intro p hp q x
    rw [ΨB, HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply, ζB_f_of_le N C a b
      (by omega), HomologicalComplex.id_f, sub_self, comp_zero]
    rfl
  · intro p q hq x hx hφx
    have e : (ΨB (R := R) N C a b S).f p =
        (chainComplexMap (colIso ((U (Amin N a b)).obj (op ⦋p⦌)) (UE N) C).hom
          (ModuleCat.of R R) ≫ εC N (colSSet ((U (Amin N a b)).obj (op ⦋p⦌)) C) S ≫
            chainComplexMap (colIso ((U (Amin N a b)).obj (op ⦋p⦌)) (UE N) C).inv
              (ModuleCat.of R R)) ≫ (𝟙 _ - (ζB N C a b).f p) := by
      rw [ΨB, HomologicalComplex.comp_f, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
        εS_f, εS_conj]
      congr 1
      congr 1
      funext V
      exact χB_f N C a b p V
    have hH : HomologicalComplex.homologyMap ((ΨB (R := R) N C a b S).f p) q = 0 := by
      rw [e]
      exact homologyMap_eq_zero_of_mid _ _ _ _ q (IH _ q hq)
    obtain ⟨y, hy⟩ := boundary_of_homologyMap_eq_zero _ hH x hx
    exact ⟨y, hy.trans hφx⟩

end Step


section Main

variable {N}

/-- **The induction step.** -/
lemma homologyMap_εC_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (b : ι → ℕ)
    (hA : ∀ k ≤ b a, Subsingleton ((moore (N a)).homology k)) {β : ℕ}
    (IH : ∀ (C' : SSet.{u}) (k : ℕ), k < β →
      HomologicalComplex.homologyMap (εC (R := R) N C' S) k = 0)
    (C : SSet.{u}) (n : ℕ) (hn : n < (b a + 1) + β) :
    HomologicalComplex.homologyMap (εC (R := R) N C (insert a S)) n = 0 := by
  -- the staircase
  have hB := homologyMap_totMap_ΨB (N := N) (b := b) C a IH n hn
  -- Eilenberg–Zilber
  have hez : totMap (ΨB (R := R) N C a b S) ≫ ezProd R (U (Amin N a b)) (UE N ⊗ C) =
      ezProd R (U (Amin N a b)) (UE N ⊗ C) ≫ (εS (χM N C a b) S ≫ (𝟙 _ - ζM N C a b)) := by
    have hz : (𝟙 _ - totMap (ζB (R := R) N C a b)) ≫ ezProd R (U (Amin N a b)) (UE N ⊗ C) =
        ezProd R (U (Amin N a b)) (UE N ⊗ C) ≫ (𝟙 _ - ζM N C a b) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, ζB,
        ezProd_naturality]
    have he : εS (fun V => totMap (χB (R := R) N C a b V)) S ≫
        ezProd R (U (Amin N a b)) (UE N ⊗ C) =
        ezProd R (U (Amin N a b)) (UE N ⊗ C) ≫ εS (χM N C a b) S :=
      εS_naturality _ _ _ (fun V => ezProd_naturality R _ _ _) S
    rw [ΨB, totMap_comp, totMap_sub, totMap_id, totMap_εS, Category.assoc, hz,
      ← Category.assoc, he, Category.assoc]
  have hΨ' : HomologicalComplex.homologyMap (εS (χM (R := R) N C a b) S ≫
      (𝟙 _ - ζM N C a b)) n = 0 :=
    homologyMap_eq_zero_of_naturality _ hez n
      (by have := quasiIso_ezProd R (U (Amin N a b)) (UE N ⊗ C)
          exact isIso_homologyMap_of_quasiIso _ n) hB
  -- the minimal model
  have := quasiIso_eilι hA
  have hW : SSetW.IsWeakEquivalence (𝟙 (UE N ⊗ C) ⊗ₘ Umap (eilι (N a) (b a))) :=
    AffineProducts.isWeakEquivalence_tensorHom (SSetW.isWeakEquivalence_id _)
      (isWeakEquivalence_of_quasiIso _)
  have hq := quasiIso_chainComplexMap_of_weakEquivalence _ hW R
  have ht : (εS (χM (R := R) N C a b) S ≫ (𝟙 _ - ζM N C a b)) ≫
      chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ Umap (eilι (N a) (b a))) (ModuleCat.of R R) =
      chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ Umap (eilι (N a) (b a))) (ModuleCat.of R R) ≫
        (εS (χR N C a) S ≫ (𝟙 _ - chainComplexMap (ζR N C a) (ModuleCat.of R R))) := by
    have h1 : ∀ V, χM (R := R) N C a b V ≫ chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ
        Umap (eilι (N a) (b a))) (ModuleCat.of R R) = chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ
        Umap (eilι (N a) (b a))) (ModuleCat.of R R) ≫ χR N C a V := by
      intro V
      rw [χM, χR, ← chainComplexMap_comp', ← chainComplexMap_comp', tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.id_comp,
        Category.comp_id]
    have h2 : ζM (R := R) N C a b ≫ chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ
        Umap (eilι (N a) (b a))) (ModuleCat.of R R) = chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ
        Umap (eilι (N a) (b a))) (ModuleCat.of R R) ≫
          chainComplexMap (ζR N C a) (ModuleCat.of R R) := by
      rw [ζM, ζR, ← chainComplexMap_comp', ← chainComplexMap_comp', tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom]
      simp only [Category.comp_id]
      rw [zM_comp_Umap]
    have h2' : (𝟙 _ - ζM (R := R) N C a b) ≫ chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ
        Umap (eilι (N a) (b a))) (ModuleCat.of R R) = chainComplexMap (𝟙 (UE N ⊗ C) ⊗ₘ
        Umap (eilι (N a) (b a))) (ModuleCat.of R R) ≫
          (𝟙 _ - chainComplexMap (ζR N C a) (ModuleCat.of R R)) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, h2]
    rw [Category.assoc, h2', ← Category.assoc, εS_naturality _ _ _ h1 S, Category.assoc]
  have hΨ := homologyMap_eq_zero_of_naturality _ ht n
    (isIso_homologyMap_of_quasiIso _ n) hΨ'
  rw [εC_insert_eq N C a ha]
  simp only [HomologicalComplex.homologyMap_comp, hΨ, zero_comp, comp_zero]

variable (N)

/-- **The multi-factor cross-effect estimate.** Over any commutative ring: if every `Nᵢ`,
`i ∈ S`, has `H_k(N (Nᵢ)) = 0` for `k ≤ bᵢ`, then the cross-effect projection `εC C S` on the
chains of `U (∏ᵢ Nᵢ) × C` is zero on `H_k` for every `k < Σ_{i ∈ S} (bᵢ + 1)`, for every
simplicial set `C`. -/
theorem homologyMap_εC_eq_zero (b : ι → ℕ) (S : Finset ι)
    (hN : ∀ i ∈ S, ∀ k ≤ b i, Subsingleton ((moore (N i)).homology k)) (C : SSet.{u}) (n : ℕ)
    (hn : n < ∑ i ∈ S, (b i + 1)) :
    HomologicalComplex.homologyMap (εC (R := R) N C S) n = 0 := by
  induction S using Finset.induction_on generalizing C n with
  | empty => simp at hn
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hn
    exact homologyMap_εC_insert ha b (hN a (Finset.mem_insert_self a S))
      (fun C' k hk => ih (fun i hi => hN i (Finset.mem_insert_of_mem hi)) C' k hk) C n hn

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
