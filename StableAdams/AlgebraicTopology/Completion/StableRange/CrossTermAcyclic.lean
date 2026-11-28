module

public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTerm
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
public import StableAdams.Algebra.Homology.ModuleCat.HomologyClass
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cross term of `R[U G × U G]` is acyclic below twice the connectivity

Let `G` be a simplicial module with `G_j = 0` for `j ≤ c`. On the unnormalized chains of
`U G × U G` consider the chain endomorphism
`Φ = 1 - R[zM ⊗ 𝟙] - R[𝟙 ⊗ zM] + R[zM ⊗ zM]` (projection onto the cross term `crossT`).

* `homologyMap_Φch_eq_zero`: `Φ` is zero on `H_k` for `k ≤ 2c + 1`. Proof: by the
  Eilenberg–Zilber theorem for `U G ⊠ U G` (`StableAdams.ArithmeticFractureSquare.SimplicialFiltration.ezProd`, natural
  quasi-isomorphism from the total complex of `R[G_a × G_b]`), it suffices that the corresponding
  combination of bicomplex maps vanishes in total degree `k`; and on `R[G_a × G_b]` with
  `a + b = k ≤ 2c + 1`, either `G_a = 0` or `G_b = 0`, so the four maps cancel on every basis
  vector.
* **`crossT_boundary`**: every alternating `(n+1)`-cycle of the cross term, `n + 1 ≤ 2c + 1`, is the
  boundary of an element of the cross term.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology SSet

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R))

/-! ### The combination on the bicomplex -/

section Tot

/-- The combination of bicomplex maps, on the total complex of `U G ⊠ U G`. -/
def Φtot : tot ((bicomplexFunctor R).obj (extProd (U G) (U G))) ⟶
    tot ((bicomplexFunctor R).obj (extProd (U G) (U G))) :=
  totMap ((bicomplexFunctor R).map (extProdMap (𝟙 (U G)) (𝟙 (U G))))
    - totMap ((bicomplexFunctor R).map (extProdMap (𝟙 (U G)) (zM G)))
    - totMap ((bicomplexFunctor R).map (extProdMap (zM G) (𝟙 (U G))))
    + totMap ((bicomplexFunctor R).map (extProdMap (zM G) (zM G)))

/-- The same combination on the chains of `U G ⊗ U G`. -/
def Φch : (X2 G).chainComplex (ModuleCat.of R R) ⟶ (X2 G).chainComplex (ModuleCat.of R R) :=
  chainComplexMap (𝟙 (U G) ⊗ₘ 𝟙 (U G)) (ModuleCat.of R R)
    - chainComplexMap (e21 G) (ModuleCat.of R R)
    - chainComplexMap (e12 G) (ModuleCat.of R R)
    + chainComplexMap (e22 G) (ModuleCat.of R R)

lemma zM_app_of_trivial {a : ℕ} (h : ∀ x : G _⦋a⦌, x = 0) (x : (U G) _⦋a⦌) :
    (zM G).app (op ⦋a⦌) x = x := (h x).symm

/-- The combination vanishes on `R[G_a × G_b]` when `G_a = 0` or `G_b = 0`. -/
lemma tot_combo (a b : ℕ) (hab : (∀ x : G _⦋a⦌, x = 0) ∨ (∀ y : G _⦋b⦌, y = 0))
    (y : (((bicomplexFunctor R).obj (extProd (U G) (U G))).X a).X b) :
    ((((bicomplexFunctor R).map (extProdMap (𝟙 (U G)) (𝟙 (U G)))).f a).f b).hom y
      - ((((bicomplexFunctor R).map (extProdMap (𝟙 (U G)) (zM G))).f a).f b).hom y
      - ((((bicomplexFunctor R).map (extProdMap (zM G) (𝟙 (U G)))).f a).f b).hom y
      + ((((bicomplexFunctor R).map (extProdMap (zM G) (zM G))).f a).f b).hom y = 0 := by
  set Z := (extProd (U G) (U G)).obj (op ⦋a⦌)
  let M : (Z.chainComplex (ModuleCat.of R R)).X b →ₗ[R] (Z.chainComplex (ModuleCat.of R R)).X b :=
    ((chainComplexMap ((extProdMap (𝟙 (U G)) (𝟙 (U G))).app (op ⦋a⦌)) (ModuleCat.of R R)).f b).hom
      - ((chainComplexMap ((extProdMap (𝟙 (U G)) (zM G)).app (op ⦋a⦌)) (ModuleCat.of R R)).f b).hom
      - ((chainComplexMap ((extProdMap (zM G) (𝟙 (U G))).app (op ⦋a⦌)) (ModuleCat.of R R)).f b).hom
      + ((chainComplexMap ((extProdMap (zM G) (zM G)).app (op ⦋a⦌)) (ModuleCat.of R R)).f b).hom
  have hM : M = 0 := by
    refine (uchainBasis R Z b).ext fun z => ?_
    simp only [M, uchainBasis_apply, LinearMap.add_apply, LinearMap.sub_apply, uchain_map,
      LinearMap.zero_apply]
    rcases hab with h | h
    · have e1 : ((extProdMap (𝟙 (U G)) (zM G)).app (op ⦋a⦌)).app (op ⦋b⦌) z =
          ((extProdMap (zM G) (zM G)).app (op ⦋a⦌)).app (op ⦋b⦌) z :=
        Prod.ext (zM_app_of_trivial G h z.1).symm rfl
      have e2 : ((extProdMap (𝟙 (U G)) (𝟙 (U G))).app (op ⦋a⦌)).app (op ⦋b⦌) z =
          ((extProdMap (zM G) (𝟙 (U G))).app (op ⦋a⦌)).app (op ⦋b⦌) z :=
        Prod.ext (zM_app_of_trivial G h z.1).symm rfl
      rw [e1, e2]; abel
    · have e1 : ((extProdMap (zM G) (𝟙 (U G))).app (op ⦋a⦌)).app (op ⦋b⦌) z =
          ((extProdMap (zM G) (zM G)).app (op ⦋a⦌)).app (op ⦋b⦌) z :=
        Prod.ext rfl (zM_app_of_trivial G h z.2).symm
      have e2 : ((extProdMap (𝟙 (U G)) (𝟙 (U G))).app (op ⦋a⦌)).app (op ⦋b⦌) z =
          ((extProdMap (𝟙 (U G)) (zM G)).app (op ⦋a⦌)).app (op ⦋b⦌) z :=
        Prod.ext rfl (zM_app_of_trivial G h z.2).symm
      rw [e1, e2]; abel
  exact congrArg (fun φ => φ y) hM

lemma Φtot_f_eq_zero {c : ℕ} (hG : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) {k : ℕ} (hk : k ≤ 2 * c + 1) :
    (Φtot G).f k = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun p => ?_)
  have hab : (∀ x : G _⦋p.1.1⦌, x = 0) ∨ (∀ y : G _⦋p.1.2⦌, y = 0) := by
    rcases le_or_gt p.1.1 c with h | h
    · exact Or.inl (hG _ h)
    · exact Or.inr (hG _ (by have := p.2; omega))
  have := tot_combo G p.1.1 p.1.2 hab (x p)
  exact this

end Tot

/-! ### Homology -/

section Homology

lemma homologyMap_eq_zero_of_f {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) (k : ℕ)
    (h : φ.f k = 0) : HomologicalComplex.homologyMap φ k = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, hy, rfl⟩ := cls_surjective K k x
  rw [cls_naturality]
  simp only [h, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.cls_zero' L k _

lemma homologyMap_Φch_eq_zero {c : ℕ} (hG : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) {k : ℕ}
    (hk : k ≤ 2 * c + 1) : HomologicalComplex.homologyMap (Φch G) k = 0 := by
  have w : Φtot G ≫ ezProd R (U G) (U G) = ezProd R (U G) (U G) ≫ Φch G := by
    simp only [Φtot, Φch, Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
      Preadditive.comp_sub, ezProd_naturality]
  have h0 := homologyMap_eq_zero_of_f (Φtot G) k (Φtot_f_eq_zero G hG hk)
  have hq : IsIso (HomologicalComplex.homologyMap (ezProd R (U G) (U G)) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 ((quasiIso_ezProd R (U G) (U G)).quasiIsoAt k)
  have := congrArg (fun φ => HomologicalComplex.homologyMap φ k) w
  simp only [HomologicalComplex.homologyMap_comp, h0, zero_comp] at this
  exact (cancel_epi _).1 (this.symm.trans (comp_zero).symm)

/-- `R[f]` on alternating face map complexes. -/
abbrev Kmap {X Y : SSet.{u}} (f : X ⟶ Y) :
    (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R X) ⟶
      (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R Y) :=
  (alternatingFaceMapComplex (ModuleCat.{u} R)).map (Fmap R f)

lemma Kmap_eq {X Y : SSet.{u}} (f : X ⟶ Y) :
    Kmap (R := R) f = (chainIso R X).hom ≫ chainComplexMap f (ModuleCat.of R R) ≫
      (chainIso R Y).inv := by
  rw [← Category.assoc, chainIso_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma Kmap_f_apply {X Y : SSet.{u}} (f : X ⟶ Y) (k : ℕ) (w : X _⦋k⦌ →₀ R) :
    ((Kmap (R := R) f).f k).hom w = mapDomain (f.app _) w := rfl

/-- The combination on alternating chains of `R[U G × U G]`. -/
def Φalt : (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R (X2 G)) ⟶
    (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R (X2 G)) :=
  Kmap (𝟙 (U G) ⊗ₘ 𝟙 (U G)) - Kmap (e21 G) - Kmap (e12 G) + Kmap (e22 G)

lemma Φalt_eq : Φalt G = (chainIso R (X2 G)).hom ≫ Φch G ≫ (chainIso R (X2 G)).inv := by
  simp only [Φalt, Φch, Kmap_eq, Preadditive.add_comp, Preadditive.sub_comp,
    Preadditive.comp_add, Preadditive.comp_sub]

lemma homologyMap_Φalt_eq_zero {c : ℕ} (hG : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) {k : ℕ}
    (hk : k ≤ 2 * c + 1) : HomologicalComplex.homologyMap (Φalt G) k = 0 := by
  rw [Φalt_eq, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    homologyMap_Φch_eq_zero G hG hk, zero_comp, comp_zero]

/-- The projection to the cross term, elementwise. -/
def phi (k : ℕ) (w : (X2 G) _⦋k⦌ →₀ R) : (X2 G) _⦋k⦌ →₀ R :=
  w - mapDomain ((e21 G).app _) w - mapDomain ((e12 G).app _) w + mapDomain ((e22 G).app _) w

lemma Φalt_f_apply (k : ℕ) (w : (X2 G) _⦋k⦌ →₀ R) :
    ((Φalt G).f k).hom w = phi G k w := by
  have e : ((Φalt G).f k).hom w = mapDomain ((𝟙 (U G) ⊗ₘ 𝟙 (U G)).app (op ⦋k⦌)) w
      - mapDomain ((e21 G).app _) w - mapDomain ((e12 G).app _) w
      + mapDomain ((e22 G).app _) w := rfl
  rw [e, phi, show (⇑(ConcreteCategory.hom ((𝟙 (U G) ⊗ₘ 𝟙 (U G)).app (op ⦋k⦌)))) = id from rfl,
    mapDomain_id]

lemma phi_of_mem {k : ℕ} {w : (X2 G) _⦋k⦌ →₀ R} (hw : w ∈ crossT G k) : phi G k w = w := by
  rw [phi, ((mem_crossT G).1 hw).1, ((mem_crossT G).1 hw).2, mapDomain_e22_of_mem G hw]
  abel

lemma phi_mem (k : ℕ) (w : (X2 G) _⦋k⦌ →₀ R) : phi G k w ∈ crossT G k := by
  rw [phi, mem_crossT]
  simp only [mapDomain_add, mapDomain_sub, ← mapDomain_comp]
  constructor
  · have e1 : ⇑(ConcreteCategory.hom ((e21 G).app (op ⦋k⦌))) ∘
        ⇑(ConcreteCategory.hom ((e21 G).app (op ⦋k⦌))) = ⇑(ConcreteCategory.hom ((e21 G).app _)) :=
      rfl
    have e2 : ⇑(ConcreteCategory.hom ((e21 G).app (op ⦋k⦌))) ∘
        ⇑(ConcreteCategory.hom ((e12 G).app (op ⦋k⦌))) = ⇑(ConcreteCategory.hom ((e22 G).app _)) :=
      rfl
    have e3 : ⇑(ConcreteCategory.hom ((e21 G).app (op ⦋k⦌))) ∘
        ⇑(ConcreteCategory.hom ((e22 G).app (op ⦋k⦌))) = ⇑(ConcreteCategory.hom ((e22 G).app _)) :=
      rfl
    rw [e1, e2, e3]; abel
  · have e1 : ⇑(ConcreteCategory.hom ((e12 G).app (op ⦋k⦌))) ∘
        ⇑(ConcreteCategory.hom ((e21 G).app (op ⦋k⦌))) = ⇑(ConcreteCategory.hom ((e22 G).app _)) :=
      rfl
    have e2 : ⇑(ConcreteCategory.hom ((e12 G).app (op ⦋k⦌))) ∘
        ⇑(ConcreteCategory.hom ((e12 G).app (op ⦋k⦌))) = ⇑(ConcreteCategory.hom ((e12 G).app _)) :=
      rfl
    have e3 : ⇑(ConcreteCategory.hom ((e12 G).app (op ⦋k⦌))) ∘
        ⇑(ConcreteCategory.hom ((e22 G).app (op ⦋k⦌))) = ⇑(ConcreteCategory.hom ((e22 G).app _)) :=
      rfl
    rw [e1, e2, e3]; abel

lemma dA_phi (k : ℕ) (w : (X2 G) _⦋k + 1⦌ →₀ R) :
    dA R (X2 G) k (phi G (k + 1) w) = phi G k (dA R (X2 G) k w) := by
  simp only [phi, map_add, map_sub, dA_natural]

/-- **The cross term is acyclic below twice the connectivity**: if `G_j = 0` for `j ≤ c` and
`n + 1 ≤ 2c + 1`, every alternating `(n+1)`-cycle of the cross term bounds in the cross term. -/
theorem crossT_boundary {c : ℕ} (hG : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) {n : ℕ}
    (hn : n + 1 ≤ 2 * c + 1) {t : (X2 G) _⦋n + 1⦌ →₀ R} (ht : t ∈ crossT G (n + 1))
    (hd : dA R (X2 G) n t = 0) :
    ∃ τ ∈ crossT G (n + 2), dA R (X2 G) (n + 1) τ = t := by
  set K := (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R (X2 G))
  have hz : (K.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom t = 0 :=
    (d_next_eq_zero_iff K (n + 1) (k := n) (by simp) t).2 (by rw [d_eq_dA]; exact hd)
  have hz0 : (K.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom 0 = 0 := map_zero _
  have hcls : cls K (n + 1) t hz = cls K (n + 1) 0 hz0 := by
    have h1 := cls_naturality (n + 1) (Φalt G) t hz
    rw [homologyMap_Φalt_eq_zero G hG hn] at h1
    rw [StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.cls_zero']
    refine Eq.trans ?_ h1.symm
    refine cls_congr K (n + 1) ?_ _ _
    rw [Φalt_f_apply, phi_of_mem G ht]
  obtain ⟨b, hb⟩ := (cls_eq_cls_iff K (n + 1) (i := n + 2) (by simp) t 0 hz hz0).1 hcls
  have hb' : dA R (X2 G) (n + 1) b = t :=
    (d_eq_dA (R := R) (X2 G) (n + 1) b).symm.trans (hb.trans (sub_zero t))
  refine ⟨phi G (n + 2) b, phi_mem G _ b, ?_⟩
  exact (dA_phi G (n + 1) b).trans ((congrArg (phi G (n + 1)) hb').trans (phi_of_mem G ht))

end Homology

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
