module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.CoefficientFamily
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.SimplicialFamily
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hammock endpoint families

For `degreewise-hammock-relative-homotopy-invariance`: the endpoint functors
`P = Z_s(x, -)`, `Q = Z_t(-, y)` of `HammockTwoSidedGrothendieck.HamEnd` in every degree `k` (for the marking
`M.U k`), with the simplex operators acting entrywise, form strict simplicial coefficient
families (`pcovFam`, `pcontraFam`, `qcovFam`, `qcontraFam`, the products `pqcovFam`,
`pqcontraFam` and the constant point `ptContraFam`, `ptCovFam`); a relative simplicial functor
acts entrywise on them (`*Map`).

The bisimplicial nerves of products are products (`diagProdIso`), so products of fibrewise weak
maps are fibrewise weak (`weak_diag_prod`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamGr StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamRel StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamGrRel
  StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamFamily StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-! ### Products of Cat-valued simplicial objects -/

section Prod

variable (P Q : SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- `k ↦ P_k × Q_k`. -/
def prodCat : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj k := Cat.of (P.obj k × Q.obj k)
  map θ := ((P.map θ).toFunctor.prod (Q.map θ).toFunctor).toCatHom
  map_id k := by rw [P.map_id, Q.map_id]; rfl
  map_comp θ θ' := by rw [P.map_comp, Q.map_comp]; rfl

variable {P Q} {P' Q' : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- Products of maps. -/
def prodMapC (a : P ⟶ P') (b : Q ⟶ Q') : prodCat P Q ⟶ prodCat P' Q' where
  app k := ((a.app k).toFunctor.prod (b.app k).toFunctor).toCatHom
  naturality k k' θ := by
    have ha := congrArg Cat.Hom.toFunctor (a.naturality θ)
    have hb := congrArg Cat.Hom.toFunctor (b.naturality θ)
    simp only [Cat.Hom.comp_toFunctor] at ha hb
    change (((P.map θ).toFunctor.prod (Q.map θ).toFunctor) ⋙
        ((a.app k').toFunctor.prod (b.app k').toFunctor)).toCatHom =
      (((a.app k).toFunctor.prod (b.app k).toFunctor) ⋙
        ((P'.map θ).toFunctor.prod (Q'.map θ).toFunctor)).toCatHom
    rw [prod_comp_prod, prod_comp_prod, ha, hb]

variable (P Q)

/-- The diagonal nerve of a product is the product of the diagonal nerves. -/
def diagProdHom : diag.obj (prodCat P Q ⋙ nerveFunctor) ⟶
    diag.obj (P ⋙ nerveFunctor) ⊗ diag.obj (Q ⋙ nerveFunctor) where
  app n := TypeCat.ofHom fun c => (c ⋙ CategoryTheory.Prod.fst _ _, c ⋙ CategoryTheory.Prod.snd _ _)
  naturality _ _ _ := rfl

instance : IsIso (diagProdHom P Q) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (diagProdHom P Q) fun n => ?_
  rw [isIso_iff_bijective]
  exact Function.bijective_iff_has_inverse.2 ⟨fun x => Functor.prod' x.1 x.2, fun _ => rfl,
    fun _ => rfl⟩

variable {P Q}

lemma diagProdHom_natural (a : P ⟶ P') (b : Q ⟶ Q') :
    diag.map (Functor.whiskerRight (prodMapC a b) nerveFunctor) ≫ diagProdHom P' Q' =
      diagProdHom P Q ≫ (diag.map (Functor.whiskerRight a nerveFunctor) ⊗ₘ
        diag.map (Functor.whiskerRight b nerveFunctor)) := rfl

/-- **Products of diagonally weak maps are diagonally weak.** -/
theorem weak_diag_prod (a : P ⟶ P') (b : Q ⟶ Q')
    (ha : SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight a nerveFunctor)))
    (hb : SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight b nerveFunctor))) :
    SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight (prodMapC a b) nerveFunctor)) := by
  have e : diag.map (Functor.whiskerRight (prodMapC a b) nerveFunctor) =
      diagProdHom P Q ≫ (diag.map (Functor.whiskerRight a nerveFunctor) ⊗ₘ
        diag.map (Functor.whiskerRight b nerveFunctor)) ≫ inv (diagProdHom P' Q') := by
    rw [← Category.assoc, ← diagProdHom_natural, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((SSetW.isWeakEquivalence_tensorHom ha hb).comp
    (SSetW.isWeakEquivalence_of_isIso _))

end Prod

/-! ### The simplex operators on hammock categories -/

section Ops

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

lemma hamOp_id' (k : SimplexCategoryᵒᵖ) (w : SWord) (X Y : Deg C k.unop.len) :
    hamMap (opF (𝟙 k).unop) (M.compat (𝟙 k).unop) w X Y = 𝟭 _ :=
  eq_of_heq ((hamMap_congr (V := M.U k.unop.len) (V' := M.U k.unop.len) (G := 𝟭 _) _
    (fun _ _ _ h => h) (opF_id k.unop.len) w X Y).trans (heq_of_eq (hamMap_id _ _ _)))

lemma hamOp_comp' {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') (w : SWord)
    (X Y : Deg C k.unop.len) :
    hamMap (opF (θ ≫ θ').unop) (M.compat (θ ≫ θ').unop) w X Y =
      hamMap (opF θ.unop) (M.compat θ.unop) w X Y ⋙
        hamMap (opF θ'.unop) (M.compat θ'.unop) w ((opF θ.unop).obj X) ((opF θ.unop).obj Y) :=
  eq_of_heq ((hamMap_congr (V := M.U k.unop.len) (V' := M.U k''.unop.len)
    (G := opF θ.unop ⋙ opF θ'.unop) _ (fun _ _ f h => M.compat θ'.unop _ (M.compat θ.unop f h))
    (opF_comp θ'.unop θ.unop) w X Y).trans (heq_of_eq rfl))

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] {M} {M' : DegMarking D}
  (F : RelSF M M')

lemma ham_comm {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (w : SWord) (X Y : Deg C k.unop.len) :
    hamMap (opF θ.unop) (M.compat θ.unop) w X Y ⋙
        hamMap (degF F k'.unop.len) (degF_rel F _) w ((opF θ.unop).obj X) ((opF θ.unop).obj Y) =
      hamMap (degF F k.unop.len) (degF_rel F _) w X Y ⋙
        hamMap (opF θ.unop) (M'.compat θ.unop) w ((degF F _).obj X) ((degF F _).obj Y) :=
  eq_of_heq (hamMap_congr (V := M.U k.unop.len) (V' := M'.U k'.unop.len) (F := opF θ.unop ⋙ degF F _)
    (G := degF F _ ⋙ opF θ.unop) (fun _ _ f h => degF_rel F _ _ (M.compat θ.unop f h))
    (fun _ _ f h => M'.compat θ.unop _ (degF_rel F _ f h)) (opF_degF F θ.unop) w X Y)

end Ops

/-! ### The endpoint families -/

section Fams

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

/-- **`P = Z_s(x, -)` (last sign `+`) in every degree.** -/
def pcovFam (s : SWord) (hs : 0 < s.n) (hl : s.s (lp hs) = true) (x : C) : CovFam M where
  Γ k := Pcov (W := M.U k.unop.len) s hs (toDeg k.unop.len x) hl
  T θ z := hamMap (opF θ.unop) (M.compat θ.unop) s (toDeg _ x) z.obj
  hT θ _ _ u := covLFun_hamMap (opF θ.unop) (M.compat θ.unop) hs hl u.hom
  T_id k _ := hamOp_id' M k s _ _
  T_comp θ θ' _ := hamOp_comp' M θ θ' s _ _

/-- **`P = Z_s(x, -)` (last sign `-`) in every degree.** -/
def pcontraFam (s : SWord) (hs : 0 < s.n) (hl : s.s (lp hs) = false) (x : C) : ContraFam M where
  Γ k := Pcontra (W := M.U k.unop.len) s hs (toDeg k.unop.len x) hl
  T θ z := hamMap (opF θ.unop) (M.compat θ.unop) s (toDeg _ x) z.obj
  hT θ _ _ u := contraLFun_hamMap (opF θ.unop) (M.compat θ.unop) hs hl u.hom u.property
  T_id k _ := hamOp_id' M k s _ _
  T_comp θ θ' _ := hamOp_comp' M θ θ' s _ _

/-- **`Q = Z_t(-, y)` (first sign `-`) in every degree.** -/
def qcovFam (t : SWord) (ht : 0 < t.n) (hl : t.s (fp ht) = false) (y : C) : CovFam M where
  Γ k := Qcov (W := M.U k.unop.len) t ht (toDeg k.unop.len y) hl
  T θ z := hamMap (opF θ.unop) (M.compat θ.unop) t z.obj (toDeg _ y)
  hT θ _ _ u := covFFun_hamMap (opF θ.unop) (M.compat θ.unop) ht hl u.hom u.property
  T_id k _ := hamOp_id' M k t _ _
  T_comp θ θ' _ := hamOp_comp' M θ θ' t _ _

/-- **`Q = Z_t(-, y)` (first sign `+`) in every degree.** -/
def qcontraFam (t : SWord) (ht : 0 < t.n) (hl : t.s (fp ht) = true) (y : C) : ContraFam M where
  Γ k := Qcontra (W := M.U k.unop.len) t ht (toDeg k.unop.len y) hl
  T θ z := hamMap (opF θ.unop) (M.compat θ.unop) t z.obj (toDeg _ y)
  hT θ _ _ u := contraFFun_hamMap (opF θ.unop) (M.compat θ.unop) ht hl u.hom
  T_id k _ := hamOp_id' M k t _ _
  T_comp θ θ' _ := hamOp_comp' M θ θ' t _ _

variable (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)

/-- **`P × Q`, both covariant (case `(+, -)`).** -/
def pqcovFam (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false) : CovFam M where
  Γ k := PQcov (M.U k.unop.len) s t hs ht (toDeg k.unop.len x) (toDeg k.unop.len y) hls hlt
  T θ z := (hamMap (opF θ.unop) (M.compat θ.unop) s (toDeg _ x) z.obj).prod
    (hamMap (opF θ.unop) (M.compat θ.unop) t z.obj (toDeg _ y))
  hT θ _ _ u := (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod
    (covLFun_hamMap (opF θ.unop) (M.compat θ.unop) hs hls u.hom)
    (covFFun_hamMap (opF θ.unop) (M.compat θ.unop) ht hlt u.hom u.property)).trans
      (prod_comp_prod _ _ _ _).symm)
  T_id k _ := by rw [hamOp_id', hamOp_id']; rfl
  T_comp θ θ' _ := by rw [hamOp_comp', hamOp_comp']; rfl

/-- **`P × Q`, both contravariant (case `(-, +)`).** -/
def pqcontraFam (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true) : ContraFam M where
  Γ k := PQcontra (M.U k.unop.len) s t hs ht (toDeg k.unop.len x) (toDeg k.unop.len y) hls hlt
  T θ z := (hamMap (opF θ.unop) (M.compat θ.unop) s (toDeg _ x) z.obj).prod
    (hamMap (opF θ.unop) (M.compat θ.unop) t z.obj (toDeg _ y))
  hT θ _ _ u := (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod
    (contraLFun_hamMap (opF θ.unop) (M.compat θ.unop) hs hls u.hom u.property)
    (contraFFun_hamMap (opF θ.unop) (M.compat θ.unop) ht hlt u.hom)).trans
      (prod_comp_prod _ _ _ _).symm)
  T_id k _ := by rw [hamOp_id', hamOp_id']; rfl
  T_comp θ θ' _ := by rw [hamOp_comp', hamOp_comp']; rfl

/-- The constant contravariant point. -/
def ptContraFam : ContraFam M where
  Γ k := (Functor.const (Wk M k)ᵒᵖ).obj (Cat.of Pt.{u, u})
  T _ _ := ptF
  hT _ _ _ _ := rfl
  T_id _ _ := rfl
  T_comp _ _ _ := rfl

/-- The constant covariant point. -/
def ptCovFam : CovFam M where
  Γ k := (Functor.const (Wk M k)).obj (Cat.of Pt.{u, u})
  T _ _ := ptF
  hT _ _ _ _ := rfl
  T_id _ _ := rfl
  T_comp _ _ _ := rfl

end Fams

/-! ### The relative simplicial functor on the endpoint families -/

section FamMaps

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type u} [Category.{u} D] [SimplicialCategory D]
  {M : DegMarking C} {M' : DegMarking D} (F : RelSF M M')

def pcovMap (s : SWord) (hs : 0 < s.n) (hl : s.s (lp hs) = true) (x : C) :
    CovFamMap F (pcovFam M s hs hl x) (pcovFam M' s hs hl (F.obj x)) where
  μ k z := hamMap (degF F k.unop.len) (degF_rel F _) s (toDeg _ x) z.obj
  hμ k _ _ u := covLFun_hamMap (degF F _) (degF_rel F _) hs hl u.hom
  comm θ _ := ham_comm F θ s _ _

def pcontraMap (s : SWord) (hs : 0 < s.n) (hl : s.s (lp hs) = false) (x : C) :
    ContraFamMap F (pcontraFam M s hs hl x) (pcontraFam M' s hs hl (F.obj x)) where
  μ k z := hamMap (degF F k.unop.len) (degF_rel F _) s (toDeg _ x) z.obj
  hμ k _ _ u := contraLFun_hamMap (degF F _) (degF_rel F _) hs hl u.hom u.property
  comm θ _ := ham_comm F θ s _ _

def qcovMap (t : SWord) (ht : 0 < t.n) (hl : t.s (fp ht) = false) (y : C) :
    CovFamMap F (qcovFam M t ht hl y) (qcovFam M' t ht hl (F.obj y)) where
  μ k z := hamMap (degF F k.unop.len) (degF_rel F _) t z.obj (toDeg _ y)
  hμ k _ _ u := covFFun_hamMap (degF F _) (degF_rel F _) ht hl u.hom u.property
  comm θ _ := ham_comm F θ t _ _

def qcontraMap (t : SWord) (ht : 0 < t.n) (hl : t.s (fp ht) = true) (y : C) :
    ContraFamMap F (qcontraFam M t ht hl y) (qcontraFam M' t ht hl (F.obj y)) where
  μ k z := hamMap (degF F k.unop.len) (degF_rel F _) t z.obj (toDeg _ y)
  hμ k _ _ u := contraFFun_hamMap (degF F _) (degF_rel F _) ht hl u.hom
  comm θ _ := ham_comm F θ t _ _

variable (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)

def pqcovMap (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false) :
    CovFamMap F (pqcovFam M s t hs ht x y hls hlt) (pqcovFam M' s t hs ht (F.obj x) (F.obj y) hls hlt) where
  μ k z := (hamMap (degF F k.unop.len) (degF_rel F _) s (toDeg _ x) z.obj).prod
    (hamMap (degF F k.unop.len) (degF_rel F _) t z.obj (toDeg _ y))
  hμ k _ _ u := (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod
    (covLFun_hamMap (degF F _) (degF_rel F _) hs hls u.hom)
    (covFFun_hamMap (degF F _) (degF_rel F _) ht hlt u.hom u.property)).trans
      (prod_comp_prod _ _ _ _).symm)
  comm θ _ := (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod (ham_comm F θ s _ _)
    (ham_comm F θ t _ _)).trans (prod_comp_prod _ _ _ _).symm)

def pqcontraMap (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true) :
    ContraFamMap F (pqcontraFam M s t hs ht x y hls hlt)
      (pqcontraFam M' s t hs ht (F.obj x) (F.obj y) hls hlt) where
  μ k z := (hamMap (degF F k.unop.len) (degF_rel F _) s (toDeg _ x) z.obj).prod
    (hamMap (degF F k.unop.len) (degF_rel F _) t z.obj (toDeg _ y))
  hμ k _ _ u := (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod
    (contraLFun_hamMap (degF F _) (degF_rel F _) hs hls u.hom u.property)
    (contraFFun_hamMap (degF F _) (degF_rel F _) ht hlt u.hom)).trans
      (prod_comp_prod _ _ _ _).symm)
  comm θ _ := (prod_comp_prod _ _ _ _).trans ((congrArg₂ Functor.prod (ham_comm F θ s _ _)
    (ham_comm F θ t _ _)).trans (prod_comp_prod _ _ _ _).symm)

def ptContraMap : ContraFamMap F (ptContraFam M) (ptContraFam M') where
  μ _ _ := ptF
  hμ _ _ _ _ := rfl
  comm _ _ := rfl

def ptCovMap : CovFamMap F (ptCovFam M) (ptCovFam M') where
  μ _ _ := ptF
  hμ _ _ _ _ := rfl
  comm _ _ := rfl

end FamMaps

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
