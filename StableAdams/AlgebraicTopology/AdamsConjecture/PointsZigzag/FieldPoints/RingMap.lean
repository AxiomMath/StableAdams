module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RigidNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.AdamsNormalizerAction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ring maps on the field points of the actual rigid nerves: Adams operations

* `preCoord`, `diagPtsIso_pre`: precomposition with a map of test objects is a coordinate functor on the point
  actions, and `diagPtsIso` is natural in the test object;
* `mLab_mAct`, `XPts_lab`, `Gpts_lab`, `OPts_lab`, `KPts_lab`, `labCoord`: a ring map `φ : F → F'` acts on the
  model by `Units.map φ` on sphere labels and normalizers, matching precomposition with `Spec φ` on the actual
  `F`-points (every rank, including the rank-zero point, every support);
* **`rigPtsIso_pre`**: under `rigPtsIso`, `Spec φ`-precomposition on the actual rigid nerve points (natural in
  every map of nerves) is the model map `labCoord φ`;
* **`teichRigPts_adams`**: on the points of every actual `D_J^S`, the Teichmüller map intertwines the Frobenius
  `Fr^q` of `F̄_q` with the Galois symmetry `ψ` of `ℂ` (`ι ∘ Fr^q = ψ ∘ ι`, from the existing `iota_psiDisc` and
  `adamsDisc_comp_teich`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Precomposition on points of a diagonal action nerve -/

section generic

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  {X : SimplicialObject C} {G : C} [GrpObj G] (A : SimplicialRightAct X G) {T T' : C} (f : T' ⟶ T)

/-- **Precomposition with `f : T' ⟶ T` as a coordinate functor on the point actions.** -/
def preCoord : SimpCoord (ptsData A T) (ptsData A T') where
  Φ s :=
    { F := fun x => f ≫ x
      L := fun _ g => f ≫ g
      tgt := fun x g => by
        change f ≫ (lift x g ≫ (A.act s).act) = lift (f ≫ x) (f ≫ g) ≫ (A.act s).act
        rw [← Category.assoc, comp_lift]
      one := fun _ => MonObj.comp_one f
      mul := fun _ g h => MonObj.comp_mul f g h }
  F_natural _ x := Category.assoc f x _
  L_natural _ _ _ := rfl

/-- **The diagonal-points isomorphism is natural in the test object.** -/
theorem diagPtsIso_pre :
    Functor.whiskerLeft (bisimplicialDiag.obj (actionBisimplicial A)) (coyoneda.map f.op) ≫
        (diagPtsIso A T').hom = (diagPtsIso A T).hom ≫ (preCoord A f).ptDiagHom := by
  ext s h
  exact nervePts_comp f h

end generic

/-! ### Ring maps on the model -/

variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')

/-- The induced map of discrete unit groups. -/
abbrev uLab : unitsDisc F ⟶ unitsDisc F' := AdamsNormSch.discHom (Units.map φ.toMonoidHom)

/-- `Spec φ` as a map over `Spec ℤ`. -/
abbrev specOv : TF F' ⟶ TF F := Over.homMk (specMap φ) (toZB_eq _ _)

/-- The model map of sphere points of a ring map. -/
abbrev mLab (i : ℕ) (s : SimplexCategoryᵒᵖ) : MX F i s → MX F' i s :=
  fun v => ((sphereModel i).map (uLab φ)).app s v

theorem mLab_mAct (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F i s) (x : Normalizer i Fˣ) :
    mLab φ i s (mAct F i s v x) = mAct F' i s (mLab φ i s v) (normalizerMap (Units.map φ.toMonoidHom) x) := by
  match i with
  | 0 => rfl
  | m + 1 =>
    change powLab (x := s.unop) (m + 1) (uLab φ)
        (AdamsNormSch.nPow (G := Fˣ) (x := s.unop) x⁻¹ (v : Pow Fˣ (m + 1) s.unop)) =
      AdamsNormSch.nPow (G := F'ˣ) (x := s.unop) (normalizerMap (Units.map φ.toMonoidHom) x)⁻¹
        (powLab (x := s.unop) (m + 1) (uLab φ) v)
    rw [← map_inv]
    exact AdamsNormSch.powLab_nPow (Units.map φ.toMonoidHom) x⁻¹ (v : Pow Fˣ (m + 1) s.unop)

theorem XPts_lab (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F i s) :
    XPts F' i s (mLab φ i s v) = specOv φ ≫ XPts F i s v := by
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    ext1
    exact (specMap_powPt m φ (v : Pow Fˣ (m + 1) s.unop)).symm

theorem Gpts_lab (i : ℕ) (x : Normalizer i Fˣ) :
    Gpts F' i (normalizerMap (Units.map φ.toMonoidHom) x) = specOv φ ≫ Gpts F i x := by
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    change ofNorm (TF F') _ = specOv φ ≫ ofNorm (TF F) _
    rw [← ofNorm_comp]
    congr 1
    refine SemidirectProduct.ext (funext fun k => Units.ext ?_) rfl
    apply (gammaEquiv F').injective
    change gammaEquiv F' ((gammaEquiv F').symm (φ (((x.left k)⁻¹ : Fˣ) : F))) =
      gammaEquiv F' ((specMap φ).appTop ((gammaEquiv F).symm (((x.left k)⁻¹ : Fˣ) : F)))
    rw [gammaEquiv_specMap, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

section OIS

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The model map of `O_{J,S}`. -/
def oLab (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) : OModel F' J s S :=
  (fun k => mLab φ _ s (o.1 k), fun k => normalizerMap (Units.map φ.toMonoidHom) (o.2 k))

/-- The model map of `K_J`. -/
def kLab : KModel F J →* KModel F' J where
  toFun g := (fun t => normalizerMap (Units.map φ.toMonoidHom) (g.1 t),
    fun k => normalizerMap (Units.map φ.toMonoidHom) (g.2 k))
  map_one' := Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)

theorem OPts_lab (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) :
    OPts F' J s S (oLab φ J S s o) = specOv φ ≫ OPts F J s S o := by
  refine PZ.OIS_ext J (fun k => ?_) ?_
  · rw [OPts_xc, Category.assoc, OPts_xc]
    exact XPts_lab φ _ s (o.1 k)
  · rw [OPts_cc, Category.assoc, OPts_cc, comp_finLift]
    congr 1
    funext k
    exact Gpts_lab φ _ (o.2 k)

theorem KPts_lab (g : KModel F J) : KPts F' J (kLab φ J g) = specOv φ ≫ KPts F J g := by
  apply CartesianMonoidalCategory.hom_ext
  · refine finProd_ext _ fun t => ?_
    have h1 := KPts_gc F' J (kLab φ J g) t
    have h2 := KPts_gc F J g t
    simp only [Category.assoc] at h1 h2 ⊢
    rw [h1, h2]
    exact Gpts_lab φ _ (g.1 t)
  · rw [KPts_hc, Category.assoc, KPts_hc, comp_finLift]
    congr 1
    funext k
    exact Gpts_lab φ _ (g.2 k)

/-- **The model coordinate functor of a ring map.** -/
def labCoord : SimpCoord (oSimpData F J S) (oSimpData F' J S) where
  Φ s := CoordFunctor.ofEquivariant (oLab φ J S s) (kLab φ J)
    (fun o g => Prod.ext (funext fun k => mLab_mAct φ _ s (o.1 k) (g.1 (sEnum S k)))
      (funext fun k => map_mul _ (o.2 k) (g.2 k)))
  F_natural α o := Prod.ext (funext fun k => by
      change (((sphereModel _).map (uLab φ)).app _ ≫ ((sphereModel _).obj (unitsDisc F')).map α) (o.1 k) =
        (((sphereModel _).obj (unitsDisc F)).map α ≫ ((sphereModel _).map (uLab φ)).app _) (o.1 k)
      rw [NatTrans.naturality]) rfl
  L_natural _ _ _ := rfl

lemma ptsCoordOIS_pre :
    (ptsCoordOIS F J S).ptDiagHom ≫ (preCoord (PZ.actSimp J S) (specOv φ)).ptDiagHom =
      (labCoord φ J S).ptDiagHom ≫ (ptsCoordOIS F' J S).ptDiagHom := by
  ext s p
  refine Prod.ext (OPts_lab φ J S s p.1).symm (funext fun k => (KPts_lab φ J (p.2 k)).symm)

/-- **Ring maps on the field points of the actual rigid nerve `D_J^S` are the model maps**: precomposition with
`Spec φ` (natural in every map of nerves) corresponds under `rigPtsIso` to `labCoord φ`. -/
theorem rigPtsIso_pre :
    Functor.whiskerLeft (PZ.rigN J S) (coyoneda.map (specOv φ).op) ≫ (rigPtsIso F' J S).hom =
      (rigPtsIso F J S).hom ≫ (labCoord φ J S).ptDiagHom := by
  have := isIso_ptsCoordOIS F J S
  have := isIso_ptsCoordOIS F' J S
  change _ ≫ (diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F' J S).ptDiagHom =
    ((diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J S).ptDiagHom) ≫ _
  rw [← Category.assoc, diagPtsIso_pre, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, ptsCoordOIS_pre, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

end OIS

/-! ### The Teichmüller–Frobenius square on the nerve points -/

section teichAdams

open GradedPermCat

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- The model square of label maps: `ι ∘ Fr^q = ψ ∘ ι` on sphere points. -/
theorem mIota_mLab (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) i s) :
    mIota E i s (mLab (frobenius (Fqbar q) q) i s v) = mLab E.ψ.toRingHom i s (mIota E i s v) := by
  change ((sphereModel i).map (uLab (frobenius (Fqbar q) q)) ≫ (sphereModel i).map (iota E)).app s v =
    ((sphereModel i).map (iota E) ≫ (sphereModel i).map (uLab E.ψ.toRingHom)).app s v
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have h : uLab (frobenius (Fqbar q) q) ≫ iota E = iota E ≫ uLab E.ψ.toRingHom := (iota_psiDisc E).symm
  rw [h]

lemma normalizerMap_teich_frob {n : ℕ} (x : Normalizer n (Fqbar q)ˣ) :
    normalizerMap E.teich (normalizerMap (Units.map (frobenius (Fqbar q) q).toMonoidHom) x) =
      normalizerMap (Units.map E.ψ.toRingHom.toMonoidHom) (normalizerMap E.teich x) := by
  refine SemidirectProduct.ext (funext fun k => ?_) rfl
  exact (DFunLike.congr_fun E.adamsDisc_comp_teich (x.left k)).symm

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

lemma teichCoord_lab :
    (labCoord (frobenius (Fqbar q) q) J S).ptDiagHom ≫ (teichCoord E J S).ptDiagHom =
      (teichCoord E J S).ptDiagHom ≫ (labCoord E.ψ.toRingHom J S).ptDiagHom := by
  ext s p
  refine Prod.ext (Prod.ext (funext fun k => mIota_mLab E _ s (p.1.1 k))
    (funext fun k => normalizerMap_teich_frob E (p.1.2 k))) (funext fun k => ?_)
  exact Prod.ext (funext fun t => normalizerMap_teich_frob E ((p.2 k).1 t))
    (funext fun t => normalizerMap_teich_frob E ((p.2 k).2 t))

/-- **The Teichmüller–Frobenius square on the points of every actual rigid nerve `D_J^S`**:
`ι ∘ Fr^q = ψ ∘ ι`, with `Fr^q` and `ψ` acting by `Spec` of the ring maps. -/
theorem teichRigPts_adams :
    teichRigPts E J S ≫ Functor.whiskerLeft (PZ.rigN J S) (coyoneda.map (specOv E.ψ.toRingHom).op) =
      Functor.whiskerLeft (PZ.rigN J S) (coyoneda.map (specOv (frobenius (Fqbar q) q)).op) ≫ teichRigPts E J S := by
  have hC := rigPtsIso_pre E.ψ.toRingHom J S
  have hF := rigPtsIso_pre (frobenius (Fqbar q) q) J S
  have hC' : (rigPtsIso ℂ J S).inv ≫ Functor.whiskerLeft (PZ.rigN J S) (coyoneda.map (specOv E.ψ.toRingHom).op) =
      (labCoord E.ψ.toRingHom J S).ptDiagHom ≫ (rigPtsIso ℂ J S).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hC, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold teichRigPts
  rw [Category.assoc, Category.assoc, hC', ← Category.assoc ((rigPtsIso (Fqbar q) J S).hom),
    ← Category.assoc (Functor.whiskerLeft _ _), hF]
  simp only [Category.assoc]
  rw [← Category.assoc (teichCoord E J S).ptDiagHom, ← teichCoord_lab, Category.assoc]

end teichAdams

end StableAdams.ArithmeticFractureSquare.PointNerve
