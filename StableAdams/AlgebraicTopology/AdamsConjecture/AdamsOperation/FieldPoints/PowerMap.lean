module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Endofunctor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.FrobeniusPoints
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The integral Adams operation `ψ^k` on the field points of the actual rigid nerves, for every field

For a monoid endomorphism `u : Fˣ →* Fˣ` of the units of a field:

* `mLabU`, `mLabU_mAct`, `oLabU`, `kLabU`, **`uCoord u J S`**: `u` acts on the model of the rigid nerve `D_J^S(S, N)`
  by `u` on sphere labels and `normalizerMap u` on normalizers (the generalization of `labCoord` from ring maps to
  monoid homomorphisms of the unit group);
* `XPts_psiU`, `Gpts_psiU`, `OPts_psiU`, `KPts_psiU`: on `F`-points the integral `ψ^k` (`psiSNHom k`) is the
  model map of `u = (·)^k` (`XPts_psi`, `Gpts_NPow`);
* **`rigPtsIso_psi`**: under `rigPtsIso`, the map `homDiag (psiSNHom k) J S` acts on `F`-points of every actual
  rigid nerve by the model Adams operation `uCoord (powMonoidHom k) J S`, for every field `F` (in particular `ℂ`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 8000000

variable {F : Type} [Field F] (u : Fˣ →* Fˣ)

/-- The model map of sphere points of a unit endomorphism. -/
abbrev mLabU (i : ℕ) (s : SimplexCategoryᵒᵖ) : MX F i s → MX F i s :=
  fun v => ((sphereModel i).map (AdamsNormSch.discHom u)).app s v

theorem mLabU_mAct (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F i s) (x : Normalizer i Fˣ) :
    mLabU u i s (mAct F i s v x) = mAct F i s (mLabU u i s v) (normalizerMap u x) := by
  match i with
  | 0 => rfl
  | m + 1 =>
    change powLab (x := s.unop) (m + 1) (AdamsNormSch.discHom u)
        (AdamsNormSch.nPow (G := Fˣ) (x := s.unop) x⁻¹ (v : Pow Fˣ (m + 1) s.unop)) =
      AdamsNormSch.nPow (G := Fˣ) (x := s.unop) (normalizerMap u x)⁻¹
        (powLab (x := s.unop) (m + 1) (AdamsNormSch.discHom u) v)
    rw [← map_inv]
    exact AdamsNormSch.powLab_nPow u x⁻¹ (v : Pow Fˣ (m + 1) s.unop)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The model map of `O_{J,S}`. -/
def oLabU (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) : OModel F J s S :=
  (fun k => mLabU u _ s (o.1 k), fun k => normalizerMap u (o.2 k))

/-- The model map of `K_J`. -/
def kLabU : KModel F J →* KModel F J where
  toFun g := (fun t => normalizerMap u (g.1 t), fun k => normalizerMap u (g.2 k))
  map_one' := Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)

/-- **The model coordinate functor of a unit endomorphism** on the rigid nerve `D_J^S(S, N)`. -/
def uCoord : SimpCoord (oSimpData F J S) (oSimpData F J S) where
  Φ s := CoordFunctor.ofEquivariant (oLabU u J S s) (kLabU u J)
    (fun o g => Prod.ext (funext fun k => mLabU_mAct u _ s (o.1 k) (g.1 (sEnum S k)))
      (funext fun k => map_mul _ (o.2 k) (g.2 k)))
  F_natural α o := Prod.ext (funext fun k => by
      change (((sphereModel _).map (AdamsNormSch.discHom u)).app _ ≫ ((sphereModel _).obj (unitsDisc F)).map α)
          (o.1 k) =
        (((sphereModel _).obj (unitsDisc F)).map α ≫ ((sphereModel _).map (AdamsNormSch.discHom u)).app _) (o.1 k)
      rw [NatTrans.naturality]) rfl
  L_natural _ _ _ := rfl

variable (k : ℕ) (hk : 0 < k)

omit J S in
/-- **`ψ^k` on `F`-points of the factors is the model power map.** -/
theorem XPts_psiU (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F i s) :
    XPts F i s (mLabU (powMonoidHom k) i s v) = XPts F i s v ≫ ((psiSNHom k hk).fX i).app s := by
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    ext1
    exact (XPts_psi F k hk m s v).symm

omit J S in
/-- **`ψ^k` on `F`-points of the normalizers is `normalizerMap (·)^k`.** -/
theorem Gpts_psiU (i : ℕ) (x : Normalizer i Fˣ) :
    Gpts F i (normalizerMap (powMonoidHom k) x) = Gpts F i x ≫ (psiSNHom k hk).fG i := by
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 => exact (Gpts_NPow k m x).symm

lemma finLift_HIhom_psi (x : ∀ j, Normalizer (muI J (compEnum n j).1) Fˣ) :
    (finLift _ fun j => Gpts F _ (normalizerMap (powMonoidHom k) (x j))) =
      (finLift _ fun j => Gpts F _ (x j)) ≫ HIhom (psiSNHom k hk) J := by
  refine finProd_ext _ fun j => ?_
  rw [finLift_π, Category.assoc, HIhom_finπ, ← Category.assoc, finLift_π]
  exact Gpts_psiU k hk _ (x j)

theorem OPts_psiU (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) :
    OPts F J s S (oLabU (powMonoidHom k) J S s o) = OPts F J s S o ≫ OIShom (psiSNHom k hk) J s S := by
  refine PZ.OIS_ext J (fun j => ?_) ?_
  · rw [OPts_xc, Category.assoc, OIShom_xc, ← Category.assoc, OPts_xc]
    exact XPts_psiU k hk _ s (o.1 j)
  · rw [OPts_cc, Category.assoc, OIShom_cc, ← Category.assoc, OPts_cc]
    exact finLift_HIhom_psi J k hk o.2

theorem KPts_psiU (g : KModel F J) : KPts F J (kLabU (powMonoidHom k) J g) = KPts F J g ≫ KIhom (psiSNHom k hk) J := by
  apply CartesianMonoidalCategory.hom_ext
  · refine finProd_ext _ fun t => ?_
    have h := KIhom_gc (psiSNHom k hk) (I := J) t
    change KPts F J (kLabU (powMonoidHom k) J g) ≫ PZ.gc J t = (KPts F J g ≫ KIhom (psiSNHom k hk) J) ≫ PZ.gc J t
    refine (KPts_gc F J _ t).trans ((Gpts_psiU k hk _ (g.1 t)).trans ?_)
    rw [Category.assoc, h, ← KPts_gc F J g t, Category.assoc]
  · change KPts F J (kLabU (powMonoidHom k) J g) ≫ PZ.hc J = (KPts F J g ≫ KIhom (psiSNHom k hk) J) ≫ PZ.hc J
    rw [Category.assoc, KIhom_hc, ← Category.assoc, KPts_hc, KPts_hc]
    exact finLift_HIhom_psi J k hk g.2

lemma ptsCoord_psiU :
    (ptsCoordOIS F J S).ptDiagHom ≫ (ptsCoord (homSimpCoord (psiSNHom k hk) S) (TF F)).ptDiagHom =
      (uCoord (powMonoidHom k) J S).ptDiagHom ≫ (ptsCoordOIS F J S).ptDiagHom := by
  ext s p
  refine Prod.ext (OPts_psiU J S k hk s p.1).symm (funext fun j => ?_)
  change lift _ (KPts F J (p.2 j)) ≫ snd _ _ ≫ KIhom (psiSNHom k hk) J = KPts F J (kLabU (powMonoidHom k) J (p.2 j))
  rw [lift_snd_assoc]
  exact (KPts_psiU J k hk (p.2 j)).symm

/-- **The integral Adams operation on the `F`-points of every actual rigid nerve is the model Adams operation**
`uCoord (·)^k`, for every field `F`. -/
theorem rigPtsIso_psi :
    Functor.whiskerRight (homDiag (psiSNHom k hk) (I := J) S) (coyoneda.obj (op (TF F))) ≫ (rigPtsIso F J S).hom =
      (rigPtsIso F J S).hom ≫ (uCoord (powMonoidHom k) J S).ptDiagHom := by
  have := isIso_ptsCoordOIS F J S
  change _ ≫ (diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J S).ptDiagHom =
    ((diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J S).ptDiagHom) ≫ _
  rw [← Category.assoc, diagPtsIso_diagHom, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, ptsCoord_psiU, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end StableAdams.ArithmeticFractureSquare.PointNerve
