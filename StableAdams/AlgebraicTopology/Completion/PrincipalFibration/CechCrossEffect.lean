module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicExactSequence
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.CrossEffectTowerTot
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.CrossEffectTower
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Iterated
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Čech cross effects of a principal map

A *principal structure* on `q : E ⟶ B` with fibre `(Ω, ω₀)` (`PrincipalAct`) is an action
`act : Ω × E ⟶ E` over `B` and a difference map `dif : E ×_B E ⟶ Ω` which are mutually inverse
shears (`(ω, e) ↦ (ω · e, e)` and `(e, e') ↦ (dif (e, e'), e')`), with `dif (e₀, e₀) = ω₀`. For a pointed
space `W` over `B` with a *simplicial* pointed lift `s : W ⟶ E` (`LiftOv`):

* `shearInv L : E ×_B W ⟶ Ω × W`, `(e, w) ↦ (dif (e, s w), w)`, is an isomorphism (`shearIso`);
* `g1Cech P L : U_1 W ⟶ C^• Ω` (the resolution of `(e, w) ↦ dif (e, s w)` on `U_1 W`), and
  **`rlp_I_tot_g1Cech`**: `Tot U_1 W ⟶ Tot C^• Ω` is a trivial fibration;
* `crossRhoCech k L : U_k (E ×_B W) ⟶ U_k W`, surjective, with kernel `U_{k+1} W`;
* **`contr_tot_cfCech`**: for `k ≥ 2`, `Tot U_k W` is contractible.

In particular, for `W = E` (lift `𝟙`) these are the `U_k` of the magic exact sequence.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
  SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.MonadResolution

variable {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌}

/-! ### Maps into fibre products -/

/-- The map into `E ×_B V` with components `f` and `g`. -/
def FPlift {X V : SSet.{u}} {p : V ⟶ B} (f : X ⟶ E) (g : X ⟶ V) (h : f ≫ q = g ≫ p) :
    X ⟶ FP q p where
  app n := TypeCat.ofHom fun x => ⟨(f.app n x, g.app n x), by
    have := congrArg (fun φ => φ.app n x) h
    exact this⟩
  naturality n n' θ := by
    ext x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change f.app n' (X.map θ x) = E.map θ (f.app n x)
      exact NatTrans.naturality_apply f θ x
    · change g.app n' (X.map θ x) = V.map θ (g.app n x)
      exact NatTrans.naturality_apply g θ x

@[simp] lemma FPlift_fst {X V : SSet.{u}} {p : V ⟶ B} (f : X ⟶ E) (g : X ⟶ V)
    (h : f ≫ q = g ≫ p) : FPlift f g h ≫ FPfst p = f := rfl

@[simp] lemma FPlift_snd {X V : SSet.{u}} {p : V ⟶ B} (f : X ⟶ E) (g : X ⟶ V)
    (h : f ≫ q = g ≫ p) : FPlift f g h ≫ FPsnd p = g := rfl

/-- Maps into a fibre product agree when their projections do. -/
lemma FP_hom_ext {X V : SSet.{u}} {p : V ⟶ B} {f g : X ⟶ FP q p}
    (h1 : f ≫ FPfst p = g ≫ FPfst p) (h2 : f ≫ FPsnd p = g ≫ FPsnd p) : f = g := by
  ext n x
  exact Subtype.ext (Prod.ext (congrArg (fun φ => φ.app n x) h1)
    (congrArg (fun φ => φ.app n x) h2))

/-! ### Principal structures and lifts -/

variable (q e₀) in
/-- **A principal structure** on `q` with fibre `(Ω, ω₀)`: an action over `B` and a difference map,
mutually inverse as shears. -/
structure PrincipalAct (Ω : SSet.{u}) (ω₀ : Ω _⦋0⦌) where
  /-- The action `(ω, e) ↦ ω · e`. -/
  act : Ω ⊗ E ⟶ E
  /-- It lies over `B`. -/
  act_q : act ≫ q = snd Ω E ≫ q
  /-- The difference `(e, e') ↦ e - e'`. -/
  dif : FP q q ⟶ Ω
  /-- `dif (ω · e, e) = ω`. -/
  dif_act : FPlift act (snd Ω E) act_q ≫ dif = fst Ω E
  /-- `dif (e, e') · e' = e`. -/
  act_dif : lift dif (FPsnd q) ≫ act = FPfst q
  /-- `dif (e₀, e₀) = ω₀`. -/
  dif_pt : dif.app _ ⟨(e₀, e₀), rfl⟩ = ω₀

variable (q e₀) in
/-- A pointed space over `B` with a simplicial pointed lift to `E`. -/
structure LiftOv where
  /-- The space over `B`. -/
  W : Ov q e₀
  /-- The lift. -/
  s : W.V ⟶ E
  /-- It lies over `B`. -/
  hs : s ≫ q = W.p
  /-- It is pointed. -/
  hs₀ : s.app _ W.v₀ = e₀

/-- `E ×_B W` with the lift through the second projection. -/
def LiftOv.fp (L : LiftOv q e₀) : LiftOv q e₀ where
  W := L.W.fp
  s := FPsnd L.W.p ≫ L.s
  hs := by
    change (FPsnd L.W.p ≫ L.s) ≫ q = FPsnd L.W.p ≫ L.W.p
    rw [Category.assoc, L.hs]
  hs₀ := L.hs₀

/-- The section `w ↦ (s w, w)` of the second projection. -/
def LiftOv.sec (L : LiftOv q e₀) : Ov.Hom L.W L.W.fp where
  h := FPlift L.s (𝟙 _) (by rw [L.hs, Category.id_comp])
  hp := rfl
  hb := Subtype.ext (Prod.ext L.hs₀ rfl)

variable (q e₀) in
/-- `E` itself, lifted by the identity. -/
def LiftOv.self : LiftOv q e₀ := ⟨Eov q e₀, 𝟙 E, Category.id_comp _, rfl⟩

variable {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌} (P : PrincipalAct q e₀ Ω ω₀)

/-- `(e, w) ↦ (e, s w)`. -/
def pairS (L : LiftOv q e₀) : FP q L.W.p ⟶ FP q q :=
  FPlift (FPfst L.W.p) (FPsnd L.W.p ≫ L.s) (by rw [Category.assoc, L.hs, FPfst_q])

/-- `(e, w) ↦ dif (e, s w)`. -/
def difL (L : LiftOv q e₀) : FP q L.W.p ⟶ Ω := pairS L ≫ P.dif

lemma difL_pt (L : LiftOv q e₀) : (difL P L).app _ (L.W.fp).v₀ = ω₀ := by
  have h : (pairS L).app _ (L.W.fp).v₀ = ⟨(e₀, e₀), rfl⟩ := Subtype.ext (Prod.ext rfl L.hs₀)
  change P.dif.app _ ((pairS L).app _ (L.W.fp).v₀) = ω₀
  rw [h, P.dif_pt]

/-- The shear `(e, w) ↦ (dif (e, s w), w)`. -/
def shearInv (L : LiftOv q e₀) : FP q L.W.p ⟶ Ω ⊗ L.W.V := lift (difL P L) (FPsnd L.W.p)

/-- The inverse shear `(ω, w) ↦ (ω · s w, w)`. -/
def shear (L : LiftOv q e₀) : Ω ⊗ L.W.V ⟶ FP q L.W.p :=
  FPlift (lift (fst Ω L.W.V) (snd Ω L.W.V ≫ L.s) ≫ P.act) (snd Ω L.W.V) (by
    rw [Category.assoc, P.act_q, ← Category.assoc, lift_snd, Category.assoc, L.hs])

lemma pairS_comp_lift (L : LiftOv q e₀) :
    lift (difL P L) (FPsnd L.W.p ≫ L.s) = pairS L ≫ lift P.dif (FPsnd q) := by
  rw [comp_lift]
  rfl

lemma shearInv_shear (L : LiftOv q e₀) : shearInv P L ≫ shear P L = 𝟙 _ := by
  refine FP_hom_ext ?_ ?_
  · rw [Category.id_comp, shear, Category.assoc, FPlift_fst, ← Category.assoc, shearInv, comp_lift,
      lift_fst, ← Category.assoc, lift_snd, pairS_comp_lift, Category.assoc, P.act_dif]
    rfl
  · rw [Category.id_comp, shear, Category.assoc, FPlift_snd, shearInv, lift_snd]

lemma shear_shearInv (L : LiftOv q e₀) : shear P L ≫ shearInv P L = 𝟙 _ := by
  have hY : shear P L ≫ pairS L =
      lift (fst Ω L.W.V) (snd Ω L.W.V ≫ L.s) ≫ FPlift P.act (snd Ω E) P.act_q := by
    refine FP_hom_ext ?_ ?_
    · rw [Category.assoc, pairS, FPlift_fst, Category.assoc, FPlift_fst, shear, FPlift_fst]
    · rw [Category.assoc, pairS, FPlift_snd, Category.assoc, FPlift_snd, lift_snd, shear,
        ← Category.assoc, FPlift_snd]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.id_comp, Category.assoc, shearInv, lift_fst, difL, ← Category.assoc, hY,
      Category.assoc, P.dif_act, lift_fst]
  · rw [Category.id_comp, Category.assoc, shearInv, lift_snd, shear, FPlift_snd]

/-- The shear as an isomorphism `E ×_B W ≅ Ω × W`. -/
def shearIso (L : LiftOv q e₀) : FP q L.W.p ≅ Ω ⊗ L.W.V where
  hom := shearInv P L
  inv := shear P L
  hom_inv_id := shearInv_shear P L
  inv_hom_id := shear_shearInv P L

/-! ### The first cross effect -/

variable {R : Type u} [CommRing R]

/-- The pairing `C^•(E ×_B W) ⟶ C^• Ω × C^• W` of the resolutions of `difL` and the projection. -/
def pairCech (L : LiftOv q e₀) : PtLin.Hom (RCech R 1 L.W)
    (PtLin.prodLin (resPt (R := R) Ω ω₀) (resPt (R := R) L.W.V L.W.v₀)) :=
  PtLin.pairLin (resHom (R := R) (x₀ := (L.W.fp).v₀) (difL P L) (difL_pt P L))
    (resHom (R := R) (x₀ := (L.W.fp).v₀) (FPsnd L.W.p) rfl)

lemma shearInv_pt (L : LiftOv q e₀) : (shearInv P L).app _ (L.W.fp).v₀ = pt₀ ω₀ L.W.v₀ :=
  Prod.ext (difL_pt P L) rfl

/-- **`Tot` of the pairing is a trivial fibration.** -/
theorem rlp_I_tot_pairCech (L : LiftOv q e₀) :
    I.rlp (Tot.map (pairCech (R := R) P L).φ) := by
  have he : (pairCech (R := R) P L).φ =
      (resHom (R := R) (shearInv P L) (shearInv_pt P L)).φ ≫ (resPair (R := R) ω₀ L.W.v₀).φ := by
    refine PtLin.Hom.φ_eq (pairCech (R := R) P L)
      ((resHom (R := R) (shearInv P L) (shearInv_pt P L)).comp (resPair (R := R) ω₀ L.W.v₀)) ?_
    intro n p x
    refine Prod.ext ?_ ?_
    · change (resHom (R := R) (x₀ := (L.W.fp).v₀) (difL P L) (difL_pt P L)).h.fL n p x =
        (resFst (R := R) ω₀ L.W.v₀).h.fL n p
          ((resHom (R := R) (shearInv P L) (shearInv_pt P L)).h.fL n p x)
      exact (resHom_fL_congr (difL_pt P L) _ (lift_fst _ _).symm n p x).trans
        (resHom_comp_fL _ _ _ _ n p x).symm
    · change (resHom (R := R) (x₀ := (L.W.fp).v₀) (FPsnd L.W.p) rfl).h.fL n p x =
        (resSnd (R := R) ω₀ L.W.v₀).h.fL n p
          ((resHom (R := R) (shearInv P L) (shearInv_pt P L)).h.fL n p x)
      exact (resHom_fL_congr (a₀ := (L.W.fp).v₀) rfl _ (lift_snd _ _).symm n p x).trans
        (resHom_comp_fL _ _ _ _ n p x).symm
  have hiso : IsIso (Tot.map (resHom (R := R) (shearInv P L) (shearInv_pt P L)).φ) := by
    change IsIso (Tot.map ((resolutionFunctor (StableAdams.ArithmeticFractureSquare.Affine.simplicialMonad R)).map (shearIso P L).hom))
    infer_instance
  have he' : Tot.map (pairCech (R := R) P L).φ =
      Tot.map (resHom (R := R) (shearInv P L) (shearInv_pt P L)).φ ≫
        Tot.map (resPair (R := R) ω₀ L.W.v₀).φ :=
    (congrArg Tot.map he).trans (Tot.map_comp _ _)
  rw [he']
  refine MorphismProperty.comp_mem _ _ _ ?_ (rlp_I_tot_resPair (R := R) ω₀ L.W.v₀)
  intro _ _ i _
  infer_instance

/-- `(1, 0) : C^• Ω ⟶ C^• Ω × C^• W`. -/
def incZeroCech (L : LiftOv q e₀) : PtLin.Hom (resPt (R := R) Ω ω₀)
    (PtLin.prodLin (resPt (R := R) Ω ω₀) (resPt (R := R) L.W.V L.W.v₀)) :=
  PtLin.pairLin (PtLin.Hom.id _) (resHom (R := R) (SSet.const L.W.v₀) (by
    rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    rfl))

/-- `g₁ : U_1 W ⟶ C^• Ω`. -/
def g1Cech (L : LiftOv q e₀) : PtLin.Hom (PtLin.sub (CFCech R 1 L.W)) (resPt (R := R) Ω ω₀) :=
  (subIncLin (CFCech R 1 L.W)).comp
    (resHom (R := R) (x₀ := (L.W.fp).v₀) (difL P L) (difL_pt P L))

/-- **`U_1 W ⟶ C^• Ω` is a pullback of the pairing.** -/
theorem isPullback_g1Cech (L : LiftOv q e₀) :
    IsPullback (subIncLin (CFCech R 1 L.W)).φ (g1Cech (R := R) P L).φ
      (pairCech (R := R) P L).φ (incZeroCech (R := R) L).φ := by
  refine PtLin.isPullback_of_linear _ _ _ _ ?_ ?_ ?_
  · intro n p x
    refine Prod.ext rfl ?_
    exact ((rCech_fL 0 L.W.sndHom n p (dnCech x.1)).trans
      ((mem_CFCech_succ 0 L.W n p x.1).1 x.2).2).trans (resHom_const_fL _ _ _ n p _).symm
  · intro n p x x' h _
    exact Subtype.ext h
  · intro n p x₁ z hxz
    have h1 : (resHom (R := R) (x₀ := (L.W.fp).v₀) (difL P L) (difL_pt P L)).h.fL n p x₁ = z :=
      congrArg Prod.fst hxz
    have h2 : (resHom (R := R) (x₀ := (L.W.fp).v₀) (FPsnd L.W.p) rfl).h.fL n p x₁ =
        (resHom (R := R) (SSet.const L.W.v₀) (by
          rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
          rfl)).h.fL n p z :=
      congrArg Prod.snd hxz
    have hmem : x₁ ∈ (CFCech R 1 L.W).S n p :=
      (mem_CFCech_succ 0 L.W n p x₁).2 ⟨Submodule.mem_top,
        (rCech_fL 0 L.W.sndHom n p (dnCech x₁)).symm.trans (h2.trans (resHom_const_fL _ _ _ n p z))⟩
    exact ⟨⟨x₁, hmem⟩, rfl, h1⟩

/-- **`Tot U_1 W ⟶ Tot C^• Ω` is a trivial fibration.** -/
theorem rlp_I_tot_g1Cech (L : LiftOv q e₀) : I.rlp (Tot.map (g1Cech (R := R) P L).φ) :=
  MorphismProperty.of_isPullback ((isPullback_g1Cech (R := R) P L).map Tot)
    (rlp_I_tot_pairCech P L)

/-! ### The tower `U_{k+1} W ⟶ U_k (E ×_B W) ⟶ U_k W` -/

/-- `ρ_k : U_k (E ×_B W) ⟶ U_k W`, the resolution of the deletion. -/
def crossRhoCech (k : ℕ) (L : LiftOv q e₀) :
    PtLin.Hom (PtLin.sub (CFCech R k L.W.fp)) (PtLin.sub (CFCech R k L.W)) :=
  (rCech R k L.W.sndHom).restrictSub _ _ fun n p x hx => by
    rw [rCech_fL]
    exact cfCech_mapL k _ n x hx

/-- **`ρ_k` is surjective** (split by the resolution of the section `w ↦ (s w, w)`). -/
lemma crossRhoCech_surjective (k : ℕ) (L : LiftOv q e₀) (n : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Surjective ((crossRhoCech (R := R) k L).h.fL n p) := by
  intro y
  refine ⟨⟨kCX k n (L.sec.toL p) y.1, cfCech_mapL (R := R) k (L.sec.toL p) n y.1 y.2⟩,
    Subtype.ext ?_⟩
  exact (PtLin.Hom.restrictSub_fL_val _ _ _ _ n p _).trans ((rCech_fL k _ n p _).trans
    ((kCX_comp k n _ _ _).trans ((kCX_congr k n _ (LevelHom.id _ p) rfl _).trans (kCX_id k n _))))

/-- The inclusion `U_{k+1} W ⟶ U_k (E ×_B W)`. -/
def cfInclCech (k : ℕ) (L : LiftOv q e₀) :
    PtLin.Hom (PtLin.sub (CFCech R (k + 1) L.W)) (PtLin.sub (CFCech R k L.W.fp)) :=
  PtLin.subLe (A := RCech R k L.W.fp) (F := CFCech R (k + 1) L.W) fun _ _ _ h => h.1

/-- **`Tot U_{k+1} W` is contractible once `Tot ρ_k` is a weak equivalence.** -/
theorem contr_cfCech_succ_of_weq (k : ℕ) (L : LiftOv q e₀)
    (hW : SSetW.IsWeakEquivalence (Tot.map (crossRhoCech (R := R) k L).φ)) :
    Contr (Tot.obj (PtLin.sub (CFCech R (k + 1) L.W)).Z) :=
  PtLin.contr_of_exact (cfInclCech k L) (crossRhoCech k L)
    (fun m p x y hxy => Subtype.ext ((PtLin.subLe_fL_val _ m p x).symm.trans
      ((congrArg Subtype.val hxy).trans (PtLin.subLe_fL_val _ m p y))))
    (fun m p x => Subtype.ext (((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).trans
      (congrArg _ (PtLin.subLe_fL_val _ m p x))).trans ((rCech_fL k _ m p _).trans
        ((mem_CFCech_succ k L.W m p (upCech x.1)).1 x.2).2)))
    (fun m p x hx0 => ⟨⟨x.1, (mem_CFCech_succ k L.W m p (upCech x.1)).2 ⟨x.2,
      (rCech_fL k _ m p _).symm.trans ((PtLin.Hom.restrictSub_fL_val _ _ _ _ m p _).symm.trans
        (congrArg Subtype.val hx0))⟩⟩, Subtype.ext (PtLin.subLe_fL_val _ m p _)⟩)
    (crossRhoCech_surjective k L) hW

lemma fpMap_pairS (L : LiftOv q e₀) :
    FPmap (q := q) (FPsnd L.W.p) rfl ≫ pairS L = pairS L.fp :=
  FP_hom_ext rfl rfl

/-- `g₁ ∘ ρ_1 = g₁`. -/
lemma crossRhoCech_g1 (L : LiftOv q e₀) :
    (crossRhoCech (R := R) 1 L).φ ≫ (g1Cech (R := R) P L).φ = (g1Cech (R := R) P L.fp).φ := by
  refine PtLin.Hom.φ_eq ((crossRhoCech (R := R) 1 L).comp (g1Cech P L)) _ ?_
  intro n p x
  change (resHom (R := R) (x₀ := (L.W.fp).v₀) (difL P L) (difL_pt P L)).h.fL n p
    ((rCech R 1 L.W.sndHom).h.fL n p x.1) =
    (resHom (R := R) (x₀ := (L.fp.W.fp).v₀) (difL P L.fp) (difL_pt P L.fp)).h.fL n p x.1
  have e : FPmap (q := q) (FPsnd L.W.p) rfl ≫ difL P L = difL P L.fp := by
    rw [difL, difL, ← Category.assoc, fpMap_pairS]
    rfl
  exact (resHom_comp_fL _ _ _ _ n p x.1).trans (resHom_fL_congr _ _ e n p x.1)

include P in
/-- **The Čech cross effects `U_k W`, `k ≥ 2`, have contractible totalization.** -/
theorem contr_tot_cfCech (k : ℕ) (hk : 2 ≤ k) : ∀ (L : LiftOv q e₀),
    Contr (Tot.obj (PtLin.sub (CFCech R k L.W)).Z) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro L
    refine contr_cfCech_succ_of_weq 1 L ?_
    have h1 := isWeakEquivalence_of_rlp_I _ (rlp_I_tot_g1Cech (R := R) P L)
    have h2 := isWeakEquivalence_of_rlp_I _ (rlp_I_tot_g1Cech (R := R) P L.fp)
    have h2' : SSetW.IsWeakEquivalence (Tot.map (crossRhoCech (R := R) 1 L).φ ≫
        Tot.map (g1Cech (R := R) P L).φ) := by
      rw [← Functor.map_comp, crossRhoCech_g1]
      exact h2
    exact SSetW.IsWeakEquivalence.of_comp_left h1 h2'
  | succ k hk ih =>
    intro L
    refine contr_cfCech_succ_of_weq k L ?_
    have h1 := isWeakEquivalence_of_contr (ih L)
    have h2 : SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from
        (Tot.obj (PtLin.sub (CFCech R k L.W.fp)).Z)) := isWeakEquivalence_of_contr (ih L.fp)
    have : Tot.map (crossRhoCech (R := R) k L).φ ≫ stdSimplex.isTerminalObj₀.from _ =
        stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← this] at h2
    exact SSetW.IsWeakEquivalence.of_comp_left h1 h2

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
