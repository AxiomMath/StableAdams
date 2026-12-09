module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.BoundedTorsion
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Additivity
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduction mod `p` of a simplicial module, and powers on homotopy groups

For a simplicial `S`-module `G` and `p : ℕ`:

* `quotP p G = G / pG` and the reduction `qP p G : G ⟶ quotP p G` (degreewise surjective,
  `qP_surjective`), a `p`-torsion module (`quotP_torsion`);
* `toKerP p G : G ⟶ ker (qP p G)`, `x ↦ p x`, an isomorphism when `G` is degreewise
  `p`-torsion-free (`isIso_toKer`), with `toKerP ≫ kerι = p • 𝟙` (`toKer_kerι`);
* `mapπ_Umap_nsmul`: on `π_{j+1}(U G)`, `U (n • f)` acts as `n`-th power of `U f`;
* **`mapπ_completion_nsmul`**: on `π_{j+1}(F_R (U G))`, `F_R(U (n • f))_* = (F_R(U f)_*)^n`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

/-! ### Reduction mod `p` -/

section Quot

variable (p : ℕ) {S : Type u} [CommRing S] (G : SimplicialObject (ModuleCat.{u} S))

lemma pSub_le_comap {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    pSub p G m ≤ (pSub p G n).comap (G.map θ).hom := fun x hx => pSub_stable p G θ x hx

/-- **`G / pG`.** -/
def quotP : SimplicialObject (ModuleCat.{u} S) where
  obj n := ModuleCat.of S (G.obj n ⧸ pSub p G n)
  map θ := ModuleCat.ofHom (Submodule.mapQ _ _ (G.map θ).hom (pSub_le_comap p G θ))
  map_id n := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    change Submodule.Quotient.mk ((G.map (𝟙 n)).hom x) = Submodule.Quotient.mk x
    rw [G.map_id]; rfl))
  map_comp θ θ' := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    change Submodule.Quotient.mk ((G.map (θ ≫ θ')).hom x) =
      Submodule.Quotient.mk ((G.map θ').hom ((G.map θ).hom x))
    rw [G.map_comp]; rfl))

/-- The reduction `G ⟶ G / pG`. -/
def qP : G ⟶ quotP p G where
  app n := ModuleCat.ofHom (pSub p G n).mkQ
  naturality _ _ _ := rfl

lemma qP_app (n : SimplexCategoryᵒᵖ) (x : G.obj n) :
    ((qP p G).app n).hom x = Submodule.Quotient.mk x := rfl

lemma qP_surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective ((qP p G).app n).hom :=
  Submodule.Quotient.mk_surjective _

lemma quotP_torsion (n : SimplexCategoryᵒᵖ) (x : (quotP p G).obj n) : p • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (p • y) = (0 : G.obj n ⧸ pSub p G n)
  rw [Submodule.Quotient.mk_eq_zero, mem_pSub]
  exact ⟨y, rfl⟩

lemma mem_ker_qP {n : SimplexCategoryᵒᵖ} (x : G.obj n) :
    x ∈ LinearMap.ker ((qP p G).app n).hom ↔ ∃ y, p • y = x := by
  rw [LinearMap.mem_ker, qP_app]
  change (Submodule.Quotient.mk x : G.obj n ⧸ pSub p G n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_pSub]

lemma nsmul_id_app (n : SimplexCategoryᵒᵖ) (x : G.obj n) : ((p • 𝟙 G).app n).hom x = p • x := by
  simp

/-- **Multiplication by `p` onto the kernel of the reduction.** -/
def toKerP : G ⟶ kerObj (qP p G) :=
  kerLift (qP p G) (p • 𝟙 G) fun n x => by
    rw [← LinearMap.mem_ker, mem_ker_qP]
    exact ⟨x, (nsmul_id_app p G n x).symm⟩

lemma toKer_app (n : SimplexCategoryᵒᵖ) (x : G.obj n) :
    (((toKerP p G).app n).hom x).1 = p • x :=
  nsmul_id_app p G n x

lemma toKer_kerι : toKerP p G ≫ kerι (qP p G) = p • 𝟙 G := by
  ext n x
  exact toKer_app p G n x

/-- **For `p`-torsion-free `G`, `toKerP` is an isomorphism.** -/
lemma isIso_toKer (htf : ∀ n (x : G.obj n), p • x = 0 → x = 0) : IsIso (toKerP p G) := by
  have : ∀ n, IsIso ((toKerP p G).app n) := fun n => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have h := congrArg Subtype.val hxy
      change (((toKerP p G).app n).hom x).1 = (((toKerP p G).app n).hom y).1 at h
      rw [toKer_app, toKer_app] at h
      exact sub_eq_zero.1 (htf n _ (by rw [smul_sub, h, sub_self]))
    · obtain ⟨y, hy⟩ := (mem_ker_qP p G z.1).1 z.2
      exact ⟨y, Subtype.ext ((toKer_app p G n y).trans hy)⟩
  exact NatIso.isIso_of_isIso_app _

end Quot

local notation "UU" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Powers on homotopy groups -/

section Powers

variable {S : Type u} [CommRing S]

lemma Umap_zero (G H : SimplicialObject (ModuleCat.{u} S)) :
    Umap (0 : G ⟶ H) = SSet.const (zeroV H) := by
  ext n x
  change (0 : G.obj n →ₗ[S] H.obj n) x = _
  rw [LinearMap.zero_apply]
  exact (const_zeroV_app _ _).symm

lemma mapπ_const_eq_one {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (y : Y _⦋0⦌) {x : X _⦋0⦌}
    (n : ℕ) (h : (SSet.const y : X ⟶ Y).app _ x = y) (a : KanCx.π X (n + 1) x) :
    KanCx.mapπ (SSet.const y) h a = 1 := by
  obtain ⟨σ, rfl⟩ := KanCx.π.mk_surjective a
  rw [KanCx.mapπ_mk, KanCx.π.one_def]
  congr 1

/-- The `H`-structure of `UU H` itself. -/
def hstrU (H : SimplicialObject (ModuleCat.{u} S)) (n : ℕ) :
    letI := kanComplex_tensor (UU H) (UU H)
    HStr (UU H) (UU H ⊗ UU H) (zeroV H) (zeroPair H) n :=
  letI := kanComplex_tensor (UU H) (UU H)
  { c := 𝟙 _
    hc := rfl
    c_bij := ⟨fun a b h => by rwa [KanCx.mapπ_id, KanCx.mapπ_id] at h,
      fun a => ⟨a, KanCx.mapπ_id a⟩⟩
    μ := addUH H
    hμ := addU_zero2 H
    i₁ := lift (𝟙 _) (SSet.const (zeroV H))
    i₂ := lift (SSet.const (zeroV H)) (𝟙 _)
    hi₁ := Prod.ext rfl (const_zeroV_zeroV H)
    hi₂ := Prod.ext (const_zeroV_zeroV H) rfl
    z₁ := SSet.const (zeroV H)
    z₂ := SSet.const (zeroV H)
    hz₁ := const_zeroV_zeroV H
    hz₂ := const_zeroV_zeroV H
    z₁_triv := fun a => mapπ_const_eq_one _ n _ a
    z₂_triv := fun a => mapπ_const_eq_one _ n _ a
    c_i₁ := Category.comp_id _
    c_i₂ := Category.comp_id _
    μ_i₁ := by rw [comp_addH, lift_fst, lift_snd, addH_const_zero]
    μ_i₂ := by rw [comp_addH, lift_fst, lift_snd, addH_const_zero_left] }

/-- **`U (f + g)_* = U f_* · U g_*`** on `π_{n+1}(UU G)`. -/
lemma mapπ_Umap_add {G H : SimplicialObject (ModuleCat.{u} S)} (f g : G ⟶ H) (n : ℕ)
    (a : KanCx.π (UU G) (n + 1) (zeroV G)) :
    KanCx.mapπ (Umap (f + g)) (Umap_zeroV _) a =
      KanCx.mapπ (Umap f) (Umap_zeroV _) a * KanCx.mapπ (Umap g) (Umap_zeroV _) a := by
  let _ := kanComplex_tensor (UU H) (UU H)
  have hw0 : (lift (Umap f) (Umap g)).app _ (zeroV G) = zeroPair H :=
    Prod.ext (Umap_zeroV f) (Umap_zeroV g)
  have e2 : Umap (f + g) = lift (Umap f) (Umap g) ≫ addUH H := Umap_add f g
  have hw : piProdEquiv n (zeroV H) (zeroV H) (KanCx.mapπ (hstrU H n).c (hstrU H n).hc
      (KanCx.mapπ (lift (Umap f) (Umap g)) hw0 a)) =
      (KanCx.mapπ (Umap f) (Umap_zeroV _) a, KanCx.mapπ (Umap g) (Umap_zeroV _) a) := by
    rw [piProdEquiv_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · refine (congrArg (KanCx.mapπ _ _) (KanCx.mapπ_comp _ _ _ _ a)).trans
        ((KanCx.mapπ_comp _ _ _ _ a).trans (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a))
      change (lift (Umap f) (Umap g) ≫ 𝟙 _) ≫ fst _ _ = _
      rw [Category.comp_id, lift_fst]
    · refine (congrArg (KanCx.mapπ _ _) (KanCx.mapπ_comp _ _ _ _ a)).trans
        ((KanCx.mapπ_comp _ _ _ _ a).trans (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr ?_ _ _ a))
      change (lift (Umap f) (Umap g) ≫ 𝟙 _) ≫ snd _ _ = _
      rw [Category.comp_id, lift_snd]
  have hg : (lift (Umap f) (Umap g) ≫ addUH H).app _ (zeroV G) = zeroV H := by
    rw [← e2]
    exact Umap_zeroV _
  calc KanCx.mapπ (Umap (f + g)) (Umap_zeroV _) a
      = KanCx.mapπ (hstrU H n).μ (hstrU H n).hμ (KanCx.mapπ (lift (Umap f) (Umap g)) hw0 a) :=
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr e2 _ hg a).trans
          (KanCx.mapπ_comp _ _ hw0 (hstrU H n).hμ a).symm
    _ = (hstrU H n).mulOp _ := ((hstrU H n).mulOp_apply_of _ _ _ hw).symm
    _ = _ := (hstrU H n).mulOp_eq_mul _ _

/-- **`U (m • f)_* = (U f_*)^m`.** -/
lemma mapπ_Umap_nsmul {G H : SimplicialObject (ModuleCat.{u} S)} (f : G ⟶ H) (n m : ℕ)
    (a : KanCx.π (UU G) (n + 1) (zeroV G)) :
    KanCx.mapπ (Umap (m • f)) (Umap_zeroV _) a = (KanCx.mapπ (Umap f) (Umap_zeroV _) a) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (by rw [zero_smul, Umap_zero]) _
      (const_zeroV_app _ _) a).trans (mapπ_const_eq_one _ n _ a)
  | succ m ih =>
    rw [pow_succ, ← ih, ← mapπ_Umap_add]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (by rw [succ_nsmul]) _ _ a

variable (R : Type u) [CommRing R] [Nontrivial R]

/-- **`F_R(U (m • f))_* = (F_R(U f)_*)^m`.** -/
theorem mapπ_completion_nsmul {G H : SimplicialObject (ModuleCat.{u} S)} (f : G ⟶ H) (n m : ℕ)
    (a : letI := kan_C_U R G
      KanCx.π ((affineCompletion R).obj (UU G)) (n + 1) (vZ R G)) :
    letI := kan_C_U R G
    letI := kan_C_U R H
    KanCx.mapπ ((affineCompletion R).map (Umap (m • f))) (completion_Umap_vZ R _) a =
      (KanCx.mapπ ((affineCompletion R).map (Umap f)) (completion_Umap_vZ R _) a) ^ m := by
  let _ := kan_C_U R G
  let _ := kan_C_U R H
  induction m with
  | zero =>
    rw [pow_zero]
    refine (StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (by rw [zero_smul, Umap_zero]) _
      (by rw [← Umap_zero]; exact completion_Umap_vZ R _) a).trans
      (mapπ_completion_const R (zeroV H) n _ a)
  | succ m ih =>
    rw [pow_succ, ← ih, ← mapπ_completion_add]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (by rw [succ_nsmul]) _ _ a

end Powers

end StableAdams.ArithmeticFractureSquare.ModP
