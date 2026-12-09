module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.FixedGradingModel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.MayMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps over a change of base on the full and rigid diagonal action nerves

For a map `β : P' ⟶ P` over `b : B' ⟶ B`:

* `bcCoord β I S s T'`: the induced coordinate functor from the action on `T'`-points of `O'_{I,S}` to the
  action on `(Over.map b) T'`-points of `O_{I,S}` (objects `(Over.map b) x ≫ OISbc`, labels `(Over.map b) g ≫ KIbc`);
* `nerveBC`: the induced maps `(Over.map b)(O' × K'^r) ⟶ O × K^r`, commuting with every nerve operator
  (`nerveBC_nerveMap`) and with the simplicial operators of the model (`nerveBC_whisker`);
* `diagBC β I S s : (Over.map b)((Δ∘N𝒜'_I^S)_s) ⟶ (Δ∘N𝒜_I^S)_s`, natural in `s` (`diagBC_natural`);
* `diagBC_coord`: compatibility with every simplicial coordinate functor whose object and label maps are
  compatible with `β`; specialized to the May maps (`diagBC_fd`), the rigid insertions (`diagBC_ins`) and
  retractions (`diagBC_retr`), and the maps induced by functors (`diagBC_hom`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Simplicial

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B B' : Scheme.{0}} {b : B' ⟶ B} {P' : GradedPermCat (Over B')} {P : GradedPermCat (Over B)}
  (β : BCHom b P' P)

/-- The label comparison on `O_{I,S} × K_I`. -/
noncomputable abbrev OIKSbc {n : ℕ} (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (Over.map b).obj (P'.OIS I s S ⊗ P'.KI I) ⟶ P.OIS I s S ⊗ P.KI I :=
  lift ((Over.map b).map (fst _ _) ≫ OISbc β I s S) ((Over.map b).map (snd _ _) ≫ KIbc β I)

lemma map_lift_OIKSbc {n : ℕ} (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) {T' : Over B'}
    (x : T' ⟶ P'.OIS I s S) (g : T' ⟶ P'.KI I) :
    (Over.map b).map (lift x g) ≫ OIKSbc β I s S =
      lift ((Over.map b).map x ≫ OISbc β I s S) ((Over.map b).map g ≫ KIbc β I) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, ← Functor.map_comp_assoc, lift_fst, lift_fst]
  · rw [Category.assoc, lift_snd, ← Functor.map_comp_assoc, lift_snd, lift_snd]

variable {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

/-- The coordinate functor over `b` on points. -/
noncomputable def bcCoord (s : SimplexCategoryᵒᵖ) (T' : Over B') :
    CoordFunctor ((P'.actIS I s S).pts T') ((P.actIS I s S).pts ((Over.map b).obj T')) where
  F x := (Over.map b).map x ≫ OISbc β I s S
  L _ g := (Over.map b).map g ≫ KIbc β I
  tgt x g := OISbc_act β I s S x g
  one _ := one_KIbc β
  mul _ g h := mul_KIbc β g h

lemma bcCoord_op_comp (s : SimplexCategoryᵒᵖ) {r : ℕ} {T' T'' : Over B'} (f : T'' ⟶ T')
    (p : (T' ⟶ P'.OIS I s S) × (Fin r → (T' ⟶ P'.KI I))) :
    (bcCoord β I S s T'').op (f ≫ p.1, fun k => f ≫ p.2 k) =
      ((Over.map b).map f ≫ ((bcCoord β I S s T').op p).1,
        fun k => (Over.map b).map f ≫ ((bcCoord β I S s T').op p).2 k) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · show (Over.map b).map (f ≫ p.1) ≫ OISbc β I s S = (Over.map b).map f ≫ (Over.map b).map p.1 ≫ OISbc β I s S
    rw [Functor.map_comp_assoc]
  · show (Over.map b).map (f ≫ p.2 k) ≫ KIbc β I = (Over.map b).map f ≫ (Over.map b).map (p.2 k) ≫ KIbc β I
    rw [Functor.map_comp_assoc]

/-- The nerve map over `b`. -/
noncomputable def nerveBC (s : SimplexCategoryᵒᵖ) (r : ℕ) :
    (Over.map b).obj (nerveObj (P'.OIS I s S) (P'.KI I) r) ⟶ nerveObj (P.OIS I s S) (P.KI I) r :=
  (nervePts _).symm ((bcCoord β I S s _).op (nervePts _ (𝟙 _)))

lemma nervePts_nerveBC (s : SimplexCategoryᵒᵖ) {r : ℕ} {T' : Over B'} (h : T' ⟶ nerveObj (P'.OIS I s S) (P'.KI I) r) :
    nervePts _ ((Over.map b).map h ≫ nerveBC β I S s r) = (bcCoord β I S s T').op (nervePts T' h) := by
  rw [nerveBC, nervePts_comp, Equiv.apply_symm_apply, ← bcCoord_op_comp, ← nervePts_comp, Category.comp_id]

/-- **The nerve maps over `b` commute with the nerve operators.** -/
theorem nerveBC_nerveMap (s : SimplexCategoryᵒᵖ) {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) :
    (Over.map b).map (nerveMap (P'.actIS I s S) α) ≫ nerveBC β I S s q =
      nerveBC β I S s r ≫ nerveMap (P.actIS I s S) α := by
  apply (nervePts _).injective
  rw [nervePts_nerveBC, show nerveMap (P'.actIS I s S) α = 𝟙 _ ≫ nerveMap (P'.actIS I s S) α from
      (Category.id_comp _).symm, nervePts_nerveMap,
    show nerveBC β I S s r ≫ nerveMap (P.actIS I s S) α =
      ((Over.map b).map (𝟙 _) ≫ nerveBC β I S s r) ≫ nerveMap (P.actIS I s S) α by
        rw [CategoryTheory.Functor.map_id, Category.id_comp],
    nervePts_nerveMap, nervePts_nerveBC, CoordFunctor.op_nerveOp]

/-- The nerve maps over `b` commute with the simplicial operators of the model. -/
theorem nerveBC_whisker {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (r : ℕ) :
    (Over.map b).map (P'.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P'.KI I) ≫ nerveBC β I S t r =
      nerveBC β I S s r ≫ (P.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P.KI I) := by
  apply (nervePts _).injective
  rw [nervePts_nerveBC]
  rw [show nerveBC β I S s r ≫ (P.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P.KI I) =
    ((Over.map b).map (𝟙 _) ≫ nerveBC β I S s r) ≫ (P.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P.KI I) by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]]
  rw [nervePts_whiskerRight, nervePts_nerveBC,
    show (P'.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P'.KI I) = 𝟙 _ ≫ (P'.OISmap I S α ▷ ∏ᶜ fun _ : Fin r => P'.KI I) from
      (Category.id_comp _).symm, nervePts_whiskerRight]
  refine Prod.ext ?_ (funext fun k => ?_)
  · show (Over.map b).map ((nervePts _ (𝟙 _)).1 ≫ P'.OISmap I S α) ≫ OISbc β I t S =
      ((Over.map b).map (nervePts _ (𝟙 _)).1 ≫ OISbc β I s S) ≫ P.OISmap I S α
    rw [Functor.map_comp_assoc, OISbc_simp, Category.assoc]
  · rfl

/-- **The diagonal-nerve map over `b`.** -/
noncomputable def diagBC (s : SimplexCategoryᵒᵖ) : (Over.map b).obj ((rigN P' I S).obj s) ⟶ (rigN P I S).obj s :=
  nerveBC β I S s s.unop.len

/-- `diagBC` is natural in the simplicial degree. -/
theorem diagBC_natural {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) :
    (Over.map b).map ((rigN P' I S).map α) ≫ diagBC β I S t = diagBC β I S s ≫ (rigN P I S).map α := by
  show (Over.map b).map ((P'.OISmap I S α ▷ _) ≫ nerveMap (P'.actIS I t S) α.unop) ≫ nerveBC β I S t _ =
    nerveBC β I S s _ ≫ (P.OISmap I S α ▷ _) ≫ nerveMap (P.actIS I t S) α.unop
  rw [Functor.map_comp_assoc, nerveBC_nerveMap, ← Category.assoc, nerveBC_whisker, Category.assoc]

/-! ### Compatibility with coordinate functors -/

variable {m : ℕ} {J : Fin m → ℕ} {R : Finset (Fin m)}

/-- **Coordinate functors compatible with `β` commute with the nerve maps over `b`.** -/
theorem nerveBC_coord {Q' : GradedPermCat (Over B')} {Q : GradedPermCat (Over B)} (β₂ : BCHom b Q' Q)
    (s : SimplexCategoryᵒᵖ) (Φ' : InternalCoordFunctor (P'.actIS I s S) (Q'.actIS J s R))
    (Φ : InternalCoordFunctor (P.actIS I s S) (Q.actIS J s R))
    (hF : (Over.map b).map Φ'.F ≫ OISbc β₂ J s R = OISbc β I s S ≫ Φ.F)
    (hL : (Over.map b).map Φ'.L ≫ KIbc β₂ J = OIKSbc β I s S ≫ Φ.L) (r : ℕ) :
    (Over.map b).map (Φ'.nerveFun r) ≫ nerveBC β₂ J R s r = nerveBC β I S s r ≫ Φ.nerveFun r := by
  apply (nervePts _).injective
  rw [nervePts_nerveBC, show Φ'.nerveFun r = 𝟙 _ ≫ Φ'.nerveFun r from (Category.id_comp _).symm,
    Φ'.nervePts_nerveFun,
    show nerveBC β I S s r ≫ Φ.nerveFun r = ((Over.map b).map (𝟙 _) ≫ nerveBC β I S s r) ≫ Φ.nerveFun r by
      rw [CategoryTheory.Functor.map_id, Category.id_comp],
    Φ.nervePts_nerveFun, nervePts_nerveBC, ← CoordFunctor.op_comp', ← CoordFunctor.op_comp']
  congr 1
  refine CoordFunctor.ext' (funext fun x => ?_) (funext fun x => funext fun g => ?_)
  · show (Over.map b).map (x ≫ Φ'.F) ≫ OISbc β₂ J s R = ((Over.map b).map x ≫ OISbc β I s S) ≫ Φ.F
    rw [Functor.map_comp_assoc, hF, Category.assoc]
  · show (Over.map b).map (lift x g ≫ Φ'.L) ≫ KIbc β₂ J =
      lift ((Over.map b).map x ≫ OISbc β I s S) ((Over.map b).map g ≫ KIbc β I) ≫ Φ.L
    rw [Functor.map_comp_assoc, hL, ← Category.assoc, map_lift_OIKSbc]

/-- **Coordinate functors compatible with `β` commute with the diagonal-nerve maps over `b`.** -/
theorem diagBC_coord {Q' : GradedPermCat (Over B')} {Q : GradedPermCat (Over B)} (β₂ : BCHom b Q' Q)
    (Ψ' : SimplicialCoordFunctor (actSimp P' I S) (actSimp Q' J R))
    (Ψ : SimplicialCoordFunctor (actSimp P I S) (actSimp Q J R))
    (hF : ∀ s, (Over.map b).map (Ψ'.Φ s).F ≫ OISbc β₂ J s R = OISbc β I s S ≫ (Ψ.Φ s).F)
    (hL : ∀ s, (Over.map b).map (Ψ'.Φ s).L ≫ KIbc β₂ J = OIKSbc β I s S ≫ (Ψ.Φ s).L) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map (Ψ'.diagHom.app s) ≫ diagBC β₂ J R s = diagBC β I S s ≫ Ψ.diagHom.app s :=
  nerveBC_coord β I S β₂ s (Ψ'.Φ s) (Ψ.Φ s) (hF s) (hL s) s.unop.len

/-- **The May maps commute with the diagonal-nerve maps over `b`.** -/
theorem diagBC_fd (d : PtMap n m) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map ((fdSimpCoord P' I d).diagHom.app s) ≫ diagBC β (imgGrading I d) Finset.univ s =
      diagBC β I Finset.univ s ≫ (fdSimpCoord P I d).diagHom.app s := by
  refine diagBC_coord β I Finset.univ β _ _ (fun s => Fd_bc β d) (fun s => ?_) s
  show (Over.map b).map (P'.Hd s I d) ≫ KIbc β (imgGrading I d) = OIKbc β ≫ P.Hd s I d
  exact Hd_bc β d

/-- **The rigid insertions commute with the diagonal-nerve maps over `b`.** -/
theorem diagBC_ins (hP' : P'.BasepointFixed) (hP : P.BasepointFixed) (R S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map ((insSimpCoord P' I hP' R S).diagHom.app s) ≫ diagBC β I S s =
      diagBC β I R s ≫ (insSimpCoord P I hP R S).diagHom.app s := by
  refine diagBC_coord β I R β _ _ (fun s => OISbc_ins β (I := I) (s := s) R S) (fun s => ?_) s
  show (Over.map b).map (snd _ _ ≫ 𝟙 _) ≫ KIbc β I = OIKSbc β I s R ≫ snd _ _ ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, lift_snd]

/-- **The rigid retractions commute with the diagonal-nerve maps over `b`.** -/
theorem diagBC_retr {R S : Finset (Fin n)} (h : R ⊆ S) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map ((retrSimpCoord P' I h).diagHom.app s) ≫ diagBC β I R s =
      diagBC β I S s ≫ (retrSimpCoord P I h).diagHom.app s := by
  refine diagBC_coord β I S β _ _ (fun s => OISbc_retr β (I := I) (s := s) h) (fun s => ?_) s
  show (Over.map b).map (snd _ _ ≫ 𝟙 _) ≫ KIbc β I = OIKSbc β I s S ≫ snd _ _ ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, lift_snd]

/-- **Maps induced by functors commute with the diagonal-nerve maps over `b`.** -/
theorem diagBC_hom {Q' : GradedPermCat (Over B')} {Q : GradedPermCat (Over B)} {β₂ : BCHom b Q' Q}
    {F' : GradedPermCat.Hom P' Q'} {F : GradedPermCat.Hom P Q} (hc : β.CommHom β₂ F' F) (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map ((homDiag F' I S).app s) ≫ diagBC β₂ I S s = diagBC β I S s ≫ (homDiag F I S).app s := by
  refine diagBC_coord β I S β₂ _ _ (fun s => OISbc_hom hc I s S) (fun s => ?_) s
  show (Over.map b).map (snd _ _ ≫ KIhom F' I) ≫ KIbc β₂ I = OIKSbc β I s S ≫ snd _ _ ≫ KIhom F I
  rw [Functor.map_comp_assoc, KIbc_hom hc, ← Category.assoc, ← Category.assoc, lift_snd]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
