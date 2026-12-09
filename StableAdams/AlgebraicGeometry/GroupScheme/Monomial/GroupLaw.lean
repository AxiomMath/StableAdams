module

public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.Basic
public import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The group law of `N_n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {n : ℕ}

lemma torEquiv_comp_symm {T T' : Over B} (f : T' ⟶ T) (v : Fin n → Γ(T.left, ⊤)ˣ) :
    torEquiv T' (f ≫ (torEquiv T).symm v) = fun j => Units.map f.left.appTop.hom.toMonoidHom (v j) := by
  rw [torEquiv_comp, Equiv.apply_symm_apply]

/-- Torus multiplication twisted by `τ`: `(t, u) ↦ (t_{τ j} u_j)_j`. -/
noncomputable def torMul (τ : Equiv.Perm (Fin n)) : TorOver B n ⊗ TorOver B n ⟶ TorOver B n :=
  (torEquiv _).symm fun j => torEquiv _ (fst _ _) (τ j) * torEquiv _ (snd _ _) j

/-- Torus inversion twisted by `σ`: `t ↦ (t_{σ⁻¹ j}⁻¹)_j`. -/
noncomputable def torInv (σ : Equiv.Perm (Fin n)) : TorOver B n ⟶ TorOver B n :=
  (torEquiv _).symm fun j => (torEquiv _ (𝟙 _) (σ⁻¹ j))⁻¹

/-- The unit point of the torus. -/
noncomputable def torOne : 𝟙_ (Over B) ⟶ TorOver B n := (torEquiv _).symm fun _ => 1

lemma torMul_points {T : Over B} (τ : Equiv.Perm (Fin n)) (a b : T ⟶ TorOver B n) :
    torEquiv T (lift a b ≫ torMul τ) = fun j => torEquiv T a (τ j) * torEquiv T b j := by
  rw [torMul, torEquiv_comp_symm]
  funext j
  rw [map_mul]
  have ha := congrFun (torEquiv_comp (lift a b) (fst (TorOver B n) (TorOver B n))) (τ j)
  have hb := congrFun (torEquiv_comp (lift a b) (snd (TorOver B n) (TorOver B n))) j
  rw [lift_fst] at ha
  rw [lift_snd] at hb
  rw [← ha, ← hb]

lemma torOne_points {T : Over B} : torEquiv T (toUnit T ≫ torOne (n := n)) = fun _ => 1 := by
  rw [torOne, torEquiv_comp_symm]
  funext j
  exact map_one _

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {n : ℕ}

/-- The decomposition `∐_{(σ, τ)} T_n ×_B T_n ≅ N_n ×_B N_n`. -/
noncomputable def NDec : (∐ fun _ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    (TorOver B n ⊗ TorOver B n).left) ⟶ (NOver B n ⊗ NOver B n).left :=
  Sigma.desc fun p => (NιOver p.1 ⊗ₘ NιOver p.2).left

instance : IsIso (NDec (B := B) (n := n)) :=
  FinitaryPreExtensive.isIso_sigmaDesc_map (fun _ : Equiv.Perm (Fin n) => torStr B n)
    (fun _ : Equiv.Perm (Fin n) => torStr B n)

/-- The multiplication `N_n ×_B N_n ⟶ N_n`, on the `(σ, τ)` piece `(t, u) ↦ (σ τ, t ∘ τ · u)`. -/
noncomputable def NMulLeft : (NOver B n ⊗ NOver B n).left ⟶ (NOver B n).left :=
  inv NDec ≫ Sigma.desc fun p => (torMul p.2 ≫ NιOver (p.1 * p.2)).left

lemma ι_NDec (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    Sigma.ι _ p ≫ NDec = (NιOver (B := B) p.1 ⊗ₘ NιOver p.2).left :=
  Sigma.ι_desc _ _

lemma tensor_NMulLeft (σ τ : Equiv.Perm (Fin n)) :
    (NιOver (B := B) σ ⊗ₘ NιOver τ).left ≫ NMulLeft = (torMul τ ≫ NιOver (σ * τ)).left := by
  rw [← ι_NDec (σ, τ), NMulLeft, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]

/-- `N_n`-multiplication as a morphism over `B`. -/
noncomputable def NMul : NOver B n ⊗ NOver B n ⟶ NOver B n :=
  Over.homMk NMulLeft (by
    rw [← cancel_epi NDec]
    apply Sigma.hom_ext
    rintro ⟨σ, τ⟩
    rw [← Category.assoc, ← Category.assoc, ι_NDec, tensor_NMulLeft]
    rw [Over.w (torMul τ ≫ NιOver (σ * τ)), ← Category.assoc, ι_NDec,
      Over.w (NιOver σ ⊗ₘ NιOver τ)])

lemma tensor_NMul (σ τ : Equiv.Perm (Fin n)) :
    (NιOver (B := B) σ ⊗ₘ NιOver τ) ≫ NMul = torMul τ ≫ NιOver (σ * τ) := by
  ext1
  exact tensor_NMulLeft σ τ

/-- The monomial morphism is multiplicative: `μ_N ≫ ι = (ι ⊗ ι) ≫ μ_G`. -/
lemma NMul_monoInc : NMul ≫ monoInc = (monoInc ⊗ₘ monoInc) ≫ (μ : GLn B n ⊗ GLn B n ⟶ _) := by
  ext1
  rw [← cancel_epi NDec]
  apply Sigma.hom_ext
  rintro ⟨σ, τ⟩
  rw [← Category.assoc, ι_NDec, ← Over.comp_left, ← Category.assoc (Sigma.ι _ (σ, τ)) NDec,
    ι_NDec, ← Over.comp_left]
  congr 1
  rw [← Category.assoc, tensor_NMul, Category.assoc, NιOver_monoInc, ← Category.assoc,
    tensorHom_comp_tensorHom, NιOver_monoInc, NιOver_monoInc]
  apply (glEquiv _).injective
  rw [monoComp_points, ← lift_fst_comp_snd_comp, glEquiv_mul, monoComp_points, monoComp_points,
    monoGL_mul, torMul, Equiv.apply_symm_apply]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {n : ℕ}

lemma glEquiv_inv {T : Over B} (f : T ⟶ GLn B n) : glEquiv T (f ≫ ι) = (glEquiv T f)⁻¹ := by
  have hι : (ι : GLn B n ⟶ GLn B n) = (glEquiv _).symm (glEquiv _ (𝟙 _))⁻¹ := rfl
  rw [hι, glEquiv_comp, Equiv.apply_symm_apply, map_inv, ← glEquiv_comp, Category.comp_id]

lemma monoGL_inv {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) (t : Fin n → Rˣ) :
    (monoGL σ t)⁻¹ = monoGL σ⁻¹ (fun j => (t (σ⁻¹ j))⁻¹) :=
  Units.ext rfl

/-- `N_n`-inversion, on the `σ` piece `t ↦ (σ⁻¹, (t_{σ⁻¹ j}⁻¹)_j)`. -/
noncomputable def NInv : NOver B n ⟶ NOver B n :=
  Over.homMk (Sigma.desc fun σ => (torInv σ ≫ NιOver σ⁻¹).left) (by
    apply Sigma.hom_ext
    intro σ
    rw [← Category.assoc, Sigma.ι_desc]
    change _ = Sigma.ι _ σ ≫ NStr B n
    rw [NStr, Sigma.ι_desc]
    exact Over.w (torInv σ ≫ NιOver σ⁻¹))

lemma NιOver_NInv (σ : Equiv.Perm (Fin n)) :
    NιOver (B := B) σ ≫ NInv = torInv σ ≫ NιOver σ⁻¹ := by
  ext1
  exact Sigma.ι_desc _ _

lemma NInv_monoInc : NInv ≫ monoInc = monoInc ≫ (ι : GLn B n ⟶ GLn B n) := by
  ext1
  apply Sigma.hom_ext
  intro σ
  change (NιOver σ).left ≫ _ = (NιOver σ).left ≫ _
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  rw [← Category.assoc, NιOver_NInv, Category.assoc, NιOver_monoInc, ← Category.assoc,
    NιOver_monoInc]
  apply (glEquiv _).injective
  have h1 : glEquiv _ (monoComp (B := B) σ) = monoGL σ (torEquiv _ (𝟙 _)) := by
    rw [monoComp, Equiv.apply_symm_apply]
  rw [monoComp_points, glEquiv_inv, h1, monoGL_inv, torInv, Equiv.apply_symm_apply]

/-- The unit of `N_n`: `(1, (1)_j)`. -/
noncomputable def NOne : 𝟙_ (Over B) ⟶ NOver B n := torOne ≫ NιOver 1

lemma NOne_monoInc : NOne ≫ monoInc = (η : 𝟙_ (Over B) ⟶ GLn B n) := by
  rw [NOne, Category.assoc, NιOver_monoInc]
  apply (glEquiv _).injective
  have hη : (η : 𝟙_ (Over B) ⟶ GLn B n) = (glEquiv _).symm 1 := rfl
  rw [monoComp_points, hη, Equiv.apply_symm_apply, torOne, Equiv.apply_symm_apply, monoGL_one]

/-- The group structure on `T`-points of `N_n`, transported along `N_n ↪ G_n`. -/
@[instance_reducible]
noncomputable def NHomGroup (T : Over B) : Group (T ⟶ NOver B n) :=
  letI : Mul (T ⟶ NOver B n) := ⟨fun a b => lift a b ≫ NMul⟩
  letI : One (T ⟶ NOver B n) := ⟨toUnit T ≫ NOne⟩
  letI : Inv (T ⟶ NOver B n) := ⟨fun a => a ≫ NInv⟩
  have hmul : ∀ a b : T ⟶ NOver B n, (a * b) ≫ monoInc = (a ≫ monoInc) * (b ≫ monoInc) :=
    fun a b => by
      change (lift a b ≫ NMul) ≫ monoInc = lift (a ≫ monoInc) (b ≫ monoInc) ≫ μ
      rw [Category.assoc, NMul_monoInc, ← Category.assoc, lift_map]
  have hone : (1 : T ⟶ NOver B n) ≫ monoInc = 1 := by
    change (toUnit T ≫ NOne) ≫ monoInc = toUnit T ≫ η
    rw [Category.assoc, NOne_monoInc]
  have hinv : ∀ a : T ⟶ NOver B n, a⁻¹ ≫ monoInc = (a ≫ monoInc)⁻¹ := fun a => by
    change (a ≫ NInv) ≫ monoInc = (a ≫ monoInc) ≫ ι
    rw [Category.assoc, NInv_monoInc, Category.assoc]
  Group.ofLeftAxioms
    (fun a b c => (cancel_mono monoInc).mp (by rw [hmul, hmul, hmul, hmul, _root_.mul_assoc]))
    (fun a => (cancel_mono monoInc).mp (by rw [hmul, hone, _root_.one_mul]))
    (fun a => (cancel_mono monoInc).mp (by rw [hmul, hinv, _root_.inv_mul_cancel, hone]))

/-- The functor of points of `N_n`, valued in groups. -/
noncomputable def NFunctor : (Over B)ᵒᵖ ⥤ GrpCat.{0} where
  obj T := @GrpCat.of (T.unop ⟶ NOver B n) (NHomGroup T.unop)
  map {T T'} f :=
    letI := NHomGroup (n := n) T.unop
    letI := NHomGroup (n := n) T'.unop
    GrpCat.ofHom
    { toFun := fun a => f.unop ≫ a
      map_one' := by
        change f.unop ≫ toUnit T.unop ≫ NOne = toUnit T'.unop ≫ NOne
        rw [← Category.assoc, comp_toUnit]
      map_mul' := fun a b => by
        change f.unop ≫ lift a b ≫ NMul = lift (f.unop ≫ a) (f.unop ≫ b) ≫ NMul
        rw [← Category.assoc, comp_lift] }
  map_id T := by
    let _ := NHomGroup (n := n) T.unop
    exact GrpCat.hom_ext (MonoidHom.ext fun a => Category.id_comp a)
  map_comp {T T' T''} f g := by
    let _ := NHomGroup (n := n) T.unop
    let _ := NHomGroup (n := n) T''.unop
    exact GrpCat.hom_ext (MonoidHom.ext fun a => Category.assoc _ _ a)

/-- `N_n` represents its functor of points. -/
noncomputable def NRepresentableBy : (NFunctor (B := B) (n := n) ⋙ forget _).RepresentableBy
    (NOver B n) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := by rfl

/-- `N_n = ∐_σ` (torus) is a group object over
`B` with the displayed multiplication, unit and inverse. -/
noncomputable instance NGrpObj : GrpObj (NOver B n) :=
  GrpObj.ofRepresentableBy _ NFunctor NRepresentableBy

lemma NGrpObj_mul : (μ : NOver B n ⊗ NOver B n ⟶ NOver B n) = NMul := by
  change lift (fst _ _) (snd _ _) ≫ NMul = NMul
  rw [lift_fst_snd, Category.id_comp]

lemma NGrpObj_one : (η : 𝟙_ (Over B) ⟶ NOver B n) = NOne := by
  change toUnit _ ≫ NOne = NOne
  rw [toUnit_unit, Category.id_comp]

/-- `N_n ⟶ G_n` is an injective group morphism. -/
instance : IsMonHom (monoInc (B := B) (n := n)) where
  one_hom := by rw [NGrpObj_one, NOne_monoInc]
  mul_hom := by rw [NGrpObj_mul, NMul_monoInc]

end StableAdams.AlgebraicPermutativeCategories
