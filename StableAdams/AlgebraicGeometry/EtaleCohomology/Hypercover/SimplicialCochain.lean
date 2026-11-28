module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.CochainTransport
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The project's simplicial cohomology `ConstCoh.H` as cochains on simplices

Let `k` be a field and `S` a simplicial set. `ConstCoh.H k S n` is the cohomology of
`Hom_k(C_*(S; k), k)` for Mathlib's simplicial chain complex, whose terms are coproducts
`∐_{S_m} k`.

* `cochainFunEquiv S m : Cochain (C_m) ≃+ (S_m → k)`: evaluation on the generators;
* `simpD S m`: the differential `∑ (-1)^i (· ∘ δ_i)` on functions;
* `cochainFunEquiv_pull`: the pulled-back chain differential becomes `simpD`;
* **`concHEquivConstCoh`**: `Hⁿ(S_• → k) ≃+ ConstCoh.H k S n`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial AlgebraicTopology StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable (k : Type u) [Field k] (S : SSet.{u})

/-- The simplicial chain complex `C_*(S; k)`. -/
abbrev simpC : ChainComplex (ModuleCat.{u} k) ℕ := S.chainComplex (ModuleCat.of k k)

/-- The generator `[s] ∈ C_m`. -/
abbrev genS {m : ℕ} (s : S _⦋m⦌) : (simpC k S).X m :=
  (Sigma.ι (fun _ : S _⦋m⦌ => ModuleCat.of k k) s).hom 1

/-- **Cochains are functions on simplices.** -/
def cochainFunEquiv (m : ℕ) : Cochain (k := k) ((simpC k S).X m) ≃+ (S _⦋m⦌ → k) where
  toFun φ s := Cochain.toLin φ (genS k S s)
  invFun f := Cochain.toLin.symm
    (Sigma.desc fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton k k (f s))).hom
  left_inv φ := by
    apply Cochain.toLin.injective
    rw [LinearEquiv.apply_symm_apply]
    have : (Sigma.desc fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton k k
        (Cochain.toLin φ (genS k S s))) : (simpC k S).X m ⟶ ModuleCat.of k k) =
        ModuleCat.ofHom (Cochain.toLin φ) := by
      refine Sigma.hom_ext _ _ fun s => ?_
      rw [Sigma.ι_desc]
      apply ModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      simp [genS]
    rw [this]
    rfl
  right_inv f := by
    funext s
    change ((Sigma.desc fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton k k (f s))) :
      (simpC k S).X m ⟶ ModuleCat.of k k).hom ((Sigma.ι (fun _ : S _⦋m⦌ => ModuleCat.of k k) s).hom 1)
        = f s
    rw [← ModuleCat.comp_apply, Sigma.ι_desc]
    simp
  map_add' _ _ := rfl

/-- Precomposition on `k`-valued functions, additively. -/
def precompK {α β : Type u} (f : α → β) : (β → k) →+ (α → k) where
  toFun g := g ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The simplicial cochain differential** `∑ (-1)^i (· ∘ δ_i)` on functions. -/
def simpD (m : ℕ) : (S _⦋m⦌ → k) →+ (S _⦋m + 1⦌ → k) :=
  ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • precompK k (S.δ i)

lemma face_genS (m : ℕ) (i : Fin (m + 2)) (s : S _⦋m + 1⦌) :
    ((((SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of k k))).obj S).δ i).hom
      (genS k S s) = genS k S (S.δ i s) := by
  change (Sigma.ι (fun _ : S _⦋m + 1⦌ => ModuleCat.of k k) s ≫
    Sigma.map' (g := fun _ : S _⦋m + 1⦌ => ModuleCat.of k k)
      (f := fun _ : S _⦋m⦌ => ModuleCat.of k k) (S.δ i) fun _ => 𝟙 _).hom 1 = _
  rw [Sigma.ι_comp_map', Category.id_comp]

/-- **The pulled-back differential is the simplicial cochain differential.** -/
lemma cochainFunEquiv_pull (m : ℕ) (φ : Cochain (k := k) ((simpC k S).X m)) :
    cochainFunEquiv k S (m + 1) (pull (dIn (simpC k S) m) φ) =
      simpD k S m (cochainFunEquiv k S m φ) := by
  funext s
  change Cochain.toLin φ (((AlternatingFaceMapComplex.obj (((SimplicialObject.whiskering _ _).obj
    (sigmaConst.obj (ModuleCat.of k k))).obj S)).d (m + 1) m).hom (genS k S s)) = _
  rw [AlternatingFaceMapComplex.obj_d_eq, ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  simp only [simpD, AddMonoidHom.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, face_genS]
  rfl

variable {k}

/-- Transport of cochain cohomology to `Hdual`. -/
def concHEquivHdual (C : ChainComplex (ModuleCat.{u} k) ℕ) {A : ℕ → Type u}
    [∀ m, AddCommGroup (A m)] (d : ∀ m, A m →+ A (m + 1))
    (e : ∀ m, Cochain (k := k) (C.X m) ≃+ A m)
    (he : ∀ m φ, e (m + 1) (pull (dIn C m) φ) = d m (e m φ)) :
    (n : ℕ) → Resolution.concH A d n ≃+ Hdual C n := by
  have hcoc : ∀ m, ((coc C m).toAddSubgroup).map (e m).toAddMonoidHom = (d m).ker := by
    intro m
    ext a
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, AddEquiv.coe_toAddMonoidHom,
      Submodule.mem_toAddSubgroup, LinearMap.mem_ker]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [← he, hφ, map_zero]
    · intro ha
      refine ⟨(e m).symm a, ?_, by simp⟩
      apply (e (m + 1)).injective
      rw [he, AddEquiv.apply_symm_apply, ha, map_zero]
  let ec : ∀ m, (coc C m).toAddSubgroup ≃+ (d m).ker := fun m =>
    ((e m).addSubgroupMap _).trans (AddEquiv.addSubgroupCongr (hcoc m))
  intro n
  cases n with
  | zero =>
    refine (ec 0).symm.trans ?_
    refine (QuotientAddGroup.quotientBot.symm).trans ?_
    refine QuotientAddGroup.quotientAddEquivOfEq ?_
    ext ⟨φ, hφ⟩
    simp only [AddSubgroup.mem_bot, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
      LinearMap.mem_range]
    constructor
    · rintro h
      cases h
      exact ⟨0, map_zero _⟩
    · rintro ⟨ψ, hψ⟩
      have hz : dOut C 0 = 0 := by
        change (C.d 0 (0 - 1)).hom = 0
        rw [C.shape 0 (0 - 1) (by simp)]
        rfl
      apply Subtype.ext
      have h2 : pull (dOut C 0) ψ = 0 := by
        rw [hz]
        exact LinearMap.comp_zero _
      exact hψ.symm.trans h2
  | succ n =>
    refine QuotientAddGroup.congr _ _ (ec (n + 1)).symm ?_
    ext ⟨φ, hφ⟩
    change ⟨φ, hφ⟩ ∈ AddSubgroup.map (ec (n + 1)).symm.toAddMonoidHom _ ↔
      φ ∈ LinearMap.range (pull (dIn C n))
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_symm, AddSubgroup.mem_addSubgroupOf]
    change e (n + 1) φ ∈ (d n).range ↔ _
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨(e n).symm b, ?_⟩
      apply (e (n + 1)).injective
      rw [he, AddEquiv.apply_symm_apply, hb]
    · rintro ⟨ψ, rfl⟩
      exact ⟨e n ψ, (he n ψ).symm⟩

variable (k)

/-- **`Hⁿ(S_• → k) ≃+ ConstCoh.H k S n`.** -/
def concHEquivConstCoh (n : ℕ) :
    Resolution.concH (fun m => S _⦋m⦌ → k) (simpD k S) n ≃+ ConstCoh.H k S n :=
  concHEquivHdual (simpC k S) (simpD k S) (cochainFunEquiv k S) (cochainFunEquiv_pull k S) n

end SheafCech

end StableAdams.EtaleHomotopyType
