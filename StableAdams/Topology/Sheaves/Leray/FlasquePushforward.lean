module

public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegree
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushforward of flasque coresolutions and degeneration of the Leray comparison

For a continuous
map `f : X ⟶ Y` and a flasque coresolution `F ⟶ R^•` of an abelian sheaf on `X`, the pushforward `f_* R^•` is a
complex of flasque sheaves on `Y` (Mathlib `pushforward_isFlasque`) with `0 ⟶ f_* F ⟶ f_* R⁰ ⟶ f_* R¹` exact (the
pushforward is a right adjoint). If `f_* R^•` is moreover exact in positive degrees — the vanishing of the higher
direct images `R^{q} f_* F`, `q ≥ 1` — then for every open `V ⊆ Y`,
`Ext^{n+1}(ℤ_V, f_* F) ≃+ Ext^{n+1}(ℤ_{f⁻¹V}, F)` for every `n`: both sides are the cohomology of
`R^•(f⁻¹ V) = (f_* R^•)(V)`.

* `pushF`, `pushCx`, `pushCx_d`, `pushη`, `mono_pushη`, `pushη_d`, `pushη_exact`, `isFlasque_pushCx`;
* `secHPushEquiv`: `Hⁿ((f_* R^•)(V)) ≃+ Hⁿ(R^•(f⁻¹ V))`;
* **`pushExtEquivSucc`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The pushforward of abelian sheaves. -/
abbrev pushF : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} f

instance isRightAdjoint_pushF : (pushF f).IsRightAdjoint := ⟨_, ⟨TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f⟩⟩

variable (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)

/-- **The pushed complex `f_* R^•`.** -/
def pushCx : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun n => (pushF f).obj (R.X n)) (fun n => (pushF f).map (R.d n (n + 1)))
    (fun n => by rw [← Functor.map_comp, HomologicalComplex.d_comp_d, Functor.map_zero])

lemma pushCx_d (n : ℕ) : (pushCx f R).d n (n + 1) = (pushF f).map (R.d n (n + 1)) := by
  simp [pushCx]

variable {R} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (η : F ⟶ R.X 0) (wη : η ≫ R.d 0 1 = 0)

/-- The pushed augmentation. -/
abbrev pushη : (pushF f).obj F ⟶ (pushCx f R).X 0 := (pushF f).map η

include wη in
lemma pushη_d : pushη f η ≫ (pushCx f R).d 0 1 = 0 := by
  rw [pushCx_d]
  change (pushF f).map η ≫ (pushF f).map (R.d 0 1) = 0
  rw [← Functor.map_comp, wη, Functor.map_zero]

lemma mono_pushη (hη : Mono η) : Mono (pushη f η) := Functor.map_mono _ _

lemma pushη_exact (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact) :
    (ShortComplex.mk (pushη f η) ((pushCx f R).d 0 1) (pushη_d f η wη)).Exact := by
  have h := hex₀.map_of_mono_of_preservesKernel (pushF f) hη inferInstance
  convert h using 2 <;> rfl

variable (R) (V : Opens Y)

/-- **Sections of the pushed complex are sections over the preimage.** -/
def secHPushEquiv (n : ℕ) : secH (pushCx f R) V n ≃+ secH R ((Opens.map f).obj V) n :=
  ((secHEquivConcH (pushCx f R) V n).trans
    (concHCongr (A := fun m => (R.X m).obj.obj (op ((Opens.map f).obj V)))
      (d := fun m => (((pushCx f R).d m (m + 1)).hom.app (op V)).hom)
      (d' := fun m => (((R.d m (m + 1)).hom.app (op ((Opens.map f).obj V)))).hom)
      (funext fun m => by rw [pushCx_d]; rfl) n)).trans (secHEquivConcH R ((Opens.map f).obj V) n).symm

variable {R} (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))
  (hexP : ∀ n, (ShortComplex.mk ((pushCx f R).d n (n + 1)) ((pushCx f R).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

include hfl in
lemma isFlasque_pushCx (p : ℕ) : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) ((pushCx f R).X p) :=
  haveI := hfl p
  TopCat.Sheaf.IsFlasque.pushforward_isFlasque (R.X p) f

include hfl hexP in
/-- **Leray degeneration**: if the pushed flasque coresolution stays exact, `Ext^{n+1}(ℤ_V, f_* F)` is
`Ext^{n+1}(ℤ_{f⁻¹V}, F)`. -/
def pushExtEquivSucc (n : ℕ) :
    Ext.{u} (freeOpen V) ((pushF f).obj F) (n + 1) ≃+ Ext.{u} (freeOpen ((Opens.map f).obj V)) F (n + 1) :=
  (flasqueCohEquivExtSucc (pushCx f R) (pushη f η) (pushη_d f η wη) (mono_pushη f η hη)
      (pushη_exact f η wη hη hex₀) hexP (isFlasque_pushCx f hfl) V n).symm.trans <|
    (cohEquivSecH (pushCx f R) V (n + 1)).trans <|
      (secHPushEquiv f R V (n + 1)).trans <|
        (cohEquivSecH R ((Opens.map f).obj V) (n + 1)).symm.trans
          (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl ((Opens.map f).obj V) n)

variable (k : Type u) [Field k] (hX : OpensParaNormal X)
  (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)
  (hexQ : ∀ n, (ShortComplex.mk ((pushCx f (qCx k hX)).d n (n + 1)) ((pushCx f (qCx k hX)).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
