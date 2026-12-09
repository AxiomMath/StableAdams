module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.GroupNerve
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalMul
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/-!
# The classifying map `Sing T → N(B G)` of a homomorphism `π₁(T, b) →* G`

Generic input for the edge-path presentation. For a space `T`, a
point `b`, a choice of paths `Γ y : b ⇝ y` with `Γ b = refl` and a group homomorphism
`ψ : π₁(T, b) →* G`, the singular simplex `sg : Δⁿ → T` is sent to the simplex of the nerve
`N(B G)` (`B G = SingleObj G`) whose edge label at `a ≤ c` is
`ψ(Γ_{sg(a)} · sg|[a, c] · Γ_{sg(c)}⁻¹)`, where `sg|[a, c]` is the image of the straight segment
(`segP`). The cocycle law comes from the simple connectivity of the convex set `Δⁿ`
(`segP_trans`). This is a map of simplicial sets `singNerve Γ ψ : Sing T ⟶ N(B G)`.
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

open SSet

/-! ### Segments in the topological simplex -/

/-- The vertex `a` of `Δⁿ`. -/
abbrev vtx {n : ℕ} (a : Fin (n + 1)) : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex a

instance contractible_stdSimplex (n : ℕ) : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (vtx (0 : Fin (n + 1))).2⟩

lemma seg_zero : SingularMul.seg 0 = vtx (0 : Fin 2) := by
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [SingularMul.seg]

lemma seg_one : SingularMul.seg 1 = vtx (1 : Fin 2) := by
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [SingularMul.seg]

/-- **The straight segment** from the vertex `a` to the vertex `c` of `Δⁿ`. -/
def segP {n : ℕ} (a c : Fin (n + 1)) : Path (vtx a) (vtx c) where
  toFun t := stdSimplex.map ![a, c] (SingularMul.seg t)
  continuous_toFun := (stdSimplex.continuous_map _).comp SingularMul.continuous_seg
  source' := by
    change stdSimplex.map _ (SingularMul.seg 0) = _
    rw [seg_zero, stdSimplex.map_vertex]; rfl
  target' := by
    change stdSimplex.map _ (SingularMul.seg 1) = _
    rw [seg_one, stdSimplex.map_vertex]; rfl

lemma segP_apply {n : ℕ} (a c : Fin (n + 1)) (t : I) :
    segP a c t = stdSimplex.map ![a, c] (SingularMul.seg t) := rfl

/-- Segments are natural in maps of simplices. -/
lemma map_segP {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (a c : Fin (n + 1)) (t : I) :
    stdSimplex.map f (segP a c t) = segP (f a) (f c) t := by
  rw [segP_apply, segP_apply, stdSimplex.map_comp_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

lemma segP_trans {n : ℕ} (a b c : Fin (n + 1)) :
    (segP a c).Homotopic ((segP a b).trans (segP b c)) :=
  SimplyConnectedSpace.paths_homotopic _ _

lemma segP_refl {n : ℕ} (a : Fin (n + 1)) : (segP a a).Homotopic (Path.refl _) :=
  SimplyConnectedSpace.paths_homotopic _ _

/-! ### Edge paths of singular simplices -/

variable {T : Type u} [TopologicalSpace T]

/-- The edge path `sg|[a, c]` of a singular simplex. -/
def ePath {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a c : Fin (n + 1)) :
    Path (sg (vtx a)) (sg (vtx c)) :=
  (segP a c).map sg.continuous

lemma ePath_apply {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a c : Fin (n + 1)) (t : I) :
    ePath sg a c t = sg (segP a c t) := rfl

lemma ePath_trans {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a b c : Fin (n + 1)) :
    (ePath sg a c).Homotopic ((ePath sg a b).trans (ePath sg b c)) := by
  unfold ePath
  rw [← Path.map_trans]
  exact (segP_trans a b c).map sg

lemma ePath_refl {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a : Fin (n + 1)) :
    (ePath sg a a).Homotopic (Path.refl _) := by
  unfold ePath
  have h : (Path.refl (vtx a)).map sg.continuous = Path.refl (sg (vtx a)) := by ext; rfl
  rw [← h]
  exact (segP_refl a).map sg

/-! ### Conjugation into the fundamental group -/

variable {b : T} (Γ : ∀ y : T, Path b y)

/-- The morphism of the fundamental groupoid given by a path. -/
abbrev pc {y z : T} (p : Path y z) : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

lemma pc_trans {y z w : T} (p : Path y z) (q : Path z w) : pc (p.trans q) = pc p ≫ pc q := rfl

lemma pc_refl (y : T) : pc (Path.refl y) = 𝟙 _ := rfl

lemma pc_of_homotopic {y z : T} {p q : Path y z} (h : p.Homotopic q) : pc p = pc q :=
  Quotient.sound h

/-- The morphism `b ⟶ y` of the fundamental groupoid given by `Γ y`. -/
abbrev gm (y : T) : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk y := pc (Γ y)

/-- **Conjugation** `Γ_y · p · Γ_z⁻¹ ∈ π₁(T, b)` of a path `p : y ⇝ z`. -/
def conj {y z : T} (p : Path y z) : FundamentalGroup T b :=
  .of (gm Γ y ≫ pc p ≫ Groupoid.inv (gm Γ z))

lemma conj_of_homotopic {y z : T} {p q : Path y z} (h : p.Homotopic q) : conj Γ p = conj Γ q := by
  unfold conj
  rw [pc_of_homotopic h]

lemma conj_congr {y z y' z' : T} (p : Path y z) (q : Path y' z') (h : ⇑p = ⇑q) :
    conj Γ p = conj Γ q := by
  have hy : y = y' := by rw [← p.source, ← q.source, h]
  have hz : z = z' := by rw [← p.target, ← q.target, h]
  subst hy hz
  rw [Path.ext h]

lemma conj_trans {y z w : T} (p : Path y z) (q : Path z w) :
    conj Γ (p.trans q) = conj Γ q * conj Γ p := by
  refine End.homEquiv.injective ?_
  change _ = (conj Γ p).asHom ≫ (conj Γ q).asHom
  unfold conj
  rw [pc_trans]
  simp

lemma conj_refl (y : T) : conj Γ (Path.refl y) = 1 := by
  refine End.homEquiv.injective ?_
  change gm Γ y ≫ pc (Path.refl y) ≫ Groupoid.inv (gm Γ y) = 𝟙 _
  rw [pc_refl, Category.id_comp, Groupoid.comp_inv]

lemma conj_loop (hΓ : Γ b = Path.refl b) (p : Path b b) : conj Γ p = .of (pc p) := by
  unfold conj gm
  rw [hΓ, pc_refl]
  simp

/-! ### The classifying map -/

variable {G : Type u} [Group G] (ψ : FundamentalGroup T b →* G)

/-- The edge label `ψ(Γ · sg|[a, c] · Γ⁻¹)`. -/
def label {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a c : Fin (n + 1)) : G :=
  ψ (conj Γ (ePath sg a c))

lemma label_self {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a : Fin (n + 1)) :
    label Γ ψ sg a a = 1 := by
  rw [label, conj_of_homotopic Γ (ePath_refl sg a), conj_refl, map_one]

lemma label_comp {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a b c : Fin (n + 1)) :
    label Γ ψ sg a c = label Γ ψ sg b c * label Γ ψ sg a b := by
  rw [label, conj_of_homotopic Γ (ePath_trans sg a b c), conj_trans, map_mul]
  rfl

/-- **The simplex of `N(B G)` of a singular simplex.** -/
def nerveSimplex {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) :
    ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {a c} _ := (label Γ ψ sg a c : G)
  map_id a := label_self Γ ψ sg a
  map_comp {a b c} _ _ := by
    change label Γ ψ sg a c = label Γ ψ sg b c * label Γ ψ sg a b
    exact label_comp Γ ψ sg a b c

lemma lab_nerveSimplex {n : ℕ} (sg : C(stdSimplex ℝ (Fin (n + 1)), T)) (a c : Fin (n + 1))
    (h : a ≤ c) : GroupNerveKanComplex.GroupNerve.lab (nerveSimplex Γ ψ sg) a c h = label Γ ψ sg a c := rfl

lemma label_comp_map {n m : ℕ} (sg : C(stdSimplex ℝ (Fin (m + 1)), T))
    (f : Fin (n + 1) → Fin (m + 1)) (a c : Fin (n + 1)) :
    label Γ ψ (sg.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩) a c =
      label Γ ψ sg (f a) (f c) := by
  unfold label
  congr 1
  refine conj_congr Γ _ _ (funext fun t => ?_)
  change sg (stdSimplex.map f (segP a c t)) = sg (segP (f a) (f c) t)
  rw [map_segP]

variable (T) in
/-- The singular set of a space as a `TopCat`. -/
abbrev sing : SSet.{u} := TopCat.toSSet.obj (TopCat.of T)

/-- **The classifying map `Sing T ⟶ N(B G)`.** -/
def singNerve : sing T ⟶ nerve (SingleObj G) where
  app K := TypeCat.ofHom fun s =>
    nerveSimplex Γ ψ ((TopCat.of T).toSSetObjEquivSet K s)
  naturality K K' θ := by
    ext s
    refine GroupNerveKanComplex.GroupNerve.ca_ext fun a c h => ?_
    have hθ : (TopCat.of T).toSSetObjEquivSet K' ((sing T).map θ s) =
        ((TopCat.of T).toSSetObjEquivSet K s).comp
          ⟨stdSimplex.map θ.unop, stdSimplex.continuous_map _⟩ :=
      ContinuousMap.ext fun z => TopCat.toSSetObjEquivSet_naturality_apply θ.unop s z
    change label Γ ψ ((TopCat.of T).toSSetObjEquivSet K' ((sing T).map θ s)) a c =
      label Γ ψ _ _ _
    rw [hθ, label_comp_map]
    rfl

lemma singNerve_lab {n : ℕ} (s : (sing T) _⦋n⦌) (a c : Fin (n + 1)) (h : a ≤ c) :
    GroupNerveKanComplex.GroupNerve.lab ((singNerve Γ ψ).app _ s) a c h =
      label Γ ψ ((TopCat.of T).toSSetObjEquivSet _ s) a c := rfl

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath
