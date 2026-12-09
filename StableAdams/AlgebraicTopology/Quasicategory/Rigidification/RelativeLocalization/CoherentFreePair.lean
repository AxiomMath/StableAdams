module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.FreePair
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent free pairs: degeneracy-stable generators of `(𝔖K, 𝔖L)`

For a simplicial set `K`:

* `nbOp φ b`: the bead `b` with its flag reindexed along an ordinal map of degrees `φ`;
* **`nbOp_normal`**: for a *degeneracy* (`Epi φ`) the reindexed bead of a normal bead is normal
  (the bottom and top sets of the flag are unchanged, since `φ 0 = 0` and `φ (last) = last`);
* `letter_map_lt`: reindexing the letter of a bead along `φ` gives the letter of the reindexed
  bead;
* `inL_nbOp`: membership of a bead in a subcomplex depends only on its simplex, so a degeneracy
  preserves both the beads in `L` and the complementary beads;
* `mxOp`, `exOp`: the induced maps of generators `Mx i q → Mx i k`, `Ex i q → Ex i k`;
  `letterMap`: the induced functor of free categories;
* **`phiF_opF`**: `Φ_q ⋙ φ^* = letterMap φ ⋙ Φ_k`, i.e. the free basis of the free pair is
  degeneracy-stable *as an equation of functors*, with objects identified by the vertices.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

variable {K L : SSet.{u}}

/-! ### Reindexed beads -/

/-- **The bead with its flag reindexed** along an ordinal map of degrees. -/
def nbOp {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (b : NB K q) : NB K k := ⟨b.m, b.τ, b.F.reidx φ⟩

lemma nbOp_src {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (b : NB K q) : (nbOp φ b).src = b.src := rfl

lemma nbOp_tgt {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (b : NB K q) : (nbOp φ b).tgt = b.tgt := rfl

lemma reidx_bot_of_epi {n q k : ℕ} (F : Fl n q) (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] :
    (F.reidx φ).bot = F.bot := by
  change F.S (φ.toOrderHom 0) = F.S 0
  rw [epi_zero]

lemma reidx_top_of_epi {n q k : ℕ} (F : Fl n q) (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] :
    (F.reidx φ).top = F.top := by
  change F.S (φ.toOrderHom (Fin.last k)) = F.S (Fin.last q)
  rw [epi_last]

/-- **A degeneracy of a normal bead is a normal bead.** -/
theorem nbOp_normal {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] (b : NB K q) (hb : b.Normal) :
    (nbOp φ b).Normal :=
  ⟨hb.1, (reidx_bot_of_epi b.F φ).trans hb.2.1, (reidx_top_of_epi b.F φ).trans hb.2.2⟩

/-! ### Membership in `L` is degeneracy-invariant -/

variable (i : L ⟶ K)

/-- **`InL` depends only on the simplex**: a reindexed bead lies in `L` iff the bead does. -/
lemma inL_nbOp {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (b : NB K q) : InL i (nbOp φ b) ↔ InL i b := Iff.rfl

variable {i}

/-! ### Generators -/

/-- **Degeneracy on generators in `L`.** -/
def mxOp {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] {x y : K _⦋0⦌} (m : Mx i q x y) : Mx i k x y :=
  ⟨nbOp φ m.1, nbOp_normal φ _ m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2⟩

/-- **Degeneracy on the complementary generators.** -/
def exOp {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] {x y : K _⦋0⦌} (e : Ex i q x y) : Ex i k x y :=
  ⟨nbOp φ e.1, nbOp_normal φ _ e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩

/-- The functor of free categories induced by maps of generators (identity on vertices). -/
def letterMap {V : Type u} {M E M' E' : V → V → Type u} (fM : ∀ {a b : V}, M a b → M' a b)
    (fE : ∀ {a b : V}, E a b → E' a b) : Cf M E ⥤ Cf M' E' :=
  Paths.lift
    { obj := fun v => (v : MEQ M' E')
      map := fun {a b} e => (show @Quiver.Hom (MEQ M' E') _ a b from Sum.map fM fE e).toPath }

lemma letterMap_obj {V : Type u} {M E M' E' : V → V → Type u} (fM : ∀ {a b : V}, M a b → M' a b)
    (fE : ∀ {a b : V}, E a b → E' a b) (v : Cf M E) : (letterMap fM fE).obj v = (v : V) := rfl

lemma lb_map {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] {x y : K _⦋0⦌} (e : Mx i q x y ⊕ Ex i q x y) :
    lb (Sum.map (mxOp φ) (exOp φ) e) = nbOp φ (lb e) := by
  rcases e with e | e <;> rfl

lemma letter_map_lt {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (b : NB K q) :
    Letter.map φ b.lt = (nbOp φ b).lt := by
  change (⟨b.m + 1, b.τ, tO _ 0, tO _ (Fin.last _), _⟩ : Letter K k) = ⟨b.m + 1, b.τ, _, _, _⟩
  congr 1

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- **The free basis of `(𝔖K, 𝔖L)` is degeneracy-stable**: `Φ_q ⋙ φ^* = letterMap φ ⋙ Φ_k`. -/
theorem phiF_opF {q k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) [Epi φ] :
    phiF (i := i) (q := q) ⋙ StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.opF φ =
      letterMap (mxOp (i := i) φ) (exOp φ) ⋙ phiF (i := i) (q := k) := by
  refine Paths.ext_functor (V := MEQ (Mx i q) (Ex i q)) rfl fun a b e => ?_
  refine (Category.comp_id _).symm.trans ((Category.id_comp _).symm.trans ?_)
  change (opF φ).map ((phiF (i := i) (q := q)).map e.toPath) =
    (phiF (i := i) (q := k)).map ((letterMap (mxOp (i := i) φ) (exOp φ)).map e.toPath)
  unfold letterMap phiF
  rw [Paths.lift_toPath, Paths.lift_toPath]
  change (opF φ).map ((phiQ.{u} (i := i) (q := q)).map e) =
    (Paths.lift (phiQ.{u} (i := i) (q := k))).map
    (Quiver.Hom.toPath (Sum.map (mxOp φ) (exOp φ) e : @Quiver.Hom (MEQ (Mx i k) (Ex i k)) _ a b))
  refine Eq.trans ?_ (Paths.lift_toPath (phiQ.{u} (i := i) (q := k))
    (Sum.map (mxOp φ) (exOp φ) e : @Quiver.Hom (MEQ (Mx i k) (Ex i k)) _ a b)).symm
  change (opF φ).map (gen _) = gen _
  erw [opF_gen]
  congr 1
  exact Subtype.ext ((letter_map_lt φ (lb e)).trans (congrArg NB.lt (lb_map φ e).symm))

end StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap
