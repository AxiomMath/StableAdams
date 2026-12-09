module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelFormula
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SubspectrumToSpectrum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.Cardinality.DirectedUnionWeakEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.WeakSubcomplex
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.CountableEnlargement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against all level (trivial) monomorphisms from lifting against countable ones

Model: `SymmetricSpectrum =
Mod SymmetricSequence.{0} sphere` (adapted from Tau Ceti), universe zero.

Every level monomorphism is built by
adjoining countable subspectra along their intersections with the previous stage; for a level
trivial monomorphism the countable enlargement lemma keeps the stages level weak.  Here this is a
Zorn argument on partial lifts (`PL`): a partial lift is a subspectrum `D ⊇ im f` with a
structure-preserving levelwise map `D → P` over `Q`.  Chains have unions (`glue`); a maximal partial
lift is total, since otherwise a countable subspectrum `C` through a missing simplex with
`D ⊓ C → C` in the generating class extends it over the levelwise pushout `D ∪ C`.

* `lift_of_steps`: the abstract Zorn argument, for an invariant `Good` of the stages.
* `levelMono_rlp_of_injI`: **`𝓘`-injectives lift against all level monomorphisms.**
* `levelTrivMono_rlp_of_injJ`: **`𝓙`-injectives lift against all level trivial monomorphisms.**
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymSp.Inj

noncomputable section

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet StableAdams.SectionedFibrationClassification.SymSp ProjLevel Sub StableAdams.GammaSpaceHomotopyTheory

variable {B : SymmetricSpectrum}

/-! ### The structure of `toSp D` on simplices -/

lemma pt_toSp (D : SubSp B) (n : ℕ) (U : SimplexCategoryᵒᵖ) :
    pt (toSp D) n U = ⟨pt B n U, D.pt_mem n U⟩ :=
  Subtype.ext (lev_pt (ιSp D) n U)

lemma permG_toSp (D : SubSp B) {a b : FiniteBijection} (σ : a ⟶ b) (U : SimplexCategoryᵒᵖ)
    (x : (Lv (toSp D) a.len).obj U) :
    (permG (toSp D) σ).app U x = ⟨(permG B σ).app U x.1, D.perm_mem_gen σ U x.1 x.2⟩ :=
  Subtype.ext (lev_perm (ιSp D) σ U x)

lemma actS_toSp (D : SubSp B) (a b : ℕ) {U : SimplexCategoryᵒᵖ} (s : (Sph a).right.obj U)
    (x : (Lv (toSp D) b).obj U) :
    actS (toSp D) a b s x = ⟨actS B a b s x.1, D.act_mem a b U s x.1 x.2⟩ :=
  Subtype.ext (lev_actS (ιSp D) a b s x)

lemma k_perm {C : SubSp B} {P : SymmetricSpectrum} (k : toSp C ⟶ P) {a b : FiniteBijection}
    (σ : a ⟶ b) (U : SimplexCategoryᵒᵖ) (x : (Lv B a.len).obj U) (hx : x ∈ (C.lv a.len).obj U) :
    (lev b.len k).app U ⟨(permG B σ).app U x, C.perm_mem_gen σ U x hx⟩ =
      (permG P σ).app U ((lev a.len k).app U ⟨x, hx⟩) := by
  rw [← permG_toSp C σ U ⟨x, hx⟩]
  exact lev_perm k σ U ⟨x, hx⟩

lemma k_act {C : SubSp B} {P : SymmetricSpectrum} (k : toSp C ⟶ P) (a b : ℕ) (U : SimplexCategoryᵒᵖ)
    (s : (Sph a).right.obj U) (x : (Lv B b).obj U) (hx : x ∈ (C.lv b).obj U) :
    (lev (a + b) k).app U ⟨actS B a b s x, C.act_mem a b U s x hx⟩ =
      actS P a b s ((lev b k).app U ⟨x, hx⟩) := by
  rw [← actS_toSp C a b s ⟨x, hx⟩]
  exact lev_actS k a b s ⟨x, hx⟩

lemma infLeR (D C : SubSp B) : D.inf C ≤ C := fun _ => inf_le_right

lemma infLeL (D C : SubSp B) : D.inf C ≤ D := fun _ => inf_le_left

/-! ### Gluing maps on a family of subcomplexes -/

section glue

variable {L Z : SSet.{0}} {ι : Type} (W : ι → L.Subcomplex) (g : ∀ i, (W i : SSet.{0}) ⟶ Z)
  (hg : ∀ i j (U : SimplexCategoryᵒᵖ) (x : L.obj U) (hi : x ∈ (W i).obj U) (hj : x ∈ (W j).obj U),
    (g i).app U ⟨x, hi⟩ = (g j).app U ⟨x, hj⟩)

/-- The glued function. -/
def glueFun (U : SimplexCategoryᵒᵖ) (z : ((⨆ i, W i : L.Subcomplex) : SSet.{0}).obj U) : Z.obj U :=
  (g ((KanFill.mem_iSup_obj W z.1).1 z.2).choose).app U
    ⟨z.1, ((KanFill.mem_iSup_obj W z.1).1 z.2).choose_spec⟩

include hg in
lemma glueFun_eq (i : ι) (U : SimplexCategoryᵒᵖ) (z : ((⨆ i, W i : L.Subcomplex) : SSet.{0}).obj U)
    (hz : z.1 ∈ (W i).obj U) : glueFun W g U z = (g i).app U ⟨z.1, hz⟩ :=
  hg _ _ _ _ _ _

include hg in
/-- **Gluing compatible maps on a family of subcomplexes.** -/
def glue : ((⨆ i, W i : L.Subcomplex) : SSet.{0}) ⟶ Z where
  app U := ↾(glueFun W g U)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => by
    obtain ⟨i, hi⟩ := (KanFill.mem_iSup_obj W z.1).1 z.2
    change glueFun W g V (((⨆ i, W i : L.Subcomplex) : SSet.{0}).map θ z) =
      Z.map θ (glueFun W g U z)
    rw [glueFun_eq W g hg i V (((⨆ i, W i : L.Subcomplex) : SSet.{0}).map θ z) ((W i).map θ hi),
      glueFun_eq W g hg i U z hi]
    exact NatTrans.naturality_apply (g i) θ ⟨z.1, hi⟩

lemma glue_apply (i : ι) (U : SimplexCategoryᵒᵖ) (x : L.obj U) (hx : x ∈ (W i).obj U)
    (hx' : x ∈ (⨆ i, W i : L.Subcomplex).obj U) :
    (glue W g hg).app U ⟨x, hx'⟩ = (g i).app U ⟨x, hx⟩ :=
  glueFun_eq W g hg i U ⟨x, hx'⟩ hx

end glue

/-! ### Partial lifts -/

section Zorn

variable {A P Q : SymmetricSpectrum} (f : A ⟶ B) (p : P ⟶ Q) (u : A ⟶ P) (v : B ⟶ Q)
  (Good : SubSp B → Prop)

/-- **Partial lifts**: a structure-preserving levelwise lift on a good subspectrum `D ⊇ im f`. -/
structure PL where
  D : SubSp B
  good : Good D
  hA : SubSp.image f ≤ D
  l : ∀ n, (D.lv n : SSet.{0}) ⟶ Lv P n
  hpt : ∀ n U, (l n).app U ⟨pt B n U, D.pt_mem n U⟩ = pt P n U
  hperm : ∀ {a b : FiniteBijection} (σ : a ⟶ b) U (x : (Lv B a.len).obj U)
    (hx : x ∈ (D.lv a.len).obj U),
    (l b.len).app U ⟨(permG B σ).app U x, D.perm_mem_gen σ U x hx⟩ =
      (permG P σ).app U ((l a.len).app U ⟨x, hx⟩)
  hact : ∀ a b U (s : (Sph a).right.obj U) (x : (Lv B b).obj U) (hx : x ∈ (D.lv b).obj U),
    (l (a + b)).app U ⟨actS B a b s x, D.act_mem a b U s x hx⟩ =
      actS P a b s ((l b).app U ⟨x, hx⟩)
  hu : ∀ n U (y : (Lv A n).obj U),
    (l n).app U ⟨(lev n f).app U y, hA n _ ⟨y, rfl⟩⟩ = (lev n u).app U y
  hp : ∀ n, l n ≫ lev n p = (D.lv n).ι ≫ lev n v

variable {f p u v Good}

instance : Preorder (PL f p u v Good) where
  le x y := ∃ h : x.D ≤ y.D, ∀ n, Subcomplex.homOfLE (h n) ≫ y.l n = x.l n
  le_refl x := ⟨le_rfl, fun n => by rw [Subcomplex.homOfLE_refl, Category.id_comp]⟩
  le_trans x y z := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ => ⟨h₁.trans h₂, fun n => by
    rw [← e₁ n, ← e₂ n, ← Category.assoc, Subcomplex.homOfLE_comp]⟩

lemma PL.l_apply_of_le {x y : PL f p u v Good} (h : x ≤ y) (n : ℕ) {U : SimplexCategoryᵒᵖ}
    (z : (Lv B n).obj U) (hz : z ∈ (x.D.lv n).obj U) (hz' : z ∈ (y.D.lv n).obj U) :
    (y.l n).app U ⟨z, hz'⟩ = (x.l n).app U ⟨z, hz⟩ :=
  congrArg (fun φ => φ.app U ⟨z, hz⟩) (h.2 n)

/-- The map of spectra on a subspectrum of a partial lift. -/
def PL.restrictHom (x : PL f p u v Good) {D' : SubSp B} (h : D' ≤ x.D) : toSp D' ⟶ P :=
  homOfLevel (fun n => (Subcomplex.homOfLE (h n) ≫ x.l n : Lv (toSp D') n ⟶ Lv P n))
    (fun n U => by
      rw [pt_toSp]
      exact x.hpt n U)
    (fun σ U y => by
      rw [permG_toSp]
      exact x.hperm σ U y.1 (h _ _ y.2))
    (fun a b U s y => by
      rw [actS_toSp]
      exact x.hact a b U s y.1 (h _ _ y.2))

lemma PL.lev_restrictHom (x : PL f p u v Good) {D' : SubSp B} (h : D' ≤ x.D) (n : ℕ) :
    lev n (x.restrictHom h) = Subcomplex.homOfLE (h n) ≫ x.l n := rfl

section chain

variable {c : Set (PL f p u v Good)} (hc : IsChain (· ≤ ·) c)

include hc in
lemma chain_compat (n : ℕ) (i j : c) (U : SimplexCategoryᵒᵖ) (x : (Lv B n).obj U)
    (hi : x ∈ (i.1.D.lv n).obj U) (hj : x ∈ (j.1.D.lv n).obj U) :
    (i.1.l n).app U ⟨x, hi⟩ = (j.1.l n).app U ⟨x, hj⟩ := by
  rcases hc.total i.2 j.2 with h | h
  · exact (PL.l_apply_of_le h n x hi hj).symm
  · exact PL.l_apply_of_le h n x hj hi

/-- The glued lift on the union of a chain. -/
def chainL (n : ℕ) :
    ((⨆ i : c, i.1.D.lv n : (Lv B n).Subcomplex) : SSet.{0}) ⟶ Lv P n :=
  glue (fun i : c => i.1.D.lv n) (fun i => i.1.l n) (chain_compat hc n)

lemma chainL_apply (n : ℕ) (i : c) (U : SimplexCategoryᵒᵖ) (x : (Lv B n).obj U)
    (hx : x ∈ (i.1.D.lv n).obj U) (hx' : x ∈ (⨆ i : c, i.1.D.lv n : (Lv B n).Subcomplex).obj U) :
    (chainL hc n).app U ⟨x, hx'⟩ = (i.1.l n).app U ⟨x, hx⟩ :=
  glue_apply _ _ _ i U x hx hx'

variable (hchain : ∀ (ι : Type) [Nonempty ι] (D : ι → SubSp B), Directed (· ≤ ·) D →
  (∀ i, Good (D i)) → Good (SubSp.iSup D))

include hc hchain in
/-- **Chains of partial lifts are bounded.** -/
lemma chain_bdd (hne : c.Nonempty) : BddAbove c := by
  obtain ⟨x₀, hx₀⟩ := hne
  haveI : Nonempty c := ⟨⟨x₀, hx₀⟩⟩
  have hdir : Directed (· ≤ ·) (fun x : c => x.1.D) := by
    intro a b
    rcases hc.total a.2 b.2 with h | h
    · exact ⟨b, h.1, le_rfl⟩
    · exact ⟨a, le_rfl, h.1⟩
  have mem : ∀ (i : c) (n : ℕ) {U : SimplexCategoryᵒᵖ} (x : (Lv B n).obj U),
      x ∈ (i.1.D.lv n).obj U → x ∈ ((SubSp.iSup (fun x : c => x.1.D)).lv n).obj U :=
    fun i n U x hx => (KanFill.mem_iSup_obj _ x).2 ⟨i, hx⟩
  let m : PL f p u v Good :=
    { D := SubSp.iSup (fun x : c => x.1.D)
      good := hchain c (fun x : c => x.1.D) hdir (fun x => x.1.good)
      hA := fun n => (x₀.hA n).trans (le_iSup (fun x : c => x.1.D.lv n) ⟨x₀, hx₀⟩)
      l := chainL hc
      hpt := fun n U =>
        (chainL_apply hc n ⟨x₀, hx₀⟩ U _ (x₀.D.pt_mem n U) _).trans (x₀.hpt n U)
      hperm := fun {a b} σ U x hx => by
        obtain ⟨i, hi⟩ := (KanFill.mem_iSup_obj _ x).1 hx
        exact (chainL_apply hc b.len i U _ (i.1.D.perm_mem_gen σ U x hi) _).trans
          ((i.1.hperm σ U x hi).trans (congrArg _ (chainL_apply hc a.len i U x hi hx).symm))
      hact := fun a b U s x hx => by
        obtain ⟨i, hi⟩ := (KanFill.mem_iSup_obj _ x).1 hx
        exact (chainL_apply hc (a + b) i U _ (i.1.D.act_mem a b U s x hi) _).trans
          ((i.1.hact a b U s x hi).trans (congrArg _ (chainL_apply hc b i U x hi hx).symm))
      hu := fun n U y =>
        (chainL_apply hc n ⟨x₀, hx₀⟩ U _ (x₀.hA n _ ⟨y, rfl⟩) _).trans (x₀.hu n U y)
      hp := fun n => shom_ext fun U z => by
        obtain ⟨i, hi⟩ := (KanFill.mem_iSup_obj _ z.1).1 z.2
        change (lev n p).app U ((chainL hc n).app U ⟨z.1, z.2⟩) = (lev n v).app U z.1
        exact (congrArg _ (chainL_apply hc n i U z.1 hi z.2)).trans
          (congrArg (fun φ => φ.app U ⟨z.1, hi⟩) (i.1.hp n)) }
  refine ⟨m, fun x hx => ⟨fun n => le_iSup (fun x : c => x.1.D.lv n) ⟨x, hx⟩, fun n => ?_⟩⟩
  exact shom_ext fun U z => chainL_apply hc n ⟨x, hx⟩ U z.1 z.2 _

end chain

/-- The partial lift on the image. -/
lemma toRange_isIso (hf : levelMono f) (n : ℕ) : IsIso (Subcomplex.toRange (lev n f)) := by
  have : Mono (lev n f) := hf n
  have : Mono (Subcomplex.toRange (lev n f)) := mono_of_mono_fac (Subcomplex.toRange_ι _)
  exact isIso_of_mono_of_epi _

def l0 (hf : levelMono f) (n : ℕ) : ((SubSp.image f).lv n : SSet.{0}) ⟶ Lv P n :=
  @inv _ _ _ _ (Subcomplex.toRange (lev n f)) (toRange_isIso hf n) ≫ lev n u

lemma l0_apply (hf : levelMono f) (n : ℕ) {U : SimplexCategoryᵒᵖ} (x : (Lv B n).obj U)
    (hx : x ∈ ((SubSp.image f).lv n).obj U) (y : (Lv A n).obj U) (hy : (lev n f).app U y = x) :
    (l0 (u := u) hf n).app U ⟨x, hx⟩ = (lev n u).app U y := by
  subst hy
  have h1 : (Subcomplex.toRange (lev n f) ≫ l0 (u := u) hf n) = lev n u := by
    unfold l0
    exact @IsIso.hom_inv_id_assoc _ _ _ _ (Subcomplex.toRange (lev n f)) (toRange_isIso hf n) _
      (lev n u)
  exact congrArg (fun φ => φ.app U y) h1

/-- The initial partial lift. -/
def PL.base (hf : levelMono f) (hbase : Good (SubSp.image f)) (sq : u ≫ p = f ≫ v) :
    PL f p u v Good where
  D := SubSp.image f
  good := hbase
  hA := le_rfl
  l := l0 hf
  hpt n U := (l0_apply hf n _ _ (pt A n U) (lev_pt f n U)).trans (lev_pt u n U)
  hperm {a b} σ U x hx := by
    obtain ⟨y, rfl⟩ := hx
    exact (l0_apply hf b.len _ _ ((permG A σ).app U y) (lev_perm f σ U y)).trans
      ((lev_perm u σ U y).trans (congrArg _ (l0_apply hf a.len _ _ y rfl).symm))
  hact a b U s x hx := by
    obtain ⟨y, rfl⟩ := hx
    exact (l0_apply hf (a + b) _ _ (actS A a b s y) (lev_actS f a b s y)).trans
      ((lev_actS u a b s y).trans (congrArg _ (l0_apply hf b _ _ y rfl).symm))
  hu n U y := l0_apply hf n _ _ y rfl
  hp n := shom_ext fun U z => by
    obtain ⟨x, hx⟩ := z
    obtain ⟨y, rfl⟩ := hx
    change (lev n p).app U ((l0 (u := u) hf n).app U ⟨_, _⟩) = (lev n v).app U ((lev n f).app U y)
    have := congrArg (fun g => (lev n g).app U y) sq
    simp only [lev_comp] at this
    exact (congrArg _ (l0_apply hf n _ _ y rfl)).trans this

end Zorn

/-! ### The Zorn argument -/

/-- **Lifting by Zorn's lemma**, for an invariant `Good` of the stages: if the image is good, unions
of directed families of good subspectra are good, and every good `D` missing a simplex `x` admits a
subspectrum `C ∋ x` with `D ∪ C` good such that `p` lifts against `toSp (D ⊓ C) ⟶ toSp C`, then
`p` lifts against `f`. -/
theorem lift_of_steps {A P Q : SymmetricSpectrum} (f : A ⟶ B) (hf : levelMono f) (p : P ⟶ Q)
    (Good : SubSp B → Prop) (hbase : Good (SubSp.image f))
    (hchain : ∀ (ι : Type) [Nonempty ι] (D : ι → SubSp B), Directed (· ≤ ·) D →
      (∀ i, Good (D i)) → Good (SubSp.iSup D))
    (hstep : ∀ D : SubSp B, Good D → ∀ (n d : ℕ) (x : (Lv B n) _⦋d⦌),
      x ∉ (D.lv n).obj (op ⦋d⦌) → ∃ C : SubSp B, x ∈ (C.lv n).obj (op ⦋d⦌) ∧
        Good (D.sup C) ∧
        HasLiftingProperty (inclSp (infLeR D C)) p) :
    HasLiftingProperty f p := by
  refine ⟨fun {u v} sq => ?_⟩
  have hsq : u ≫ p = f ≫ v := sq.w
  let x₀ : PL f p u v Good := PL.base hf hbase hsq
  haveI : Nonempty (PL f p u v Good) := ⟨x₀⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := PL f p u v Good)
    fun c hc hne => chain_bdd hc hchain hne
  have htop : ∀ n (U : SimplexCategoryᵒᵖ) (x : (Lv B n).obj U), x ∈ (m.D.lv n).obj U := by
    intro n U x
    by_contra hx
    obtain ⟨⟨d⟩⟩ := U
    obtain ⟨C, hxC, hgood, hlift⟩ := hstep m.D m.good n d x hx
    let D := m.D
    let t : toSp (D.inf C) ⟶ P := m.restrictHom (infLeL D C)
    let b' : toSp C ⟶ Q := ιSp C ≫ v
    have w : t ≫ p = inclSp (infLeR D C) ≫ b' := hom_ext_lev fun k => by
      rw [lev_comp, lev_comp, lev_comp]
      change (Subcomplex.homOfLE inf_le_left ≫ m.l k) ≫ lev k p =
        Subcomplex.homOfLE (inf_le_right : D.lv k ⊓ C.lv k ≤ C.lv k) ≫ (C.lv k).ι ≫ lev k v
      rw [Category.assoc, m.hp k, ← Category.assoc, ← Category.assoc, Subcomplex.homOfLE_ι,
        Subcomplex.homOfLE_ι]
    let sq' : CommSq t (inclSp (infLeR D C)) p b' := ⟨w⟩
    let k := sq'.lift
    have hk1 : inclSp (infLeR D C) ≫ k = t := sq'.fac_left
    have hk2 : k ≫ p = b' := sq'.fac_right
    have hpo : ∀ j, IsPushout (Subcomplex.homOfLE (inf_le_left : D.lv j ⊓ C.lv j ≤ D.lv j))
        (Subcomplex.homOfLE (inf_le_right : D.lv j ⊓ C.lv j ≤ C.lv j))
        (Subcomplex.homOfLE (le_sup_left : D.lv j ≤ D.lv j ⊔ C.lv j))
        (Subcomplex.homOfLE (le_sup_right : C.lv j ≤ D.lv j ⊔ C.lv j)) := fun j =>
      Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : Subcomplex.BicartSq _ _ _ _)
    have wj : ∀ j, Subcomplex.homOfLE (inf_le_left : D.lv j ⊓ C.lv j ≤ D.lv j) ≫ m.l j =
        Subcomplex.homOfLE (inf_le_right : D.lv j ⊓ C.lv j ≤ C.lv j) ≫ lev j k := fun j => by
      have := congrArg (lev j) hk1
      rw [lev_comp] at this
      exact this.symm
    let l' : ∀ j, ((D.sup C).lv j : SSet.{0}) ⟶ Lv P j := fun j =>
      (hpo j).desc (m.l j) (lev j k) (wj j)
    have hL : ∀ j (U : SimplexCategoryᵒᵖ) (y : (Lv B j).obj U) (hy : y ∈ ((D.sup C).lv j).obj U)
        (hyD : y ∈ (D.lv j).obj U), (l' j).app U ⟨y, hy⟩ = (m.l j).app U ⟨y, hyD⟩ :=
      fun j U y hy hyD => congrArg (fun φ => φ.app U ⟨y, hyD⟩) ((hpo j).inl_desc _ _ (wj j))
    have hR : ∀ j (U : SimplexCategoryᵒᵖ) (y : (Lv B j).obj U) (hy : y ∈ ((D.sup C).lv j).obj U)
        (hyC : y ∈ (C.lv j).obj U), (l' j).app U ⟨y, hy⟩ = (lev j k).app U ⟨y, hyC⟩ :=
      fun j U y hy hyC => congrArg (fun φ => φ.app U ⟨y, hyC⟩) ((hpo j).inr_desc _ _ (wj j))
    let x' : PL f p u v Good :=
      { D := D.sup C
        good := hgood
        hA := fun j => (m.hA j).trans le_sup_left
        l := l'
        hpt := fun j U => (hL j U _ _ (D.pt_mem j U)).trans (m.hpt j U)
        hperm := fun {a b} σ U y hy => by
          rcases hy with hyD | hyC
          · exact (hL _ U _ _ (D.perm_mem_gen σ U y hyD)).trans
              ((m.hperm σ U y hyD).trans (congrArg _ (hL _ U y _ hyD).symm))
          · exact (hR _ U _ _ (C.perm_mem_gen σ U y hyC)).trans
              ((k_perm k σ U y hyC).trans (congrArg _ (hR _ U y _ hyC).symm))
        hact := fun a b U s y hy => by
          rcases hy with hyD | hyC
          · exact (hL _ U _ _ (D.act_mem a b U s y hyD)).trans
              ((m.hact a b U s y hyD).trans (congrArg _ (hL _ U y _ hyD).symm))
          · exact (hR _ U _ _ (C.act_mem a b U s y hyC)).trans
              ((k_act k a b U s y hyC).trans (congrArg _ (hR _ U y _ hyC).symm))
        hu := fun j U y => (hL j U _ _ (m.hA j _ ⟨y, rfl⟩)).trans (m.hu j U y)
        hp := fun j => shom_ext fun U z => by
          obtain ⟨y, hy⟩ := z
          rcases hy with hyD | hyC
          · exact (congrArg _ (hL j U y _ hyD)).trans
              (congrArg (fun φ => φ.app U ⟨y, hyD⟩) (m.hp j))
          · have := congrArg (fun g : toSp C ⟶ Q => (lev j g).app U ⟨y, hyC⟩) hk2
            simp only [lev_comp] at this
            exact (congrArg _ (hR j U y _ hyC)).trans this }
    have hle : m ≤ x' := ⟨fun j => le_sup_left, fun j => (hpo j).inl_desc _ _ (wj j)⟩
    obtain ⟨hle', -⟩ := hm hle
    exact hx (hle' n _ (Or.inr hxC))
  let F : B ⟶ P := homOfLevel
    (fun n => Subcomplex.lift (𝟙 (Lv B n)) (by rintro U _ ⟨y, rfl⟩; exact htop n U y) ≫ m.l n)
    (fun n U => m.hpt n U)
    (fun σ U x => m.hperm σ U x _)
    (fun a b U s x => m.hact a b U s x _)
  refine ⟨⟨{ l := F, fac_left := ?_, fac_right := ?_ }⟩⟩
  · exact hom_ext_lev fun n => shom_ext fun U y => by
      rw [lev_comp]
      exact m.hu n U y
  · exact hom_ext_lev fun n => shom_ext fun U x => by
      rw [lev_comp]
      exact congrArg (fun φ => φ.app U ⟨x, htop n U x⟩) (m.hp n)

/-! ### The two cases -/

lemma ofSimplex_sub (n d : ℕ) (x : (Lv B n) _⦋d⦌) :
    ∃ C₀ : SubSp B, x ∈ (C₀.lv n).obj (op ⦋d⦌) ∧ C₀.Countable := by
  obtain ⟨h1, -, h3⟩ := ofSimplices ({⟨n, d, x⟩} : Set (Σ m : ℕ, Σ n : ℕ, (Lv B m) _⦋n⦌))
    (Set.countable_singleton _)
  exact ⟨_, h1 _ rfl, h3⟩

lemma inf_countable {D C : SubSp B} (hC : C.Countable) : (D.inf C).Countable :=
  SubSp.countable_of_le (fun _ => inf_le_right) hC

/-- **`𝓘`-injectives lift against every level monomorphism.** -/
theorem levelMono_rlp_of_injI {P Q : SymmetricSpectrum} (p : P ⟶ Q) (hp : injI.rlp p) :
    levelMono.rlp p := by
  intro A B f hf
  refine lift_of_steps f hf p (fun _ => True) trivial (fun _ _ _ _ _ => trivial) ?_
  intro D _ n d x _
  obtain ⟨C, hxC, hC⟩ := ofSimplex_sub n d x
  exact ⟨C, hxC, trivial, injI_lift hp _ (toSp_countable _ (inf_countable hC))
    (toSp_countable _ hC) (inclSp_levelMono _)⟩

lemma image_ιSp_lv (D : SubSp B) (m : ℕ) : (SubSp.image (ιSp D)).lv m = D.lv m := by
  ext U x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

lemma image_ιSp (D : SubSp B) : SubSp.image (ιSp D) = D :=
  SubSp.ext (funext fun m => image_ιSp_lv D m)

/-- **`𝓙`-injectives lift against every level trivial monomorphism.** -/
theorem levelTrivMono_rlp_of_injJ {P Q : SymmetricSpectrum} (p : P ⟶ Q) (hp : injJ.rlp p) :
    levelTrivMono.rlp p := by
  rintro A B f ⟨hf, hw⟩
  refine lift_of_steps f hf p (fun D => ∀ n, SSetW.IsWeakEquivalence (D.lv n).ι)
    (fun n => image_ι_weak f hf hw n) ?_ ?_
  · intro ι _ D hdir hD n
    exact KanFill.weak_iSup_of_directed (fun i => (D i).lv n)
      (Directed.mono_comp (· ≤ ·) (fun _ _ h => SubSp.le_def.1 h n) hdir) fun i => hD i n
  · intro D hD n d x _
    obtain ⟨C₀, hxC₀, hC₀⟩ := ofSimplex_sub n d x
    have hιm : levelMono (ιSp D) := ιSp_levelMono D
    have hιw : levelW (ιSp D) := fun k => hD k
    obtain ⟨C, hC₀C, hC, hCw⟩ :=
      Sub.countable_symmetric_weak_subpair_enlargement.2 (ιSp D) hιm hιw C₀ hC₀
    rw [image_ιSp] at hCw
    refine ⟨C, hC₀C n _ hxC₀, fun k => ?_, injJ_lift hp _ (toSp_countable _ (inf_countable hC))
      (toSp_countable _ hC) (inclSp_levelMono _) (fun k => hCw k)⟩
    have hsq : Subcomplex.BicartSq (D.lv k ⊓ C.lv k) (D.lv k) (C.lv k) (D.lv k ⊔ C.lv k) :=
      ⟨rfl, rfl⟩
    have h2 := KanFill.weak_of_isPushout hsq.isPushout (hCw k)
    have e : (D.lv k).ι = Subcomplex.homOfLE hsq.le₂₄ ≫ (D.lv k ⊔ C.lv k).ι := by
      rw [Subcomplex.homOfLE_ι]
    have h3 := hD k
    rw [e] at h3
    exact SSetW.IsWeakEquivalence.of_comp_right h2 h3

end

end StableAdams.SectionedFibrationClassification.SymSp.Inj
