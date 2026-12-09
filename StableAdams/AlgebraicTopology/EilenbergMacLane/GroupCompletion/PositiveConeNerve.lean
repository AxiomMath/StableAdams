module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.ConeAcyclic
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
import Mathlib.Algebra.Order.PUnit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive-cone nerve of a lattice-ordered group: a Quillen Theorem A comparison

For a lattice-ordered abelian group `G` with positive cone `M = {g ≥ 0}`:

* `nm G` : the nerve of the monoid `M`, in partial-sum coordinates — monotone `a : [n] → G` with `a 0 = 0`,
  and `θ` acting by `a ↦ a ∘ θ - a (θ 0)`;
* `ng G` : the nerve of the group `G`, the same with arbitrary `b`, `b 0 = 0`;
* `nmIncl G : nm G ⟶ ng G` the inclusion (the nerve of `M ↪ G`);
* `bis G` : the bisimplicial set `(p, q) ↦ nm_p × G^{q+1}` of the comma construction (outer index `p`):
  inner operators `b ↦ b ∘ ψ`, outer operators `(a, b) ↦ (a ∘ θ - a (θ 0), b - a (θ 0))`;
* `πC`, `πD`: the projections to `nm` (constant inner) and `ng` (constant outer); `sec : nm ⟶ diag bis`,
  `a ↦ (a, a)`, a section of `diag πC` with `sec ≫ diag πD = nmIncl`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.HZ.ConeBar

variable (G : Type) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Partial-sum chains in the positive cone. -/
def NMt (A : SimplexCategory) : Type := {a : Fin (A.len + 1) → G // Monotone a ∧ a 0 = 0}

/-- Normalized chains in `G`. -/
def NGt (A : SimplexCategory) : Type := {b : Fin (A.len + 1) → G // b 0 = 0}

/-- Tuples. -/
abbrev Tt (A : SimplexCategory) : Type := Fin (A.len + 1) → G

variable {G}

theorem NMt.nonneg {A : SimplexCategory} (a : NMt G A) (i : Fin (A.len + 1)) : 0 ≤ a.1 i := by
  have := a.2.1 (Fin.zero_le i); rwa [a.2.2] at this

/-- The action of a simplicial operator on cone chains. -/
def NMt.act {A B : SimplexCategory} (θ : A ⟶ B) (a : NMt G B) : NMt G A :=
  ⟨fun i => a.1 (θ.toOrderHom i) - a.1 (θ.toOrderHom 0),
    fun _ _ hij => sub_le_sub_right (a.2.1 (θ.toOrderHom.monotone hij)) _, sub_self _⟩

/-- The action on normalized chains. -/
def NGt.act {A B : SimplexCategory} (θ : A ⟶ B) (b : NGt G B) : NGt G A :=
  ⟨fun i => b.1 (θ.toOrderHom i) - b.1 (θ.toOrderHom 0), sub_self _⟩

theorem NMt.act_val {A B : SimplexCategory} (θ : A ⟶ B) (a : NMt G B) (i : Fin (A.len + 1)) :
    (a.act θ).1 i = a.1 (θ.toOrderHom i) - a.1 (θ.toOrderHom 0) := rfl

theorem NMt.act_id {A : SimplexCategory} (a : NMt G A) : a.act (𝟙 A) = a :=
  Subtype.ext (funext fun i => by simp [NMt.act, a.2.2])

theorem NMt.act_comp {A B C : SimplexCategory} (θ' : A ⟶ B) (θ : B ⟶ C) (a : NMt G C) :
    a.act (θ' ≫ θ) = (a.act θ).act θ' :=
  Subtype.ext (funext fun i => by simp [NMt.act, SimplexCategory.comp_toOrderHom])

theorem NGt.act_id {A : SimplexCategory} (b : NGt G A) : b.act (𝟙 A) = b :=
  Subtype.ext (funext fun i => by simp [NGt.act, b.2])

theorem NGt.act_comp {A B C : SimplexCategory} (θ' : A ⟶ B) (θ : B ⟶ C) (b : NGt G C) :
    b.act (θ' ≫ θ) = (b.act θ).act θ' :=
  Subtype.ext (funext fun i => by simp [NGt.act, SimplexCategory.comp_toOrderHom])

variable (G)

/-- **The nerve of the positive cone**, in partial-sum coordinates. -/
def nm : SSet.{0} where
  obj P := NMt G P.unop
  map θ := TypeCat.ofHom (NMt.act θ.unop)
  map_id P := by ext a; exact NMt.act_id a
  map_comp θ θ' := by ext a; exact NMt.act_comp θ'.unop θ.unop a

/-- **The nerve of the group.** -/
def ng : SSet.{0} where
  obj P := NGt G P.unop
  map θ := TypeCat.ofHom (NGt.act θ.unop)
  map_id P := by ext b; exact NGt.act_id b
  map_comp θ θ' := by ext b; exact NGt.act_comp θ'.unop θ.unop b

/-- **The nerve of the inclusion `M ↪ G`.** -/
def nmIncl : nm G ⟶ ng G where
  app P := TypeCat.ofHom fun a => ⟨a.1, a.2.2⟩
  naturality _ _ _ := rfl

/-- One outer column `q ↦ nm_p × G^{q+1}` of the comma bisimplicial set. -/
def bisCol (A : SimplexCategory) : SSet.{0} where
  obj Q := NMt G A × Tt G Q.unop
  map ψ := TypeCat.ofHom fun x => (x.1, x.2 ∘ ψ.unop.toOrderHom)
  map_id Q := by ext x <;> rfl
  map_comp ψ ψ' := by ext x <;> rfl

/-- The outer operator. -/
def bisOuter {A B : SimplexCategory} (θ : A ⟶ B) : bisCol G B ⟶ bisCol G A where
  app Q := TypeCat.ofHom fun x => (x.1.act θ, fun j => x.2 j - x.1.1 (θ.toOrderHom 0))
  naturality _ _ _ := rfl

/-- **The comma bisimplicial set** (outer index first). -/
def bis : BisimpSet where
  obj P := bisCol G P.unop
  map θ := bisOuter G θ.unop
  map_id P := by
    ext Q x
    change ((x.1.act (𝟙 P.unop)), fun j => x.2 j - x.1.1 ((𝟙 P.unop : P.unop ⟶ P.unop).toOrderHom 0)) = x
    refine Prod.ext (NMt.act_id x.1) (funext fun j => ?_)
    change x.2 j - x.1.1 ((𝟙 P.unop : P.unop ⟶ P.unop).toOrderHom 0) = x.2 j
    rw [SimplexCategory.id_toOrderHom]; simp [x.1.2.2]
  map_comp θ θ' := by
    ext Q x
    change ((x.1.act (θ'.unop ≫ θ.unop)), fun j => x.2 j - x.1.1 ((θ'.unop ≫ θ.unop).toOrderHom 0)) =
      ((x.1.act θ.unop).act θ'.unop, fun j => (x.2 j - x.1.1 (θ.unop.toOrderHom 0)) -
          (x.1.act θ.unop).1 (θ'.unop.toOrderHom 0))
    refine Prod.ext (NMt.act_comp θ'.unop θ.unop x.1) (funext fun j => ?_)
    change x.2 j - x.1.1 ((θ'.unop ≫ θ.unop).toOrderHom 0) =
      (x.2 j - x.1.1 (θ.unop.toOrderHom 0)) -
        (x.1.1 (θ.unop.toOrderHom (θ'.unop.toOrderHom 0)) - x.1.1 (θ.unop.toOrderHom 0))
    rw [SimplexCategory.comp_toOrderHom]
    simp only [OrderHom.comp_coe, Function.comp_apply]
    abel

/-- The target of `πC`: `nm`, constant in the inner direction. -/
def tC : BisimpSet := nm G ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The target of `πD`: `ng`, constant in the outer direction. -/
def tD : BisimpSet := (Functor.const SimplexCategoryᵒᵖ).obj (ng G)

/-- `πC : (a, b) ↦ a`. -/
def πC : bis G ⟶ tC G where
  app P := { app Q := TypeCat.ofHom fun x => x.1, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- `πD : (a, b) ↦ b - b 0`. -/
def πD : bis G ⟶ tD G where
  app P := { app Q := TypeCat.ofHom fun x => ⟨fun j => x.2 j - x.2 0, sub_self _⟩,
             naturality Q Q' ψ := by
               ext x
               apply Subtype.ext; funext j
               change x.2 (ψ.unop.toOrderHom j) - x.2 (ψ.unop.toOrderHom 0) =
                 (x.2 (ψ.unop.toOrderHom j) - x.2 0) - (x.2 (ψ.unop.toOrderHom 0) - x.2 0)
               abel }
  naturality P P' θ := by
    ext Q x
    apply Subtype.ext; funext j
    change (x.2 j - x.1.1 (θ.unop.toOrderHom 0)) - (x.2 0 - x.1.1 (θ.unop.toOrderHom 0)) = x.2 j - x.2 0
    abel


/-! ### Integral diagonal comparison -/

open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

/-- Integral linearization of a bisimplicial set. -/
abbrev linZ (X : BisimpSet) : BisimplicialObject (ModuleCat.{0} ℤ) :=
  X ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj Cone.Zc)

/-- Integral linearization of a map. -/
abbrev linZMap {X Y : BisimpSet} (f : X ⟶ Y) : linZ X ⟶ linZ Y := Functor.whiskerRight f _

/-- The diagonal of the linearization. -/
def diagLinIsoZ (X : BisimpSet) : diag.obj (linZ X) ≅ diagSSet X ⋙ sigmaConst.obj Cone.Zc :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {Δ Δ'} θ => by
    erw [Category.comp_id, Category.id_comp]
    change (sigmaConst.obj Cone.Zc).map ((X.map θ).app Δ) ≫ (sigmaConst.obj Cone.Zc).map ((X.obj Δ').map θ) =
      (sigmaConst.obj Cone.Zc).map ((X.map θ).app Δ ≫ (X.obj Δ').map θ)
    rw [Functor.map_comp])

/-- The chain-level comparison. -/
def chainLinArrowIsoZ {X Y : BisimpSet} (f : X ⟶ Y) :
    Arrow.mk (F₂.map (linZMap f)) ≅ Arrow.mk (SSet.chainComplexMap (diagSSetMap f) Cone.Zc) :=
  Arrow.isoMk ((alternatingFaceMapComplex _).mapIso (diagLinIsoZ X))
    ((alternatingFaceMapComplex _).mapIso (diagLinIsoZ Y)) (by
      ext n : 1
      simp only [Arrow.mk_hom, HomologicalComplex.comp_f, Functor.mapIso_hom,
        alternatingFaceMapComplex_map_f, diagLinIsoZ]
      erw [Category.comp_id, Category.id_comp]
      rfl)

/-- The inner columns of a map of bisimplicial sets. -/
theorem quasiIso_diagSSetMap_cols {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ p : ℕ, QuasiIso (SSet.chainComplexMap (f.app (op ⦋p⦌)) Cone.Zc)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap f) Cone.Zc) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIsoZ f)).mp (quasiIso_diag_of_columns _ fun p => h p)

/-- The outer rows of a bisimplicial set. -/
abbrev rowSSet (X : BisimpSet) (q : ℕ) : SSet.{0} := X ⋙ (evaluation _ _).obj (op ⦋q⦌)

/-- The outer row maps. -/
abbrev rowMap {X Y : BisimpSet} (f : X ⟶ Y) (q : ℕ) : rowSSet X q ⟶ rowSSet Y q :=
  Functor.whiskerRight f ((evaluation _ _).obj (op ⦋q⦌))

/-- The outer rows of a map of bisimplicial sets. -/
theorem quasiIso_diagSSetMap_rows {X Y : BisimpSet} (f : X ⟶ Y)
    (h : ∀ q : ℕ, QuasiIso (SSet.chainComplexMap (rowMap f q) Cone.Zc)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap f) Cone.Zc) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIsoZ f)).mp (quasiIso_diag_of_rows _ fun q => h q)

/-! ### The cones -/

section Helpers
variable {G}

theorem δ_toOrderHom {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (SimplexCategory.δ i).toOrderHom j = i.succAbove j := rfl

theorem pair_ext {A B : SimplexCategory} {x y : NMt G A × Tt G B} (h1 : x.1.1 = y.1.1) (h2 : x.2 = y.2) :
    x = y := Prod.ext (Subtype.ext h1) h2

theorem monotone_cons_zero {n : ℕ} (f : Fin (n + 1) → G) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    Monotone (Fin.cons (0 : G) f : Fin (n + 2) → G) := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using h0
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    exact hf (@Fin.castSucc_lt_succ _ k).le

end Helpers

/-- The column cone: prepend the identity of `0`. -/
def colCone (A : SimplexCategory) : Cone.ConeData ((πC G).app (op A)) Unit where
  valid _ _ _ := True
  mono := fun _ _ _ _ => trivial
  ex := fun _ => ⟨(), trivial⟩
  face := fun _ _ _ _ _ => trivial
  h _ _ x := (x.1, Fin.cons 0 x.2)
  c _ l := (l, fun _ => 0)
  δ_zero _ _ x _ := pair_ext rfl (funext fun j => by
    change (Fin.cons (0 : G) x.2 : _ → G) ((SimplexCategory.δ 0).toOrderHom j) = x.2 j
    rw [δ_toOrderHom, Fin.succAbove_zero, Fin.cons_succ])
  δ_succ _ _ x i _ := pair_ext rfl (funext fun j => by
    change (Fin.cons (0 : G) x.2 : _ → G) ((SimplexCategory.δ i.succ).toOrderHom j) =
      (Fin.cons (0 : G) (x.2 ∘ (SimplexCategory.δ i).toOrderHom) : _ → G) j
    rw [δ_toOrderHom]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]; rfl)
  δ_one _ x _ := pair_ext rfl (funext fun j => by
    change (Fin.cons (0 : G) x.2 : _ → G) ((SimplexCategory.δ 1).toOrderHom j) = 0
    rw [Subsingleton.elim j 0, δ_toOrderHom]
    rfl)
  π_c _ _ := rfl
  c_valid := fun _ _ => trivial

/-- The cone operator of the rows. -/
def rowH {n q : ℕ} (u : G) (x : (rowSSet (bis G) q) _⦋n⦌) : (rowSSet (bis G) q) _⦋n + 1⦌ :=
  (⟨Fin.cons 0 (fun i => (u ⊔ x.2 0) - x.2 0 + x.1.1 i),
      monotone_cons_zero _ (fun _ _ hij => by gcongr; exact x.1.2.1 hij)
        (by simp [x.1.2.2, le_sup_right]),
      rfl⟩,
    fun j => x.2 j - x.2 0 + (u ⊔ x.2 0))

theorem row_δ {n q : ℕ} (i : Fin (n + 2)) (x : (rowSSet (bis G) q) _⦋n + 1⦌) :
    (rowSSet (bis G) q).δ i x =
      (x.1.act (SimplexCategory.δ i), fun j => x.2 j - x.1.1 ((SimplexCategory.δ i).toOrderHom 0)) := rfl

theorem rowH_fst {n q : ℕ} (u : G) (x : (rowSSet (bis G) q) _⦋n⦌) (i : Fin (n + 2)) :
    (rowH G u x).1.1 i = (Fin.cons (0 : G) (fun i => (u ⊔ x.2 0) - x.2 0 + x.1.1 i) : Fin (n + 2) → G) i := rfl

theorem rowH_snd {n q : ℕ} (u : G) (x : (rowSSet (bis G) q) _⦋n⦌) (j : Fin (q + 1)) :
    (rowH G u x).2 j = x.2 j - x.2 0 + (u ⊔ x.2 0) := rfl

theorem row_δ_fst {n q : ℕ} (i : Fin (n + 2)) (x : (rowSSet (bis G) q) _⦋n + 1⦌) (j : Fin (n + 1)) :
    ((rowSSet (bis G) q).δ i x).1.1 j = x.1.1 (i.succAbove j) - x.1.1 (i.succAbove 0) := rfl

theorem row_δ_snd {n q : ℕ} (i : Fin (n + 2)) (x : (rowSSet (bis G) q) _⦋n + 1⦌) (j : Fin (q + 1)) :
    ((rowSSet (bis G) q).δ i x).2 j = x.2 j - x.1.1 (i.succAbove 0) := rfl

/-- **The row cone**: prepend an upper bound of the arrow `F(c₀) → d₀`. -/
def rowCone (q : ℕ) : Cone.ConeData (π := (rowMap (πD G) q : rowSSet (bis G) q ⟶ Cone.cst (NGt G ⦋q⦌))) G where
  valid u _ x := x.2 0 ≤ u
  mono := fun huv _ _ hx => hx.trans huv
  ex := fun x => ⟨x.2 0, le_rfl⟩
  face := fun u _ x i hx => by
    change x.2 0 - x.1.1 (i.succAbove 0) ≤ u
    exact (sub_le_self _ (NMt.nonneg x.1 _)).trans hx
  h u _ x := rowH G u x
  c u l := (⟨fun _ => 0, fun _ _ _ => le_rfl, rfl⟩, fun j => l.1 j + u)
  δ_zero u n x hx := by
    have hs : u ⊔ x.2 0 = u := sup_eq_left.2 hx
    refine pair_ext (funext fun i => ?_) (funext fun j => ?_)
    · rw [row_δ_fst, rowH_fst, rowH_fst, Fin.succAbove_zero, Fin.cons_succ, Fin.cons_succ, x.1.2.2]
      abel
    · rw [row_δ_snd, rowH_snd, rowH_fst, Fin.succAbove_zero, Fin.cons_succ, x.1.2.2]
      abel
  δ_succ u n x i hx := by
    have hs : u ⊔ x.2 0 = u := sup_eq_left.2 hx
    have hx' : x.2 0 - x.1.1 (i.succAbove 0) ≤ u := (sub_le_self _ (NMt.nonneg x.1 _)).trans hx
    have hs' : u ⊔ (x.2 0 - x.1.1 (i.succAbove 0)) = u := sup_eq_left.2 hx'
    refine pair_ext (funext fun j => ?_) (funext fun k => ?_)
    · rw [row_δ_fst, rowH_fst, rowH_fst, rowH_fst, Fin.succ_succAbove_zero, Fin.cons_zero, sub_zero]
      refine Fin.cases ?_ (fun t => ?_) j
      · simp
      · rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ, row_δ_snd, row_δ_fst, hs, hs']
        abel
    · rw [row_δ_snd, rowH_snd, rowH_snd, rowH_fst, Fin.succ_succAbove_zero, Fin.cons_zero, sub_zero,
        row_δ_snd, row_δ_snd, hs, hs']
      abel
  δ_one u x hx := by
    have hs : u ⊔ x.2 0 = u := sup_eq_left.2 hx
    refine pair_ext (funext fun j => ?_) (funext fun k => ?_)
    · rw [row_δ_fst, Subsingleton.elim j 0, sub_self]
    · rw [row_δ_snd, rowH_snd, rowH_fst, hs]
      change _ - (Fin.cons (0 : G) _ : Fin 2 → G) ((1 : Fin 2).succAbove 0) = (x.2 k - x.2 0) + u
      rw [show (1 : Fin 2).succAbove 0 = 0 from rfl, Fin.cons_zero, sub_zero]
  π_c u l := Subtype.ext (funext fun j => by
    change (l.1 j + u) - (l.1 0 + u) = l.1 j
    rw [l.2]; abel)
  c_valid := fun {u v} huv l => by
    change l.1 0 + u ≤ v
    rw [l.2, zero_add]; exact huv

/-! ### The section and the comparison -/

/-- The section `a ↦ (a, a)`. -/
def sec : nm G ⟶ diagSSet (bis G) where
  app P := TypeCat.ofHom fun a => (a, a.1)
  naturality _ _ _ := rfl

/-- `nm ≅ diag (tC)`, identity components. -/
def eC : nm G ⟶ diagSSet (tC G) where
  app P := 𝟙 _
  naturality _ _ _ := rfl

/-- `ng ≅ diag (tD)`, identity components. -/
def eD : ng G ⟶ diagSSet (tD G) where
  app P := 𝟙 _
  naturality _ _ _ := rfl

instance : IsIso (eC G) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (eC G) (fun _ => inferInstanceAs (IsIso (𝟙 _)))
instance : IsIso (eD G) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (eD G) (fun _ => inferInstanceAs (IsIso (𝟙 _)))

theorem sec_πC : sec G ≫ diagSSetMap (πC G) = eC G := rfl

theorem sec_πD : sec G ≫ diagSSetMap (πD G) = nmIncl G ≫ eD G := by
  ext P a
  apply Subtype.ext; funext j
  change a.1 j - a.1 0 = a.1 j
  rw [a.2.2, sub_zero]

/-- **The nerve of the positive cone of a lattice-ordered group is integrally homologous to the nerve of
the group**: `nmIncl G` induces a quasi-isomorphism of integral chains. -/
theorem quasiIso_nmIncl : QuasiIso (SSet.chainComplexMap (nmIncl G) Cone.Zc) := by
  have hA : QuasiIso (SSet.chainComplexMap (diagSSetMap (πC G)) Cone.Zc) :=
    quasiIso_diagSSetMap_cols _ fun p => Cone.quasiIso_chainComplexMap_of_cone (colCone G ⦋p⦌)
  have hB : QuasiIso (SSet.chainComplexMap (diagSSetMap (πD G)) Cone.Zc) :=
    quasiIso_diagSSetMap_rows _ fun q => Cone.quasiIso_chainComplexMap_of_cone (rowCone G q)
  have F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Cone.Zc
  have hsec : QuasiIso (SSet.chainComplexMap (sec G) Cone.Zc) := by
    have : QuasiIso (SSet.chainComplexMap (sec G) Cone.Zc ≫ SSet.chainComplexMap (diagSSetMap (πC G)) Cone.Zc) := by
      rw [← Functor.map_comp, sec_πC]; infer_instance
    exact quasiIso_of_comp_right _ (SSet.chainComplexMap (diagSSetMap (πC G)) Cone.Zc)
  have : QuasiIso (SSet.chainComplexMap (nmIncl G) Cone.Zc ≫ SSet.chainComplexMap (eD G) Cone.Zc) := by
    rw [← Functor.map_comp, ← sec_πD, Functor.map_comp]; infer_instance
  exact quasiIso_of_comp_right _ (SSet.chainComplexMap (eD G) Cone.Zc)

end StableAdams.ConnectiveComplexKTheory.HZ.ConeBar
