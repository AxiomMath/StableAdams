module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovQuotient
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.StrictlyProZero
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.TowerAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Postnikov induction step for homotopy limits of simplicial modules

For a simplicial module `G` and `n : ℕ` let `T(n) = truncSub G n`. Between `T(n+1) ⊆ T(n)` sits
`bdSub G n`: the simplices of `T(n)` all of whose `(n+1)`-dimensional faces are Moore boundaries.

* `mem_truncSub_of_faces`: a simplex of dimension `> n` all of whose faces lie in `T(n)` lies in
  `T(n)` (every map `[k] ⟶ [m+1]` with `k ≤ n` factors through a coface).
* `bdQ G n = G / bdSub G n`, with `aMap : postQ G (n+1) ⟶ bdQ G n` and `bMap : bdQ G n ⟶ postQ G n`.
* **`mooreAcyclic_kerS_aMap`**: the kernel `bdSub/T(n+1)` of `aMap` is Moore-acyclic.
* **`kerDiag_bDiag_map_eq_zero`**: the kernel `T(n)/bdSub` of `bMap` is killed by every map `g` of
  the diagram with `H_{n+1}(K g) = 0`.
* `holimM_acyclic_of_objectwise`: objectwise acyclic diagrams have acyclic `holimM`.
* **`holimM_postDiag_succ`**: over a thin cofiltered index, if `holimM (postDiag K n)` is acyclic and
  `H_{n+1}(K)` is pro-zero, then `holimM (postDiag K (n+1))` is acyclic.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
  SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R]

section single

variable (G : SimplicialObject (ModuleCat.{w} R)) (n : ℕ)

/-- **Faces in `T(n)` force membership in `T(n)` above dimension `n`.** -/
lemma mem_truncSub_of_faces {m : ℕ} (hnm : n ≤ m) (x : G _⦋m + 1⦌)
    (hx : ∀ i : Fin (m + 2), (G.δ i).hom x ∈ truncSub G n (op ⦋m⦌)) :
    x ∈ truncSub G n (op ⦋m + 1⦌) := by
  intro k hk φ
  have hns : ¬ Function.Surjective φ.unop.toOrderHom := fun h => by
    have := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i, θ', hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective φ.unop hns
  have hφ : φ = (SimplexCategory.δ i).op ≫ θ'.op := by
    rw [← op_comp, ← hθ]; rfl
  rw [hφ, G.map_comp]
  exact hx i k hk θ'.op

lemma eq_zero_of_mem_truncSub {m : ℕ} (hm : m ≤ n) {x : G _⦋m⦌} (hx : x ∈ truncSub G n (op ⦋m⦌)) :
    x = 0 := by
  have := hx m hm (𝟙 _)
  rwa [G.map_id] at this

/-- **The simplices of `T(n)` whose `(n+1)`-faces are Moore boundaries.** -/
def bdSub (m : SimplexCategoryᵒᵖ) : Submodule R (G.obj m) where
  carrier := {x | x ∈ truncSub G n m ∧ ∀ φ : m ⟶ op ⦋n + 1⦌, ∃ v : G _⦋n + 2⦌,
    (∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0) ∧ (G.δ 0).hom v = (G.map φ).hom x}
  add_mem' {x y} hx hy := ⟨(truncSub G n m).add_mem hx.1 hy.1, fun φ => by
    obtain ⟨v, hv, hv0⟩ := hx.2 φ
    obtain ⟨v', hv', hv0'⟩ := hy.2 φ
    exact ⟨v + v', fun i => by rw [map_add, hv, hv', add_zero], by rw [map_add, map_add, hv0, hv0']⟩⟩
  zero_mem' := ⟨(truncSub G n m).zero_mem, fun φ => ⟨0, fun _ => map_zero _, by rw [map_zero, map_zero]⟩⟩
  smul_mem' c x hx := ⟨(truncSub G n m).smul_mem c hx.1, fun φ => by
    obtain ⟨v, hv, hv0⟩ := hx.2 φ
    exact ⟨c • v, fun i => by rw [map_smul, hv, smul_zero], by rw [map_smul, map_smul, hv0]⟩⟩

lemma map_mem_bdSub {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') {x : G.obj m} (hx : x ∈ bdSub G n m) :
    (G.map θ).hom x ∈ bdSub G n m' :=
  ⟨map_mem_truncSub G n θ hx.1, fun φ => by
    obtain ⟨v, hv, hv0⟩ := hx.2 (θ ≫ φ)
    refine ⟨v, hv, hv0.trans ?_⟩
    rw [G.map_comp]; rfl⟩

lemma truncSub_succ_le_bdSub (m : SimplexCategoryᵒᵖ) : truncSub G (n + 1) m ≤ bdSub G n m :=
  fun x hx => ⟨truncSub_succ_le G n m hx, fun φ =>
    ⟨0, fun _ => map_zero _, by rw [map_zero, hx (n + 1) le_rfl φ]⟩⟩

lemma bdSub_le_truncSub (m : SimplexCategoryᵒᵖ) : bdSub G n m ≤ truncSub G n m := fun _ hx => hx.1

/-- The intermediate quotient. -/
def bdQ : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (G.obj m ⧸ bdSub G n m)
  map θ := ModuleCat.ofHom ((bdSub G n _).mapQ (bdSub G n _) (G.map θ).hom
    fun _ hx => map_mem_bdSub G n θ hx)
  map_id m := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((G.map (𝟙 m)).hom y) = Submodule.Quotient.mk y
    rw [G.map_id]; rfl
  map_comp θ θ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((G.map (θ ≫ θ')).hom y) =
      Submodule.Quotient.mk ((G.map θ').hom ((G.map θ).hom y))
    rw [G.map_comp]; rfl

/-- `postQ G (n+1) ⟶ bdQ G n`. -/
def aMap : postQ G (n + 1) ⟶ bdQ G n where
  app m := ModuleCat.ofHom ((truncSub G (n + 1) m).mapQ (bdSub G n m) LinearMap.id
    fun x hx => truncSub_succ_le_bdSub G n m hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- `bdQ G n ⟶ postQ G n`. -/
def bMap : bdQ G n ⟶ postQ G n where
  app m := ModuleCat.ofHom ((bdSub G n m).mapQ (truncSub G n m) LinearMap.id
    fun x hx => bdSub_le_truncSub G n m hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

lemma aMap_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((aMap G n).app m).hom :=
  fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩

lemma bMap_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((bMap G n).app m).hom :=
  fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- Every `(n+1)`-face of a boundary cycle lifted to dimension `n+2` is a boundary. -/
lemma bdSub_of_normalized (v : G _⦋n + 2⦌) (hv : ∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0)
    (hx : (G.δ 0).hom v ∈ bdSub G n (op ⦋n + 1⦌)) : v ∈ bdSub G n (op ⦋n + 2⦌) := by
  refine ⟨mem_truncSub_of_faces G n (Nat.le_succ n) v fun i => ?_, fun φ => ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact hx.1
    · rw [hv i]; exact (truncSub G n _).zero_mem
  · have hns : ¬ Function.Surjective φ.unop.toOrderHom := fun h => by
      have := Fintype.card_le_of_surjective _ h
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨i, θ', hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective φ.unop hns
    have hφ : φ = (SimplexCategory.δ i).op ≫ θ'.op := by
      rw [← op_comp, ← hθ]; rfl
    rw [hφ, G.map_comp]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact hx.2 θ'.op
    · change ∃ w : G _⦋n + 2⦌, _ ∧ (G.δ 0).hom w = (G.map θ'.op).hom ((G.δ i.succ).hom v)
      rw [hv i, map_zero]
      exact ⟨0, fun _ => map_zero _, map_zero _⟩

/-- **The kernel of `aMap` is Moore-acyclic.** -/
theorem mooreAcyclic_kerS_aMap : MooreAcyclic (kerS (aMap G n)) := by
  have hmem : ∀ {m} (y : (kerS (aMap G n)).obj m), ∃ x : G.obj m, x ∈ bdSub G n m ∧
      (Submodule.Quotient.mk x : (postQ G (n + 1)).obj m) = y.1 := fun y => by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.1
    refine ⟨x, ?_, hx⟩
    have := y.2
    rw [LinearMap.mem_ker, ← hx] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  have hzero : ∀ {m} (y : (kerS (aMap G n)).obj m) (x : G.obj m),
      x ∈ truncSub G (n + 1) m → (Submodule.Quotient.mk x : (postQ G (n + 1)).obj m) = y.1 → y = 0 :=
    fun y x hx hxy => Subtype.ext (hxy.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hx))
  refine ⟨fun y => ⟨0, map_zero _, ?_⟩, fun k y hy => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hmem y
    have hx0 : x ∈ truncSub G (n + 1) _ := by
      rw [eq_zero_of_mem_truncSub G n (Nat.zero_le n) hx.1]
      exact (truncSub G (n + 1) _).zero_mem
    rw [map_zero, hzero y x hx0 hxy]
  · obtain ⟨x, hx, hxy⟩ := hmem y
    have hface : ∀ i : Fin (k + 2), (G.δ i).hom x ∈ truncSub G (n + 1) (op ⦋k⦌) := fun i => by
      have h : ((postQ G (n + 1)).δ i).hom y.1 = 0 := congrArg Subtype.val (hy i)
      rw [← hxy] at h
      change (Submodule.Quotient.mk ((G.δ i).hom x) : (postQ G (n + 1)).obj _) = 0 at h
      exact (Submodule.Quotient.mk_eq_zero _).1 h
    rcases lt_trichotomy (k + 1) (n + 1) with hlt | heq | hgt
    · refine ⟨0, fun _ => map_zero _, ?_⟩
      have hx0 : x ∈ truncSub G (n + 1) _ := by
        rw [eq_zero_of_mem_truncSub G n (by omega) hx.1]
        exact (truncSub G (n + 1) _).zero_mem
      rw [map_zero, hzero y x hx0 hxy]
    · obtain rfl : k = n := by omega
      obtain ⟨v, hv, hv0''⟩ := hx.2 (𝟙 _)
      have hv0 : (G.δ 0).hom v = x := by rw [hv0'', G.map_id]; rfl
      have hvb : v ∈ bdSub G k (op ⦋k + 2⦌) := bdSub_of_normalized G k v hv (hv0 ▸ hx)
      refine ⟨⟨Submodule.Quotient.mk v, (Submodule.Quotient.mk_eq_zero _).2 hvb⟩, fun i => ?_, ?_⟩
      · apply Subtype.ext
        change (Submodule.Quotient.mk ((G.δ i.succ).hom v) : (postQ G (k + 1)).obj _) = 0
        rw [hv i]; rfl
      · apply Subtype.ext
        change (Submodule.Quotient.mk ((G.δ 0).hom v) : (postQ G (k + 1)).obj _) = y.1
        rw [hv0, hxy]
    · refine ⟨0, fun _ => map_zero _, ?_⟩
      rw [map_zero, hzero y x (mem_truncSub_of_faces G (n + 1) (by omega) x hface) hxy]

end single

section functorial

variable {A B : SimplicialObject (ModuleCat.{w} R)} (n : ℕ)

lemma map_mem_truncSub_of_hom (f : A ⟶ B) {m : SimplexCategoryᵒᵖ} {x : A.obj m}
    (hx : x ∈ truncSub A n m) : (f.app m).hom x ∈ truncSub B n m := fun k hk φ => by
  change (f.app m ≫ B.map φ).hom x = 0
  rw [← f.naturality]
  change (f.app _).hom ((A.map φ).hom x) = 0
  rw [hx k hk φ, map_zero]

lemma map_mem_bdSub_of_hom (f : A ⟶ B) {m : SimplexCategoryᵒᵖ} {x : A.obj m}
    (hx : x ∈ bdSub A n m) : (f.app m).hom x ∈ bdSub B n m :=
  ⟨map_mem_truncSub_of_hom n f hx.1, fun φ => by
    obtain ⟨v, hv, hv0⟩ := hx.2 φ
    refine ⟨(f.app _).hom v, fun i => by rw [app_δ_apply, hv i, map_zero], ?_⟩
    rw [app_δ_apply, hv0, app_map_apply]⟩

/-- Functoriality of the intermediate quotient. -/
def bdMap (f : A ⟶ B) : bdQ A n ⟶ bdQ B n where
  app m := ModuleCat.ofHom ((bdSub A n m).mapQ (bdSub B n m) (f.app m).hom
    fun _ hx => map_mem_bdSub_of_hom n f hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((f.app m').hom ((A.map θ).hom y)) =
      Submodule.Quotient.mk ((B.map θ).hom ((f.app m).hom y))
    rw [app_map_apply]

end functorial

section diagram

variable {J : Type u₁} [Category.{v₁} J] (K : J ⥤ SimplicialObject (ModuleCat.{w} R)) (n : ℕ)

/-- The intermediate quotient diagram. -/
def bdDiag : J ⥤ SimplicialObject (ModuleCat.{w} R) where
  obj j := bdQ (K.obj j) n
  map g := bdMap n (K.map g)
  map_id j := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((K.map (𝟙 j)).app m).hom y) = Submodule.Quotient.mk y
    rw [K.map_id]; rfl
  map_comp g g' := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((K.map (g ≫ g')).app m).hom y) =
      Submodule.Quotient.mk (((K.map g').app m).hom (((K.map g).app m).hom y))
    rw [K.map_comp]; rfl

/-- The diagram version of `aMap`. -/
def aDiag : postDiag K (n + 1) ⟶ bdDiag K n where
  app j := aMap (K.obj j) n
  naturality j j' g := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- The diagram version of `bMap`. -/
def bDiag : bdDiag K n ⟶ postDiag K n where
  app j := bMap (K.obj j) n
  naturality j j' g := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- **The kernel of `bMap` is killed by the maps that kill `H_{n+1}`.** -/
theorem kerDiag_bDiag_map_eq_zero {j j' : J} (g : j' ⟶ j)
    (hg : ∀ c : (moore (K.obj j')).homology (n + 1), Hm (K.map g) (n + 1) c = 0) :
    (kerDiag (bDiag K n)).map g = 0 := by
  ext m y : 3
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.1
  have hxT : x ∈ truncSub (K.obj j') n m := by
    have := y.2
    rw [LinearMap.mem_ker, ← hx] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  apply Subtype.ext
  change ((bdMap n (K.map g)).app m).hom y.1 = 0
  rw [← hx]
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨map_mem_truncSub_of_hom n (K.map g) hxT, fun φ => ?_⟩
  let z := ((K.obj j').map φ).hom x
  have hz : ∀ i : Fin (n + 2), ((K.obj j').δ i).hom z = 0 := fun i =>
    eq_zero_of_mem_truncSub (K.obj j') n le_rfl
      (map_mem_truncSub (K.obj j') n _ (map_mem_truncSub (K.obj j') n φ hxT))
  have h := hg (clsOf _ z hz)
  rw [homologyMap_clsOf _ z hz (cyc_map _ hz), ← clsOf_zero] at h
  obtain ⟨v, hv, hv0⟩ := (clsOf_eq_iff _ _ _ _).1 h
  refine ⟨v, hv, ?_⟩
  rw [hv0, sub_zero, app_map_apply]

end diagram

section holim

variable {J : Type u₁} [Category.{v₁} J]

/-- The zero simplicial module. -/
def zeroSM : SimplicialObject (ModuleCat.{w} R) := (Functor.const _).obj (ModuleCat.of R PUnit.{w + 1})

lemma mooreAcyclic_of_subsingleton (G : SimplicialObject (ModuleCat.{w} R))
    (h : ∀ m, Subsingleton (G.obj m)) : MooreAcyclic G :=
  ⟨fun _ => ⟨0, map_zero _, (h _).elim _ _⟩,
   fun _ _ _ => ⟨0, fun _ => map_zero _, (h _).elim _ _⟩⟩

/-- **Objectwise acyclic diagrams have acyclic homotopy limits.** -/
theorem holimM_acyclic_of_objectwise (F : J ⥤ SimplicialObject (ModuleCat.{w} R))
    (hF : ∀ j, MooreAcyclic (F.obj j)) : MooreAcyclic ((holimM R J).obj F) := by
  let Z : J ⥤ SimplicialObject (ModuleCat.{w} R) := (Functor.const J).obj zeroSM
  let α : F ⟶ Z :=
    { app := fun j => { app := fun m => ModuleCat.ofHom (0 : (F.obj j).obj m →ₗ[R] PUnit.{w + 1}) }
      naturality := fun _ _ _ => rfl }
  have hZsub : ∀ m, Subsingleton (((holimM R J).obj Z).obj m) := fun m =>
    ⟨fun s t => Subtype.ext (funext fun j => funext fun l => funext fun x =>
      ULift.ext (Subsingleton.elim (α := PUnit.{w + 1}) _ _))⟩
  have hZ := (mooreAcyclic_iff_subsingleton _).1 (mooreAcyclic_of_subsingleton _ hZsub)
  have hiso := holimM_homology_isIso_of_objectwise α fun j k => by
    rw [ConcreteCategory.isIso_iff_bijective]
    have h1 := (mooreAcyclic_iff_subsingleton _).1 (hF j) k
    have h2 := (mooreAcyclic_iff_subsingleton _).1
      (mooreAcyclic_of_subsingleton (zeroSM (R := R)) fun _ => (inferInstance : Subsingleton PUnit.{w + 1})) k
    exact ⟨fun a b _ => h1.elim a b, fun b => ⟨0, h2.elim _ _⟩⟩
  rw [mooreAcyclic_iff_subsingleton]
  intro k
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 (hiso k)
  exact ⟨fun c c' => hb.1 ((hZ k).elim _ _)⟩

variable [Quiver.IsThin J] [IsCofiltered J] {K : J ⥤ SimplicialObject (ModuleCat.{w} R)} {n : ℕ}

/-- **The Postnikov induction step.** -/
theorem holimM_postDiag_succ (hn : MooreAcyclic ((holimM R J).obj (postDiag K n)))
    (hz : ProZero K (n + 1)) : MooreAcyclic ((holimM R J).obj (postDiag K (n + 1))) := by
  have hb : MooreAcyclic ((holimM R J).obj (kerDiag (bDiag K n))) :=
    mooreAcyclic_of_strictProZero _ fun j => by
      obtain ⟨j', g, hg⟩ := hz j
      exact ⟨j', g, kerDiag_bDiag_map_eq_zero K n g hg⟩
  have hQ : MooreAcyclic ((holimM R J).obj (bdDiag K n)) :=
    holimM_acyclic_of_ses (bDiag K n) (fun j m => bMap_surjective (K.obj j) n m) hn hb
  exact holimM_acyclic_of_ses (aDiag K n) (fun j m => aMap_surjective (K.obj j) n m) hQ
    (holimM_acyclic_of_objectwise _ fun j => mooreAcyclic_kerS_aMap (K.obj j) n)

end holim

end HolimTot

end StableAdams.EtaleHomotopyType
