module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Category

@[expose] public section

/-!
# Reconstructing an actual Γ-space with rigid sections from a `RigC`-diagram

A **`PtDiag`** is a diagram `F : RigC ⥤ sSet` whose value at `(𝟎, 0, 𝟎)` is a point. It determines an actual Matrix GammaSpaceRigidSections
object **`PtDiag.toObj`**:

* `E(𝐧)_K = Σ_J F(𝐧, J, 𝐧)_K` with grade `J` (`Tot`, `GG`), the action of `d : 𝐦 → 𝐧` given by the full-fibre maps
  `actC d J` (`actS`, functorial by `actC_id`, `actC_comp`), basepoint the image of the point under `𝟎 → 𝐧` (`bpT`),
  reduced at `𝟎` (`reduced`);
* sections `E_I^S(𝐧) = F(𝐧, I, S)`, embeddings `F(incl)` (split by `F(retr)`, `mono_emb'`), full section the fibre
  (`emb_full_toFull`, `toFull_emb`), lifts `F(liftC)` (`lift_emb'`, raising/lowering from `rig_raise`, `rig_lower`).

A natural transformation gives an actual `RigSHom` (`homOf`, `homOf_id`, `homOf_comp`), with the given section maps.
For `A : RigSObj` the diagram `psiD A = Ψ A` has a natural map **`Unit.unitHom A : A → (psiD A).toObj`** which is the
identity on every rigid section (`unitHom_natural`).
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

/-- The zero vector on `𝟎`. -/
abbrev vec00 : Vec 0 := ⟨fun _ => 0, rfl⟩

/-- The object `(𝟎, 0, 𝟎)`. -/
abbrev o0 : RigC.{u} := RigC.mk ⟨0, vec00, fullRS 0⟩

instance : Subsingleton (Vec 0) := ⟨fun a b => Subtype.ext (funext fun x => by
  rw [show x = 0 from Subsingleton.elim _ _, a.2, b.2])⟩

/-- A `RigC.{u}`-diagram whose value at `(𝟎, 0, 𝟎)` is a point. -/
structure PtDiag where
  F : RigC.{u} ⥤ SSet.{u}
  pt : (F.obj o0) _⦋0⦌
  sub : ∀ K, Subsingleton ((F.obj o0).obj K)

namespace PtDiag

variable (D : PtDiag)

/-- The basepoint at simplicial level `K`. -/
def bp (K : SimplexCategoryᵒᵖ) : (D.F.obj o0).obj K :=
  (D.F.obj o0).map ((SimplexCategory.isTerminalZero.from K.unop).op) D.pt

/-- The full fibre `(𝐧, J, 𝐧)`. -/
abbrev full (n : ℕ) (J : Vec n) : SSet.{u} := D.F.obj (RigC.mk ⟨n, J, fullRS n⟩)

/-- Simplices of the reconstructed `E(𝐧)`: a grade and a simplex of its full fibre. -/
abbrev Tot (n : ℕ) (K : SimplexCategoryᵒᵖ) : Type u := Σ J : Vec n, (D.full n J).obj K

/-- The action of a based map on simplices of `E`. -/
def actS {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ) (s : D.Tot m K) : D.Tot n K :=
  ⟨MonoidGamma.push d s.1, (D.F.map (actC d s.1)).app K s.2⟩

theorem sigma_eqToHom {n : ℕ} {J J' : Vec n} (e : J = J') (K : SimplexCategoryᵒᵖ) (x : (D.full n J).obj K) :
    (⟨J', (D.F.map (eqToHom (congrArg (fun J => RigC.mk ⟨n, J, fullRS n⟩) e))).app K x⟩ : D.Tot n K) = ⟨J, x⟩ := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

theorem actS_id (m : ℕ) (K : SimplexCategoryᵒᵖ) (s : D.Tot m K) : D.actS (𝟙 _) K s = s := by
  rcases s with ⟨J, x⟩
  unfold actS
  rw [actC_id]
  exact D.sigma_eqToHom (MonoidGamma.push_id J).symm K x

theorem actS_comp {k m n : ℕ} (d : FinPt.of k ⟶ FinPt.of m) (d' : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    (s : D.Tot k K) : D.actS (d ≫ d') K s = D.actS d' K (D.actS d K s) := by
  rcases s with ⟨J, x⟩
  unfold actS
  dsimp only
  rw [← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp, actC_comp, CategoryTheory.Functor.map_comp,
    NatTrans.comp_app_apply]
  exact (D.sigma_eqToHom (MonoidGamma.push_comp d d' J) K _).symm

theorem actS_natural {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (s : D.Tot m K) :
    D.actS d L ⟨s.1, (D.full m s.1).map θ s.2⟩ = ⟨(D.actS d K s).1, (D.full n (D.actS d K s).1).map θ (D.actS d K s).2⟩ := by
  unfold actS
  dsimp only
  rw [← NatTrans.naturality_apply]

/-- The basepoint of `E(𝐧)` at level `K`. -/
def bpT (n : ℕ) (K : SimplexCategoryᵒᵖ) : D.Tot n K := D.actS (FinPt.fromZero (FinPt.of n)) K ⟨vec00, D.bp K⟩

theorem bp_map {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : (D.F.obj o0).map θ (D.bp K) = D.bp L :=
  @Subsingleton.elim _ (D.sub L) _ _

theorem map_bpT (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    (⟨(D.bpT n K).1, (D.full n (D.bpT n K).1).map θ (D.bpT n K).2⟩ : D.Tot n L) = D.bpT n L := by
  unfold bpT actS
  dsimp only
  rw [← NatTrans.naturality_apply]
  exact congrArg (fun x => (⟨_, (D.F.map (actC (FinPt.fromZero (FinPt.of n)) vec00)).app L x⟩ : D.Tot n L))
    (D.bp_map θ)

theorem actS_bpT {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ) :
    D.actS d K (D.bpT m K) = D.bpT n K := by
  unfold bpT
  rw [← D.actS_comp, FinPt.hom_zero_ext (FinPt.fromZero (FinPt.of m) ≫ d) (FinPt.fromZero (FinPt.of n))]

/-- The pointed simplicial set `E(𝐧)`. -/
def Eobj (n : ℕ) : PtSSet.{u} where
  obj K := ⟨D.Tot n K, D.bpT n K⟩
  map θ := ⟨fun s => ⟨s.1, (D.full n s.1).map θ s.2⟩, D.map_bpT n θ⟩
  map_id K := Pointed.Hom.ext (funext fun s => by
    rcases s with ⟨J, x⟩
    change (⟨J, (D.full n J).map (𝟙 K) x⟩ : D.Tot n K) = ⟨J, x⟩
    rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp θ θ' := Pointed.Hom.ext (funext fun s => by
    rcases s with ⟨J, x⟩
    change (⟨J, (D.full n J).map (θ ≫ θ') x⟩ : D.Tot n _) = ⟨J, (D.full n J).map θ' ((D.full n J).map θ x)⟩
    rw [CategoryTheory.Functor.map_comp]; rfl)

/-- The action of a based map. -/
def Emap {X Y : FinPt} (d : X ⟶ Y) : D.Eobj X.n ⟶ D.Eobj Y.n where
  app K := ⟨D.actS d K, D.actS_bpT d K⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun s => D.actS_natural d θ s)

/-- **The reconstructed functor** `E : FinPt ⥤ PtSSet`. -/
def Efun : FinPt ⥤ PtSSet.{u} where
  obj X := D.Eobj X.n
  map d := D.Emap d
  map_id X := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun s => D.actS_id X.n K s))
  map_comp d d' := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun s => D.actS_comp d d' K s))

theorem reduced : IsReduced (D.Efun) := fun K => ⟨fun a b => by
  rcases a with ⟨J₁, x₁⟩
  rcases b with ⟨J₂, x₂⟩
  obtain rfl : J₁ = vec00 := Subsingleton.elim _ _
  obtain rfl : J₂ = vec00 := Subsingleton.elim _ _
  rw [@Subsingleton.elim _ (D.sub K) x₁ x₂]⟩

/-- **The reconstructed graded Γ-space.** -/
def GG : GradedGamma.{u} where
  E := ⟨D.Efun, D.reduced⟩
  grade _ _ s := s.1
  grade_map _ _ _ _ _ := rfl
  grade_act _ _ _ := rfl

/-- The rigid-subset diagram of `RigC.{u}`-objects at `(𝐧, I)`. -/
def rigF (n : ℕ) (I : Vec n) : RS n ⥤ RigC.{u} where
  obj U := RigC.mk ⟨n, I, U⟩
  map g := rigC I g
  map_id U := rig_id I U
  map_comp g h := (rig_comp I g h).symm

/-- The embedding of a section into the grading fibre. -/
def emb (n : ℕ) (I : Vec n) (S : RS n) : D.F.obj (RigC.mk ⟨n, I, S⟩) ⟶ D.GG.fiber n I where
  app K := TypeCat.ofHom fun x => ⟨⟨I, (D.F.map (rigC I (incl (le_fullRS n S)))).app K x⟩, rfl⟩
  naturality K L θ := by
    ext x
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    exact NatTrans.naturality_apply (D.F.map (rigC I (incl (le_fullRS n S)))) θ x

/-- The grading fibre back to the full section. -/
def toFull (n : ℕ) (I : Vec n) : D.GG.fiber n I ⟶ D.full n I where
  app K := TypeCat.ofHom fun x => (D.F.map (eqToHom (congrArg (fun J => RigC.mk ⟨n, J, fullRS n⟩) x.2))).app K x.1.2
  naturality K L θ := by
    ext x
    exact NatTrans.naturality_apply (D.F.map (eqToHom (congrArg (fun J => RigC.mk ⟨n, J, fullRS n⟩) x.2))) θ x.1.2

theorem emb_toFull (n : ℕ) (I : Vec n) (S : RS n) :
    D.emb n I S ≫ D.toFull n I = D.F.map (rigC I (incl (le_fullRS n S))) := by
  ext K x
  change (D.F.map (eqToHom rfl)).app K _ = _
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

theorem toFull_emb (n : ℕ) (I : Vec n) : D.toFull n I ≫ D.emb n I (fullRS n) = 𝟙 _ := by
  ext K x
  rcases x with ⟨⟨J, y⟩, h⟩
  change J = I at h
  subst h
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
  change (D.F.map (rigC J (incl (le_fullRS n (fullRS n))))).app K ((D.F.map (eqToHom rfl)).app K y) = y
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, show incl (le_fullRS n (fullRS n)) = 𝟙 (fullRS n) from
    RigidSubset.hom_ext rfl, rig_id, CategoryTheory.Functor.map_id]
  rfl

theorem incl_full_eq (n : ℕ) : (incl (le_fullRS n (fullRS n)) : fullRS n ⟶ fullRS n) = 𝟙 _ := RigidSubset.hom_ext rfl

theorem incl_comp_incl {n : ℕ} {S T W : RS n} (h₁ : S.carrier ⊆ T.carrier) (h₂ : T.carrier ⊆ W.carrier) :
    (incl h₁ : S ⟶ T) ≫ incl h₂ = incl (h₁.trans h₂) := RigidSubset.hom_ext (Finset.inter_eq_left.2 h₁)

theorem lift_incl_full {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    liftC d I U ≫ rigC _ (incl (le_fullRS n _)) = rigC I (incl (le_fullRS m U)) ≫ actC d I := by
  unfold actC
  rw [← Category.assoc, rig_raise, Category.assoc, rig_comp]
  congr 2
  exact RigidSubset.hom_ext (Finset.inter_eq_left.2 (by exact rigidImage_mono (le_fullRS m U))).symm

theorem mono_emb' (n : ℕ) (I : Vec n) (S : RS n) : Mono (D.emb n I S) := by
  have h : D.emb n I S ≫ D.toFull n I ≫ D.F.map (rigC I (retr (le_fullRS n S))) = 𝟙 _ := by
    rw [← Category.assoc, emb_toFull, ← CategoryTheory.Functor.map_comp, rig_comp, RigS.incl_retr_self, rig_id,
      CategoryTheory.Functor.map_id]
  exact mono_of_mono_fac h

theorem emb_incl' (n : ℕ) (I : Vec n) {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    D.F.map (rigC I (incl h)) ≫ D.emb n I T = D.emb n I S := by
  ext K x
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
  change (D.F.map (rigC I (incl (le_fullRS n T)))).app K ((D.F.map (rigC I (incl h))).app K x) =
    (D.F.map (rigC I (incl (le_fullRS n S)))).app K x
  rw [← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp, rig_comp, incl_comp_incl]

theorem emb_full_toFull (n : ℕ) (I : Vec n) : D.emb n I (fullRS n) ≫ D.toFull n I = 𝟙 _ := by
  rw [emb_toFull, incl_full_eq, rig_id, CategoryTheory.Functor.map_id]

theorem lift_emb' {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    D.F.map (liftC d I U) ≫ D.emb n _ (imageRS d I U) = D.emb m I U ≫ D.GG.fiberAct d I := by
  ext K x
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
  change (D.F.map (rigC _ (incl (le_fullRS _ _)))).app K ((D.F.map (liftC d I U)).app K x) =
    (D.F.map (actC d I)).app K ((D.F.map (rigC I (incl (le_fullRS _ U)))).app K x)
  rw [← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp, lift_incl_full, CategoryTheory.Functor.map_comp,
    NatTrans.comp_app_apply]

/-- **The reconstructed rigid sections.** -/
def RSs : RigS D.GG where
  sec n I := rigF n I ⋙ D.F
  emb := D.emb
  mono_emb := D.mono_emb'
  emb_incl n I S T h := D.emb_incl' n I h
  full n I := ⟨⟨D.toFull n I, D.emb_full_toFull n I, D.toFull_emb n I⟩⟩
  lift d I U := D.F.map (liftC d I U)
  lift_emb d I U := D.lift_emb' d I U
  lift_raise d I U V h := by
    change D.F.map (rigC I (incl h)) ≫ D.F.map (liftC d I V) = D.F.map (liftC d I U) ≫ D.F.map (rigC _ _)
    rw [← CategoryTheory.Functor.map_comp, rig_raise, CategoryTheory.Functor.map_comp]
  lift_lower d I U V h := by
    change D.F.map (rigC I (retr h)) ≫ D.F.map (liftC d I V) = D.F.map (liftC d I U) ≫ D.F.map (rigC _ _)
    rw [← CategoryTheory.Functor.map_comp, rig_lower, CategoryTheory.Functor.map_comp]

/-- **The reconstructed Γ-space with rigid sections.** -/
def toObj : RigSObj.{u} := ⟨D.GG, D.RSs⟩

/-! ### Maps -/

variable {D D' D'' : PtDiag}

theorem nat_app_apply {F G : RigC.{u} ⥤ SSet.{u}} (α : F ⟶ G) {a b : RigC.{u}} (f : a ⟶ b) (K : SimplexCategoryᵒᵖ)
    (x : (F.obj a).obj K) : (α.app b).app K ((F.map f).app K x) = (G.map f).app K ((α.app a).app K x) := by
  have h : (F.map f ≫ α.app b).app K x = (α.app a ≫ G.map f).app K x := by rw [α.naturality]
  exact h

theorem app_bp (α : D.F ⟶ D'.F) (K : SimplexCategoryᵒᵖ) : (α.app o0).app K (D.bp K) = D'.bp K :=
  @Subsingleton.elim _ (D'.sub K) _ _

/-- The map of simplices of `E`. -/
def totMap (α : D.F ⟶ D'.F) (n : ℕ) (K : SimplexCategoryᵒᵖ) (s : D.Tot n K) : D'.Tot n K :=
  ⟨s.1, (α.app _).app K s.2⟩

theorem totMap_actS (α : D.F ⟶ D'.F) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    (s : D.Tot m K) : totMap α n K (D.actS d K s) = D'.actS d K (totMap α m K s) := by
  unfold totMap actS
  dsimp only
  rw [nat_app_apply]

theorem totMap_bpT (α : D.F ⟶ D'.F) (n : ℕ) (K : SimplexCategoryᵒᵖ) : totMap α n K (D.bpT n K) = D'.bpT n K := by
  unfold bpT
  rw [totMap_actS]
  unfold totMap
  dsimp only
  rw [app_bp]

/-- The induced map of Γ-spaces. -/
def gamMap (α : D.F ⟶ D'.F) : D.GG.E ⟶ D'.GG.E := ObjectProperty.homMk
  { app X := { app K := ⟨totMap α X.n K, totMap_bpT α X.n K⟩
               naturality K L θ := Pointed.Hom.ext (funext fun s => by
                 change (⟨s.1, (α.app _).app L ((D.full X.n s.1).map θ s.2)⟩ : D'.Tot X.n L) =
                   ⟨s.1, (D'.full X.n s.1).map θ ((α.app _).app K s.2)⟩
                 rw [NatTrans.naturality_apply]) }
    naturality X Y d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun s =>
      totMap_actS α d K s)) }

/-- **The induced map of Γ-spaces with rigid sections.** -/
def homOf (α : D.F ⟶ D'.F) : RigSHom D.RSs D'.RSs where
  base := ⟨gamMap α, fun _ _ _ => rfl⟩
  φ n I S := α.app (RigC.mk ⟨n, I, S⟩)
  φ_emb n I S := by
    ext K x
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    exact (nat_app_apply α (rigC I (incl (le_fullRS n S))) K x).symm
  φ_natural n I S T g := α.naturality (rigC I g)

theorem homOf_id : homOf (𝟙 D.F) = RigSHom.id D.RSs := RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
  (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun _ => rfl))))))

theorem homOf_comp (α : D.F ⟶ D'.F) (β : D'.F ⟶ D''.F) : homOf (α ≫ β) = (homOf α).comp (homOf β) :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun _ => rfl))))))

/-! ### The unit `A → Φ(Ψ A)` -/

namespace Unit

variable (A : RigSObj.{u})

/-- The value of an embedded section simplex in `E(𝐧)`. -/
abbrev val {n : ℕ} {J : Vec n} {S : RS n} {K : SimplexCategoryᵒᵖ} (x : ((A.X.sec n J).obj S).obj K) :
    (A.G.E.obj.obj (FinPt.of n)).obj K :=
  ((A.X.emb n J S).app K x).1

theorem val_injective {n : ℕ} {J : Vec n} {S : RS n} {K : SimplexCategoryᵒᵖ} {x y : ((A.X.sec n J).obj S).obj K}
    (h : val A x = val A y) : x = y :=
  (mono_iff_injective ((A.X.emb n J S).app K)).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance K) (Subtype.ext h)

theorem subsingleton_o0 (K : SimplexCategoryᵒᵖ) : Subsingleton (((A.X.sec 0 vec00).obj (fullRS 0)).obj K) :=
  ⟨fun _ _ => val_injective A (@Subsingleton.elim _ (A.G.E.property K) _ _)⟩

/-- The point of `E_0^𝟎(𝟎)`. -/
def pt0 : ((A.X.sec 0 vec00).obj (fullRS 0)).obj (op ⦋0⦌) :=
  (inv (A.X.emb 0 vec00 (fullRS 0))).app _ ⟨((A.G.E.obj.obj (FinPt.of 0)).obj (op ⦋0⦌)).point,
    Subsingleton.elim _ _⟩

end Unit

/-- `Ψ A` as a pointed diagram. -/
def psiD (A : RigSObj.{u}) : PtDiag := ⟨Psi A, Unit.pt0 A, Unit.subsingleton_o0 A⟩

namespace Unit

variable (A : RigSObj.{u})

theorem tot_ext {n : ℕ} {K : SimplexCategoryᵒᵖ} {s t : (psiD A).Tot n K}
    (h : val A (S := fullRS n) s.2 = val A (S := fullRS n) t.2) : s = t := by
  rcases s with ⟨J, x⟩
  rcases t with ⟨J', y⟩
  have hJ : J = J' := (((A.X.emb n J (fullRS n)).app K x).2).symm.trans
    ((congrArg (A.G.grade n K) h).trans ((A.X.emb n J' (fullRS n)).app K y).2)
  subst hJ
  rw [val_injective A (S := fullRS n) (x := x) (y := y) h]

theorem val_actS {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ) (s : (psiD A).Tot m K) :
    val A (S := fullRS n) ((psiD A).actS d K s).2 = A.G.E.act d K (val A (S := fullRS m) s.2) := by
  have h := congrArg (fun f => (f.app K s.2)) (Psi_actC A d s.1)
  exact h

/-- The underlying map `E(𝐧) → Φ(Ψ A)(𝐧)`. -/
def uS (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.G.E.obj.obj (FinPt.of n)).obj K) : (psiD A).Tot n K :=
  ⟨A.G.grade n K x, (inv (A.X.emb n (A.G.grade n K x) (fullRS n))).app K ⟨x, rfl⟩⟩

theorem val_uS (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.G.E.obj.obj (FinPt.of n)).obj K) :
    val A (S := fullRS n) (uS A n K x).2 = x := by
  change ((inv (A.X.emb n _ (fullRS n)) ≫ A.X.emb n _ (fullRS n)).app K ⟨x, rfl⟩).1 = x
  rw [IsIso.inv_hom_id]
  rfl

theorem val_map {n : ℕ} {J : Vec n} {S : RS n} {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L)
    (x : ((A.X.sec n J).obj S).obj K) :
    val A (((A.X.sec n J).obj S).map θ x) = ((A.G.E.obj.obj (FinPt.of n)).map θ).toFun (val A x) := by
  have h : (((A.X.sec n J).obj S).map θ ≫ (A.X.emb n J S).app L) x = ((A.X.emb n J S).app K ≫ (A.G.fiber n J).map θ) x := by
    rw [(A.X.emb n J S).naturality]
  exact congrArg Subtype.val h

theorem uS_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ) (x : (A.G.E.obj.obj (FinPt.of m)).obj K) :
    uS A n K (A.G.E.act d K x) = (psiD A).actS d K (uS A m K x) :=
  tot_ext A (by rw [val_uS, val_actS, val_uS])

theorem uS_point (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    uS A n K ((A.G.E.obj.obj (FinPt.of n)).obj K).point = (psiD A).bpT n K := by
  refine tot_ext A ?_
  rw [val_uS]
  unfold bpT
  rw [val_actS, ← A.G.E.act_point (FinPt.fromZero (FinPt.of n)) K]
  congr 1
  exact @Subsingleton.elim _ (A.G.E.property K) _ _

theorem uS_map (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (A.G.E.obj.obj (FinPt.of n)).obj K) :
    uS A n L (((A.G.E.obj.obj (FinPt.of n)).map θ).toFun x) =
      ⟨(uS A n K x).1, ((psiD A).full n (uS A n K x).1).map θ (uS A n K x).2⟩ := by
  refine tot_ext A ?_
  rw [val_uS]
  exact (congrArg ((A.G.E.obj.obj (FinPt.of n)).map θ).toFun (val_uS A n K x)).symm.trans
    (val_map A (J := (uS A n K x).1) (S := fullRS n) θ (uS A n K x).2).symm

/-- **The unit** `A → Φ(Ψ A)`: the identity on rigid sections. -/
def unitHom : RigSHom A.X (psiD A).RSs where
  base := ⟨ObjectProperty.homMk
    { app X := { app K := ⟨uS A X.n K, uS_point A X.n K⟩
                 naturality K L θ := Pointed.Hom.ext (funext fun x => uS_map A X.n θ x) }
      naturality X Y d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => uS_act A d K x)) },
    fun _ _ _ => rfl⟩
  φ _ _ _ := 𝟙 _
  φ_emb n I S := by
    ext K x
    refine Subtype.ext (tot_ext A ?_)
    change val A (S := fullRS n) (((A.X.sec n I).map (incl (le_fullRS n S))).app K x) =
      val A (S := fullRS n) (uS A n K ((A.X.emb n I S).app K x).1).2
    rw [val_uS]
    have h : (((A.X.sec n I).map (incl (le_fullRS n S))) ≫ A.X.emb n I (fullRS n)).app K x = (A.X.emb n I S).app K x := by
      rw [A.X.emb_incl]
    exact congrArg Subtype.val h
  φ_natural n I S T g := by
    change (A.X.sec n I).map g ≫ 𝟙 _ = 𝟙 _ ≫ (A.X.sec n I).map g
    rw [Category.comp_id, Category.id_comp]

theorem unitHom_natural {B : RigSObj.{u}} (h : A ⟶ B) :
    (unitHom A).comp (homOf (D := psiD A) (D' := psiD B) (PsiMap h)) =
      (show RigSHom A.X B.X from h).comp (unitHom B) := by
  refine RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_))))))
  refine tot_ext B ?_
  have e := congrArg (fun f => (f.app K (uS A X.n K x).2).1) ((show RigSHom A.X B.X from h).φ_emb X.n _ (fullRS X.n))
  refine e.trans ?_
  change (((show RigSHom A.X B.X from h).base.f.hom.app (FinPt.of X.n)).app K).toFun
    (val A (S := fullRS X.n) (uS A X.n K x).2) = val B (S := fullRS X.n) (uS B X.n K _).2
  rw [val_uS, val_uS]

end Unit

end PtDiag

end StableAdams.ArithmeticFractureSquare.RigidReedyU
