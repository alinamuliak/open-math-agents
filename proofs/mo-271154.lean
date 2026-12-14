import OMAStatements.S_mo_271154

open OMA.S_mo_271154 FirstOrder

universe u

namespace GM

abbrev strOf {N : Type u} (mem : N → N → Prop) : setLanguage.Structure N where
  funMap f _ := Empty.elim f
  RelMap r v := match r with
    | .mem => mem (v 0) (v 1)

theorem strOf_eq {M : Type} (E : M → M → Prop) : strOf E = interpretation E := rfl

abbrev L := setLanguage

section Syntax

variable {α : Type} {n : ℕ}

def mF (s t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  Language.Relations.boundedFormula₂ (SetRelation.mem : L.Relations 2) s t

abbrev bv (k : Fin n) : L.Term (α ⊕ Fin n) := Language.Term.var (Sum.inr k)

abbrev fv (a : α) : L.Term (α ⊕ Fin n) := Language.Term.var (Sum.inl a)

def pairF (p x y : Fin n) : L.BoundedFormula α n :=
  ∀' ((mF (bv (Fin.last n)) (bv p.castSucc)).iff
    (Language.Term.bdEqual (bv (Fin.last n)) (bv x.castSucc) ⊔
      Language.Term.bdEqual (bv (Fin.last n)) (bv y.castSucc)))

def opF (p x y : Fin n) : L.BoundedFormula α n :=
  ∃' ∃' (pairF (Fin.last n).castSucc x.castSucc.castSucc x.castSucc.castSucc ⊓
    (pairF (Fin.last (n + 1)) x.castSucc.castSucc y.castSucc.castSucc ⊓
      pairF p.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))))

def relF (f x y : Fin n) : L.BoundedFormula α n :=
  ∃' (mF (bv (Fin.last n)) (bv f.castSucc) ⊓ opF (Fin.last n) x.castSucc y.castSucc)

def relOnF (r a b : Fin n) : L.BoundedFormula α n :=
  ∀' ((mF (bv (Fin.last n)) (bv r.castSucc)).imp
    (∃' ∃' (mF (bv (Fin.last (n + 1)).castSucc) (bv a.castSucc.castSucc.castSucc) ⊓
      (mF (bv (Fin.last (n + 2))) (bv b.castSucc.castSucc.castSucc) ⊓
        opF (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2))))))

def funF (f a b : Fin n) : L.BoundedFormula α n :=
  relOnF f a b ⊓
  ∀' ((mF (bv (Fin.last n)) (bv a.castSucc)).imp
    (∃' ((mF (bv (Fin.last (n + 1))) (bv b.castSucc.castSucc) ⊓
          relF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))) ⊓
      ∀' ((mF (bv (Fin.last (n + 2))) (bv b.castSucc.castSucc.castSucc) ⊓
            relF f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
              (Fin.last (n + 2))).imp
        (Language.Term.bdEqual (bv (Fin.last (n + 2))) (bv (Fin.last (n + 1)).castSucc))))))

def unionF (u a : Fin n) : L.BoundedFormula α n :=
  ∀' ((mF (bv (Fin.last n)) (bv u.castSucc)).iff
    (∃' (mF (bv (Fin.last (n + 1))) (bv a.castSucc.castSucc) ⊓
      mF (bv (Fin.last n).castSucc) (bv (Fin.last (n + 1))))))

def relab {P : Type} {m : ℕ} (φ : L.Formula (P ⊕ Fin m)) (idx : Fin m → Fin n) :
    L.BoundedFormula P n :=
  (Language.BoundedFormula.relabel (Sum.map id idx : P ⊕ Fin m → P ⊕ Fin n)
    (φ : L.BoundedFormula (P ⊕ Fin m) 0) : L.BoundedFormula P (n + 0))

end Syntax

section Semantics

variable {N : Type u} (mem : N → N → Prop)

def PairOf' (p x y : N) : Prop := ∀ z, mem z p ↔ z = x ∨ z = y

def OrderedPairOf' (p x y : N) : Prop :=
  ∃ s t, PairOf' mem s x x ∧ PairOf' mem t x y ∧ PairOf' mem p s t

def Relates' (r x y : N) : Prop := ∃ p, mem p r ∧ OrderedPairOf' mem p x y

def RelationOn' (r a b : N) : Prop :=
  ∀ p, mem p r → ∃ x y, mem x a ∧ mem y b ∧ OrderedPairOf' mem p x y

def FunctionFrom' (f a b : N) : Prop :=
  RelationOn' mem f a b ∧ ∀ x, mem x a → ∃! y, mem y b ∧ Relates' mem f x y

def UnionOf' (u a : N) : Prop := ∀ z, mem z u ↔ ∃ x, mem x a ∧ mem z x

variable {α : Type} {n : ℕ}

@[simp] theorem realize_mF (s t : L.Term (α ⊕ Fin n)) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (mF s t) v xs ↔
      mem (@Language.Term.realize L N (strOf mem) _ (Sum.elim v xs) s)
          (@Language.Term.realize L N (strOf mem) _ (Sum.elim v xs) t) := Iff.rfl

@[simp] theorem realize_pairF (p x y : Fin n) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (pairF p x y) v xs ↔
      PairOf' mem (xs p) (xs x) (xs y) := by
  simp [pairF, PairOf']

@[simp] theorem realize_opF (p x y : Fin n) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (opF p x y) v xs ↔
      OrderedPairOf' mem (xs p) (xs x) (xs y) := by
  simp [opF, OrderedPairOf']

@[simp] theorem realize_relF (f x y : Fin n) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (relF f x y) v xs ↔
      Relates' mem (xs f) (xs x) (xs y) := by
  simp [relF, Relates']

@[simp] theorem realize_relOnF (r a b : Fin n) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (relOnF r a b) v xs ↔
      RelationOn' mem (xs r) (xs a) (xs b) := by
  simp [relOnF, RelationOn']

@[simp] theorem realize_funF (f a b : Fin n) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (funF f a b) v xs ↔
      FunctionFrom' mem (xs f) (xs a) (xs b) := by
  simp [funF, FunctionFrom', ExistsUnique]

@[simp] theorem realize_unionF (u a : Fin n) (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (unionF u a) v xs ↔
      UnionOf' mem (xs u) (xs a) := by
  simp [unionF, UnionOf']

theorem realize_relab {P : Type} {m : ℕ} (φ : L.Formula (P ⊕ Fin m)) (idx : Fin m → Fin n)
    (v : P → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) P n (relab φ idx) v xs ↔
      @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v (fun i => xs (idx i))) := by
  letI := strOf mem
  rw [relab, Language.BoundedFormula.realize_relabel, Language.Formula.Realize]
  have h1 : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ Sum.map id idx) =
      Sum.elim v (fun i => xs (idx i)) := by
    funext x
    rcases x with x | x <;> rfl
  rw [h1]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

@[simp] theorem realize_relab1 {P : Type} (φ : L.Formula (P ⊕ Fin 1)) (i : Fin n)
    (v : P → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) P n (relab φ (fun _ => i)) v xs ↔
      @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v (fun _ => xs i)) :=
  realize_relab mem φ _ v xs

@[simp] theorem realize_relab2 {P : Type} (φ : L.Formula (P ⊕ Fin 2)) (i k : Fin n)
    (v : P → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) P n (relab φ ![i, k]) v xs ↔
      @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v ![xs i, xs k]) := by
  rw [realize_relab]
  have : (fun j => xs (![i, k] j)) = ![xs i, xs k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

end Semantics

def extS : L.Sentence :=
  ∀' ∀' ((∀' ((mF (bv 2) (bv 0)).iff (mF (bv 2) (bv 1)))).imp
    (Language.Term.bdEqual (bv 0) (bv 1)))

def emptyS : L.Sentence := ∃' ∀' ∼(mF (bv 1) (bv 0))

def pairS : L.Sentence := ∀' ∀' ∃' pairF 2 0 1

def unionS : L.Sentence := ∀' ∃' unionF 1 0

def powerS : L.Sentence :=
  ∀' ∃' ∀' ((mF (bv 2) (bv 1)).iff (∀' ((mF (bv 3) (bv 2)).imp (mF (bv 3) (bv 0)))))

def infS : L.Sentence :=
  ∃' ((∃' (mF (bv 1) (bv 0) ⊓ ∀' ∼(mF (bv 2) (bv 1)))) ⊓
    ∀' ((mF (bv 1) (bv 0)).imp
      (∃' (mF (bv 2) (bv 0) ⊓
        ∀' ((mF (bv 3) (bv 2)).iff
          (mF (bv 3) (bv 1) ⊔ Language.Term.bdEqual (bv 3) (bv 1)))))))

def foundS : L.Sentence :=
  ∀' ((∃' (mF (bv 1) (bv 0))).imp
    (∃' (mF (bv 1) (bv 0) ⊓ ∀' ((mF (bv 2) (bv 1)).imp ∼(mF (bv 2) (bv 0))))))

def choiceS : L.Sentence :=
  ∀' ((∀' ((mF (bv 1) (bv 0)).imp (∃' (mF (bv 2) (bv 1))))).imp
    (∃' ∃' (unionF 1 0 ⊓ (funF 2 0 1 ⊓
      ∀' ∀' ((relF 2 3 4).imp (mF (bv 4) (bv 3)))))))

def sepF {P : Type} (φ : L.Formula (P ⊕ Fin 1)) (a : P) : L.Formula P :=
  ∃' ∀' ((mF (bv 1) (bv 0)).iff (mF (bv 1) (fv a) ⊓ relab φ (fun _ => 1)))

def replF {P : Type} (φ : L.Formula (P ⊕ Fin 2)) (a : P) : L.Formula P :=
  (∀' ((mF (bv 0) (fv a)).imp
    (∃' (relab φ ![0, 1] ⊓
      ∀' ((relab φ ![0, 2]).imp (Language.Term.bdEqual (bv 2) (bv 1))))))).imp
  (∃' ∀' ((mF (bv 1) (bv 0)).iff (∃' (mF (bv 2) (fv a) ⊓ relab φ ![2, 1]))))

section Meaning

variable {N : Type u} (mem : N → N → Prop)

theorem extS_iff : @Language.Sentence.Realize L N (strOf mem) extS ↔
    ∀ a b : N, (∀ x, mem x a ↔ mem x b) → a = b := by
  simp [extS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem emptyS_iff : @Language.Sentence.Realize L N (strOf mem) emptyS ↔
    ∃ a : N, ∀ x, ¬ mem x a := by
  simp [emptyS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem pairS_iff : @Language.Sentence.Realize L N (strOf mem) pairS ↔
    ∀ x y : N, ∃ p, PairOf' mem p x y := by
  simp [pairS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem unionS_iff : @Language.Sentence.Realize L N (strOf mem) unionS ↔
    ∀ a : N, ∃ u, UnionOf' mem u a := by
  simp [unionS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem powerS_iff : @Language.Sentence.Realize L N (strOf mem) powerS ↔
    ∀ a : N, ∃ p, ∀ x, mem x p ↔ ∀ y, mem y x → mem y a := by
  simp [powerS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem infS_iff : @Language.Sentence.Realize L N (strOf mem) infS ↔
    ∃ a : N, (∃ e, mem e a ∧ ∀ x, ¬ mem x e) ∧
      ∀ x, mem x a → ∃ s, mem s a ∧ ∀ y, mem y s ↔ mem y x ∨ y = x := by
  simp [infS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem foundS_iff : @Language.Sentence.Realize L N (strOf mem) foundS ↔
    ∀ a : N, (∃ x, mem x a) → ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a := by
  simp [foundS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem choiceS_iff : @Language.Sentence.Realize L N (strOf mem) choiceS ↔
    ∀ a : N, (∀ x, mem x a → ∃ y, mem y x) →
      ∃ u f, UnionOf' mem u a ∧ FunctionFrom' mem f a u ∧
        ∀ x y, Relates' mem f x y → mem y x := by
  simp [choiceS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

theorem sepF_iff {P : Type} (φ : L.Formula (P ⊕ Fin 1)) (a : P) (v : P → N) :
    @Language.Formula.Realize L N (strOf mem) _ (sepF φ a) v ↔
      ∃ b, ∀ x, mem x b ↔ mem x (v a) ∧
        @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v (fun _ => x)) := by
  simp [sepF, Language.Formula.Realize, Fin.snoc]

theorem replF_iff {P : Type} (φ : L.Formula (P ⊕ Fin 2)) (a : P) (v : P → N) :
    @Language.Formula.Realize L N (strOf mem) _ (replF φ a) v ↔
      ((∀ x, mem x (v a) → ∃! y,
          @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v ![x, y])) →
        ∃ b, ∀ y, mem y b ↔ ∃ x, mem x (v a) ∧
          @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v ![x, y])) := by
  simp [replF, Language.Formula.Realize, Fin.snoc, ExistsUnique]

end Meaning

abbrev zmem : ZFSet.{0} → ZFSet.{0} → Prop := fun x y => x ∈ y

theorem z_pair (p x y : ZFSet.{0}) : PairOf' zmem p x y ↔ p = {x, y} := by
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    exact h z
  · rintro rfl z
    exact ZFSet.mem_pair

theorem z_op (p x y : ZFSet.{0}) : OrderedPairOf' zmem p x y ↔ p = ZFSet.pair x y := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    rw [z_pair] at hs ht hp
    subst hs ht hp
    have h : ({x, x} : ZFSet.{0}) = {x} := by
      ext z
      rw [ZFSet.mem_pair, ZFSet.mem_singleton, or_self]
    rw [h]
    rfl
  · rintro rfl
    refine ⟨{x}, {x, y}, ?_, (z_pair _ _ _).2 rfl, (z_pair _ _ _).2 rfl⟩
    intro z
    show z ∈ ({x} : ZFSet.{0}) ↔ _
    rw [ZFSet.mem_singleton, or_self]

theorem z_rel (f x y : ZFSet.{0}) : Relates' zmem f x y ↔ ZFSet.pair x y ∈ f := by
  constructor
  · rintro ⟨p, hp, hop⟩
    rw [z_op] at hop
    subst hop
    exact hp
  · intro h
    exact ⟨_, h, (z_op _ _ _).2 rfl⟩

theorem z_ext : ∀ a b : ZFSet.{0}, (∀ x, zmem x a ↔ zmem x b) → a = b :=
  fun _ _ h => ZFSet.ext h

theorem z_empty : ∃ a : ZFSet.{0}, ∀ x, ¬ zmem x a := ⟨∅, ZFSet.notMem_empty⟩

theorem z_pairing : ∀ x y : ZFSet.{0}, ∃ p, PairOf' zmem p x y :=
  fun x y => ⟨{x, y}, (z_pair _ _ _).2 rfl⟩

theorem z_union : ∀ a : ZFSet.{0}, ∃ u, UnionOf' zmem u a :=
  fun a => ⟨ZFSet.sUnion a, fun _ => ZFSet.mem_sUnion⟩

theorem z_power : ∀ a : ZFSet.{0}, ∃ p, ∀ x, zmem x p ↔ ∀ y, zmem y x → zmem y a :=
  fun a => ⟨ZFSet.powerset a, fun _ =>
    ZFSet.mem_powerset.trans ⟨fun h _ hy => h hy, fun h _ hy => h _ hy⟩⟩

theorem z_inf : ∃ a : ZFSet.{0}, (∃ e, zmem e a ∧ ∀ x, ¬ zmem x e) ∧
    ∀ x, zmem x a → ∃ s, zmem s a ∧ ∀ y, zmem y s ↔ zmem y x ∨ y = x :=
  ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩, fun x hx =>
    ⟨insert x x, ZFSet.omega_succ hx, fun _ => ZFSet.mem_insert_iff.trans or_comm⟩⟩

theorem z_found : ∀ a : ZFSet.{0}, (∃ x, zmem x a) →
    ∃ x, zmem x a ∧ ∀ y, zmem y x → ¬ zmem y a := by
  rintro a ⟨x, hx⟩
  obtain ⟨m, hm, hmin⟩ := ZFSet.mem_wf.has_min {x | x ∈ a} ⟨x, hx⟩
  exact ⟨m, hm, fun y hy hya => hmin y hya hy⟩

theorem z_choice : ∀ a : ZFSet.{0}, (∀ x, zmem x a → ∃ y, zmem y x) →
    ∃ u f, UnionOf' zmem u a ∧ FunctionFrom' zmem f a u ∧
      ∀ x y, Relates' zmem f x y → zmem y x := by
  intro a ha
  classical
  let c : ZFSet.{0} → ZFSet.{0} := fun x => if h : ∃ y, y ∈ x then h.choose else ∅
  have hc : ∀ x, x ∈ a → c x ∈ x := fun x hx => by
    have h : ∃ y, y ∈ x := ha x hx
    simp only [c, dif_pos h]
    exact h.choose_spec
  letI : ZFSet.Definable₁ (fun x => ZFSet.pair x (c x)) := Classical.allZFSetDefinable _
  let f := ZFSet.image (fun x => ZFSet.pair x (c x)) a
  have hf : ∀ x y, ZFSet.pair x y ∈ f ↔ x ∈ a ∧ y = c x := by
    intro x y
    rw [ZFSet.mem_image]
    constructor
    · rintro ⟨z, hz, hzp⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hzp
      exact ⟨hz, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  refine ⟨ZFSet.sUnion a, f, fun _ => ZFSet.mem_sUnion, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := ZFSet.mem_image.1 hp
    exact ⟨z, c z, hz, ZFSet.mem_sUnion.2 ⟨z, hz, hc z hz⟩, (z_op _ _ _).2 rfl⟩
  · intro x hx
    refine ⟨c x, ⟨ZFSet.mem_sUnion.2 ⟨x, hx, hc x hx⟩,
      (z_rel _ _ _).2 ((hf _ _).2 ⟨hx, rfl⟩)⟩, ?_⟩
    rintro y ⟨-, hy⟩
    exact ((hf _ _).1 ((z_rel _ _ _).1 hy)).2
  · intro x y hxy
    obtain ⟨hx, rfl⟩ := (hf _ _).1 ((z_rel _ _ _).1 hxy)
    exact hc x hx

theorem z_sep : ∀ (p : ZFSet.{0} → Prop) (a : ZFSet.{0}),
    ∃ b, ∀ x, zmem x b ↔ zmem x a ∧ p x :=
  fun p a => ⟨ZFSet.sep p a, fun _ => ZFSet.mem_sep⟩

theorem z_repl : ∀ (R : ZFSet.{0} → ZFSet.{0} → Prop) (a : ZFSet.{0}),
    (∀ x, zmem x a → ∃! y, R x y) → ∃ b, ∀ y, zmem y b ↔ ∃ x, zmem x a ∧ R x y := by
  intro R a H
  classical
  let g : ZFSet.{0} → ZFSet.{0} := fun x => if h : ∃ y, R x y then h.choose else ∅
  have hg : ∀ x, x ∈ a → R x (g x) := fun x hx => by
    have h : ∃ y, R x y := (H x hx).exists
    simp only [g, dif_pos h]
    exact h.choose_spec
  letI : ZFSet.Definable₁ g := Classical.allZFSetDefinable _
  refine ⟨ZFSet.image g a, fun y => ?_⟩
  show y ∈ ZFSet.image g a ↔ _
  rw [ZFSet.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, hg z hz⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (H x hx).unique (hg x hx) hxy⟩

theorem z_infinite : Infinite ZFSet.{0} := by
  let f : ℕ → ZFSet.{0} := fun n => Nat.rec ∅ (fun _ x => {x}) n
  have hne : ∀ m, ({f m} : ZFSet.{0}) ≠ ∅ := fun m h => by
    have hm : f m ∈ ({f m} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
    rw [h] at hm
    exact ZFSet.notMem_empty _ hm
  have hf : Function.Injective f := by
    intro n
    induction n with
    | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m => exact absurd h.symm (hne m)
    | succ n ih =>
      intro m h
      cases m with
      | zero => exact absurd h (hne n)
      | succ m => exact congrArg _ (ih (ZFSet.singleton_injective h))
  exact Infinite.of_injective f hf

theorem countable_rel (l : ℕ) : Countable (SetRelation l) :=
  ⟨⟨fun _ => 0, fun a b _ => by cases a; cases b; rfl⟩⟩

theorem exists_ground {N : Type u} (mem : N → N → Prop) [Infinite N] :
    ∃ j : ℕ → N, Function.Injective j ∧
    ∀ {α : Type} (φ : L.Formula α) (v : α → ℕ),
      @Language.Formula.Realize L ℕ (strOf (fun n m => mem (j n) (j m))) α φ v ↔
      @Language.Formula.Realize L N (strOf mem) α φ (j ∘ v) := by
  letI : L.Structure N := strOf mem
  have hL : Cardinal.lift.{0, 0} L.card ≤ Cardinal.lift.{0, 0} Cardinal.aleph0.{0} := by
    haveI : ∀ l, Countable (L.Functions l) := fun _ => (inferInstance : Countable Empty)
    haveI : ∀ l, Countable (L.Relations l) := countable_rel
    haveI : Countable L.Symbols := by
      unfold Language.Symbols
      infer_instance
    simpa [Language.card] using Cardinal.mk_le_aleph0 (α := L.Symbols)
  obtain ⟨S, -, hS⟩ := Language.exists_elementarySubstructure_card_eq L (M := N) ∅
    Cardinal.aleph0.{0} le_rfl (by simp) hL (by simpa using Cardinal.aleph0_le_mk N)
  rw [← Cardinal.mk_nat] at hS
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.1 hS
  let j : ℕ → N := fun n => (e.symm n : N)
  refine ⟨j, fun a b h => e.symm.injective (Subtype.ext h), ?_⟩
  intro α φ v
  letI : L.Structure ℕ := strOf (fun n m => mem (j n) (j m))
  let g : ℕ ≃[L] S :=
    { toEquiv := e.symm
      map_fun' := fun f => Empty.elim f
      map_rel' := fun r x => by
        cases r
        exact Iff.rfl }
  have h1 : φ.Realize (⇑g ∘ v) ↔ φ.Realize v := Language.StrongHomClass.realize_formula g φ
  have h2 : φ.Realize (⇑S.subtype ∘ (⇑g ∘ v)) ↔ φ.Realize (⇑g ∘ v) :=
    S.subtype.map_formula φ _
  exact h1.symm.trans h2.symm

structure ZFCAxioms {N : Type u} (mem : N → N → Prop) : Prop where
  ext : ∀ a b : N, (∀ x, mem x a ↔ mem x b) → a = b
  empty : ∃ a : N, ∀ x, ¬ mem x a
  pairing : ∀ x y : N, ∃ p, PairOf' mem p x y
  union : ∀ a : N, ∃ u, UnionOf' mem u a
  power : ∀ a : N, ∃ p, ∀ x, mem x p ↔ ∀ y, mem y x → mem y a
  inf : ∃ a : N, (∃ e, mem e a ∧ ∀ x, ¬ mem x e) ∧
    ∀ x, mem x a → ∃ s, mem s a ∧ ∀ y, mem y s ↔ mem y x ∨ y = x
  found : ∀ a : N, (∃ x, mem x a) → ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a
  choice : ∀ a : N, (∀ x, mem x a → ∃ y, mem y x) →
    ∃ u f, UnionOf' mem u a ∧ FunctionFrom' mem f a u ∧ ∀ x y, Relates' mem f x y → mem y x
  sep : ∀ {P : Type} (φ : L.Formula (P ⊕ Fin 1)) (a : P) (v : P → N),
    ∃ b, ∀ x, mem x b ↔ mem x (v a) ∧
      @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v (fun _ => x))
  repl : ∀ {P : Type} (φ : L.Formula (P ⊕ Fin 2)) (a : P) (v : P → N),
    (∀ x, mem x (v a) → ∃! y,
      @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v ![x, y])) →
    ∃ b, ∀ y, mem y b ↔ ∃ x, mem x (v a) ∧
      @Language.Formula.Realize L N (strOf mem) _ φ (Sum.elim v ![x, y])

theorem zfset_axioms : ZFCAxioms zmem where
  ext := z_ext
  empty := z_empty
  pairing := z_pairing
  union := z_union
  power := z_power
  inf := z_inf
  found := z_found
  choice := z_choice
  sep := fun _ _ _ => z_sep _ _
  repl := fun _ _ _ => z_repl _ _

theorem descend {N : Type u} (mem : N → N → Prop) [Infinite N] (hN : ZFCAxioms mem) :
    ∃ E : ℕ → ℕ → Prop, ModelsZFC E ∧
      ∀ σ : L.Sentence, @Language.Sentence.Realize L N (strOf mem) σ →
        @Language.Sentence.Realize L ℕ (interpretation E) σ := by
  obtain ⟨j, hj, T⟩ := exists_ground mem
  let E : ℕ → ℕ → Prop := fun n m => mem (j n) (j m)
  have TS : ∀ σ : L.Sentence, @Language.Sentence.Realize L N (strOf mem) σ →
      @Language.Sentence.Realize L ℕ (strOf E) σ := by
    intro σ h
    have key : ∀ (w w' : Empty → N),
        @Language.Formula.Realize L N (strOf mem) _ σ w →
        @Language.Formula.Realize L N (strOf mem) _ σ w' := fun w w' hw => by
      rwa [Subsingleton.elim w' w]
    exact (T σ _).2 (key _ _ h)
  refine ⟨E, ?_, TS⟩
  exact
    { extensionality := (extS_iff E).1 (TS _ ((extS_iff mem).2 hN.ext))
      emptySet := (emptyS_iff E).1 (TS _ ((emptyS_iff mem).2 hN.empty))
      pairing := (pairS_iff E).1 (TS _ ((pairS_iff mem).2 hN.pairing))
      unionSet := (unionS_iff E).1 (TS _ ((unionS_iff mem).2 hN.union))
      powerSet := (powerS_iff E).1 (TS _ ((powerS_iff mem).2 hN.power))
      infinity := (infS_iff E).1 (TS _ ((infS_iff mem).2 hN.inf))
      foundation := (foundS_iff E).1 (TS _ ((foundS_iff mem).2 hN.found))
      separationAndReplacement := by
        letI : L.Structure ℕ := strOf E
        refine ⟨?_, ?_⟩
        · intro s hs a
          obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hs
          have hmem : ∀ x, x ∈ s ↔ @Language.Formula.Realize L ℕ (strOf E) _ φ
              (Sum.elim Subtype.val (fun _ => x)) := fun x => Set.ext_iff.1 hφ (fun _ => x)
          have hz := (sepF_iff mem φ ⟨a, trivial⟩ (j ∘ Subtype.val)).2 (hN.sep _ _ _)
          obtain ⟨b, hb⟩ := (sepF_iff E φ ⟨a, trivial⟩ Subtype.val).1 ((T _ _).2 hz)
          exact ⟨b, fun x => (hb x).trans (and_congr Iff.rfl (hmem x).symm)⟩
        · intro r hr a hfun
          obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hr
          have hmem : ∀ x y, (x, y) ∈ r ↔ @Language.Formula.Realize L ℕ (strOf E) _ φ
              (Sum.elim Subtype.val ![x, y]) := fun x y => Set.ext_iff.1 hφ ![x, y]
          have hz := (replF_iff mem φ ⟨a, trivial⟩ (j ∘ Subtype.val)).2 (hN.repl _ _ _)
          have hn := (replF_iff E φ ⟨a, trivial⟩ Subtype.val).1 ((T _ _).2 hz)
          obtain ⟨b, hb⟩ := hn (fun x hx => by
            obtain ⟨y, hy, huniq⟩ := hfun x hx
            exact ⟨y, (hmem x y).1 hy, fun y' hy' => huniq y' ((hmem x y').2 hy')⟩)
          exact ⟨b, fun y => (hb y).trans
            (exists_congr fun x => and_congr Iff.rfl (hmem x y).symm)⟩
      choice := (choiceS_iff E).1 (TS _ ((choiceS_iff mem).2 hN.choice)) }

theorem ground_model : ∃ (M : Type) (E : M → M → Prop), ModelsZFC E := by
  haveI := z_infinite
  obtain ⟨E, hE, -⟩ := descend zmem zfset_axioms
  exact ⟨ℕ, E, hE⟩

section SyntaxC

variable {α : Type} {n : ℕ}

def inst {m : ℕ} (φ : L.Formula (Fin m)) (g : Fin m → α ⊕ Fin n) : L.BoundedFormula α n :=
  (Language.BoundedFormula.relabel g (φ : L.BoundedFormula (Fin m) 0) : L.BoundedFormula α (n + 0))

abbrev eqF (s t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n := Language.Term.bdEqual s t

end SyntaxC

section SemC

variable {N : Type u} (mem : N → N → Prop)

theorem realize_inst {α : Type} {m n : ℕ} (φ : L.Formula (Fin m)) (g : Fin m → α ⊕ Fin n)
    (v : α → N) (xs : Fin n → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) α n (inst φ g) v xs ↔
      @Language.BoundedFormula.Realize L N (strOf mem) _ 0 φ
        (fun i => Sum.elim v xs (g i)) default := by
  letI := strOf mem
  rw [inst, Language.BoundedFormula.realize_relabel]
  have h1 : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ g) = fun i => Sum.elim v xs (g i) := by
    funext i
    show Sum.elim v (xs ∘ Fin.castAdd 0) (g i) = Sum.elim v xs (g i)
    rcases g i with x | x <;> rfl
  rw [h1]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

def Injects' (a b : N) : Prop :=
  ∃ f, FunctionFrom' mem f a b ∧ ∀ x y z, Relates' mem f x z → Relates' mem f y z → x = y

def SubsetOf' (a b : N) : Prop := ∀ x, mem x a → mem x b

def PowerSetOf' (p a : N) : Prop := ∀ x, mem x p ↔ SubsetOf' mem x a

def InductiveSet' (a : N) : Prop :=
  (∃ e, mem e a ∧ ∀ x, ¬ mem x e) ∧
  ∀ x, mem x a → ∃ s, mem s a ∧ ∀ y, mem y s ↔ mem y x ∨ y = x

def IsOmega' (w : N) : Prop :=
  InductiveSet' mem w ∧ ∀ a, InductiveSet' mem a → SubsetOf' mem w a

def TransitiveSet' (a : N) : Prop := ∀ x, mem x a → SubsetOf' mem x a

def IsOrdinal' (a : N) : Prop :=
  TransitiveSet' mem a ∧ ∀ x, mem x a → TransitiveSet' mem x

def NextCardinal' (a b : N) : Prop :=
  IsOrdinal' mem b ∧ ¬ Injects' mem b a ∧ ∀ c, mem c b → Injects' mem c a

def IsPO' (a p : N) : Prop :=
  (∀ x, mem x a → Relates' mem p x x) ∧
  (∀ x y z, mem x a → mem y a → mem z a →
    Relates' mem p x y → Relates' mem p y z → Relates' mem p x z) ∧
  (∀ x y, mem x a → mem y a → Relates' mem p x y → Relates' mem p y x → x = y)

def IsLO' (a r : N) : Prop :=
  IsPO' mem a r ∧ ∀ x y, mem x a → mem y a → Relates' mem r x y ∨ Relates' mem r y x

def Dense' (a r d : N) : Prop :=
  SubsetOf' mem d a ∧
  ((∃ x, mem x a) → ∃ x, mem x a ∧ mem x d) ∧
  (∀ l, mem l a → (∃ x, mem x a ∧ (Relates' mem r l x ∧ ¬ l = x)) →
    ∃ x, mem x a ∧ (mem x d ∧ (Relates' mem r l x ∧ ¬ l = x))) ∧
  (∀ h, mem h a → (∃ x, mem x a ∧ (Relates' mem r x h ∧ ¬ x = h)) →
    ∃ x, mem x a ∧ (mem x d ∧ (Relates' mem r x h ∧ ¬ x = h))) ∧
  (∀ l h, mem l a → mem h a →
    (∃ x, mem x a ∧ ((Relates' mem r l x ∧ ¬ l = x) ∧ (Relates' mem r x h ∧ ¬ x = h))) →
    ∃ x, mem x a ∧ (mem x d ∧
      ((Relates' mem r l x ∧ ¬ l = x) ∧ (Relates' mem r x h ∧ ¬ x = h))))

def HasSep' (w p a : N) : Prop :=
  ∃ r d, RelationOn' mem r a a ∧ (IsLO' mem a r ∧
    ((∀ x y, mem x a → mem y a → Relates' mem p x y → Relates' mem r x y) ∧
      (Injects' mem d w ∧ Dense' mem a r d)))

def Chi' : Prop :=
  ∃ w w₁ w₂ reals p : N,
    IsOmega' mem w ∧ (NextCardinal' mem w w₁ ∧ (NextCardinal' mem w₁ w₂ ∧
    (PowerSetOf' mem reals w ∧ (¬ Injects' mem reals w₁ ∧
    (RelationOn' mem p w₂ w₂ ∧ (IsPO' mem w₂ p ∧
    ((∀ a, mem a w₂ → HasSep' mem w p a) ∧
    ¬ HasSep' mem w p w₂)))))))

end SemC

def pairP : L.Formula (Fin 3) :=
  ∀' ((mF (bv 0) (fv 0)).iff (eqF (bv 0) (fv 1) ⊔ eqF (bv 0) (fv 2)))

def opP : L.Formula (Fin 3) :=
  ∃' ∃' (inst pairP ![Sum.inr 0, Sum.inl 1, Sum.inl 1] ⊓
    (inst pairP ![Sum.inr 1, Sum.inl 1, Sum.inl 2] ⊓
      inst pairP ![Sum.inl 0, Sum.inr 0, Sum.inr 1]))

def relP : L.Formula (Fin 3) :=
  ∃' (mF (bv 0) (fv 0) ⊓ inst opP ![Sum.inr 0, Sum.inl 1, Sum.inl 2])

def relOnP : L.Formula (Fin 3) :=
  ∀' ((mF (bv 0) (fv 0)).imp
    (∃' ∃' (mF (bv 1) (fv 1) ⊓ (mF (bv 2) (fv 2) ⊓
      inst opP ![Sum.inr 0, Sum.inr 1, Sum.inr 2]))))

def funP : L.Formula (Fin 3) :=
  inst relOnP ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ⊓
  ∀' ((mF (bv 0) (fv 1)).imp
    (∃' ((mF (bv 1) (fv 2) ⊓ inst relP ![Sum.inl 0, Sum.inr 0, Sum.inr 1]) ⊓
      ∀' ((mF (bv 2) (fv 2) ⊓ inst relP ![Sum.inl 0, Sum.inr 0, Sum.inr 2]).imp
        (eqF (bv 2) (bv 1))))))

def injP : L.Formula (Fin 2) :=
  ∃' (inst funP ![Sum.inr 0, Sum.inl 0, Sum.inl 1] ⊓
    ∀' ∀' ∀' ((inst relP ![Sum.inr 0, Sum.inr 1, Sum.inr 3]).imp
      ((inst relP ![Sum.inr 0, Sum.inr 2, Sum.inr 3]).imp (eqF (bv 1) (bv 2)))))

def subP : L.Formula (Fin 2) :=
  ∀' ((mF (bv 0) (fv 0)).imp (mF (bv 0) (fv 1)))

def powP : L.Formula (Fin 2) :=
  ∀' ((mF (bv 0) (fv 0)).iff (inst subP ![Sum.inr 0, Sum.inl 1]))

def indP : L.Formula (Fin 1) :=
  (∃' (mF (bv 0) (fv 0) ⊓ ∀' ∼(mF (bv 1) (bv 0)))) ⊓
  ∀' ((mF (bv 0) (fv 0)).imp
    (∃' (mF (bv 1) (fv 0) ⊓
      ∀' ((mF (bv 2) (bv 1)).iff (mF (bv 2) (bv 0) ⊔ eqF (bv 2) (bv 0))))))

def omegaP : L.Formula (Fin 1) :=
  inst indP ![Sum.inl 0] ⊓
  ∀' ((inst indP ![Sum.inr 0]).imp (inst subP ![Sum.inl 0, Sum.inr 0]))

def transP : L.Formula (Fin 1) :=
  ∀' ((mF (bv 0) (fv 0)).imp (inst subP ![Sum.inr 0, Sum.inl 0]))

def ordP : L.Formula (Fin 1) :=
  inst transP ![Sum.inl 0] ⊓ ∀' ((mF (bv 0) (fv 0)).imp (inst transP ![Sum.inr 0]))

def nextP : L.Formula (Fin 2) :=
  inst ordP ![Sum.inl 1] ⊓ (∼(inst injP ![Sum.inl 1, Sum.inl 0]) ⊓
    ∀' ((mF (bv 0) (fv 1)).imp (inst injP ![Sum.inr 0, Sum.inl 0])))

def poP : L.Formula (Fin 2) :=
  (∀' ((mF (bv 0) (fv 0)).imp (inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 0]))) ⊓
  ((∀' ∀' ∀' ((mF (bv 0) (fv 0)).imp ((mF (bv 1) (fv 0)).imp ((mF (bv 2) (fv 0)).imp
    ((inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 1]).imp
      ((inst relP ![Sum.inl 1, Sum.inr 1, Sum.inr 2]).imp
        (inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 2]))))))) ⊓
  (∀' ∀' ((mF (bv 0) (fv 0)).imp ((mF (bv 1) (fv 0)).imp
    ((inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 1]).imp
      ((inst relP ![Sum.inl 1, Sum.inr 1, Sum.inr 0]).imp (eqF (bv 0) (bv 1))))))))

def loP : L.Formula (Fin 2) :=
  inst poP ![Sum.inl 0, Sum.inl 1] ⊓
  ∀' ∀' ((mF (bv 0) (fv 0)).imp ((mF (bv 1) (fv 0)).imp
    (inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 1] ⊔
      inst relP ![Sum.inl 1, Sum.inr 1, Sum.inr 0])))

def dense0 : L.Formula (Fin 3) :=
  (∃' (mF (bv 0) (fv 0))).imp (∃' (mF (bv 0) (fv 0) ⊓ mF (bv 0) (fv 2)))

def denseL : L.Formula (Fin 3) :=
  ∀' ((mF (bv 0) (fv 0)).imp
    ((∃' (mF (bv 1) (fv 0) ⊓
      (inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 1] ⊓ ∼(eqF (bv 0) (bv 1))))).imp
     (∃' (mF (bv 1) (fv 0) ⊓ (mF (bv 1) (fv 2) ⊓
      (inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 1] ⊓ ∼(eqF (bv 0) (bv 1))))))))

def denseH : L.Formula (Fin 3) :=
  ∀' ((mF (bv 0) (fv 0)).imp
    ((∃' (mF (bv 1) (fv 0) ⊓
      (inst relP ![Sum.inl 1, Sum.inr 1, Sum.inr 0] ⊓ ∼(eqF (bv 1) (bv 0))))).imp
     (∃' (mF (bv 1) (fv 0) ⊓ (mF (bv 1) (fv 2) ⊓
      (inst relP ![Sum.inl 1, Sum.inr 1, Sum.inr 0] ⊓ ∼(eqF (bv 1) (bv 0))))))))

def denseLH : L.Formula (Fin 3) :=
  ∀' ∀' ((mF (bv 0) (fv 0)).imp ((mF (bv 1) (fv 0)).imp
    ((∃' (mF (bv 2) (fv 0) ⊓
      ((inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 2] ⊓ ∼(eqF (bv 0) (bv 2))) ⊓
       (inst relP ![Sum.inl 1, Sum.inr 2, Sum.inr 1] ⊓ ∼(eqF (bv 2) (bv 1)))))).imp
     (∃' (mF (bv 2) (fv 0) ⊓ (mF (bv 2) (fv 2) ⊓
      ((inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 2] ⊓ ∼(eqF (bv 0) (bv 2))) ⊓
       (inst relP ![Sum.inl 1, Sum.inr 2, Sum.inr 1] ⊓ ∼(eqF (bv 2) (bv 1))))))))))

def denseP : L.Formula (Fin 3) :=
  inst subP ![Sum.inl 2, Sum.inl 0] ⊓
    (inst dense0 ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ⊓
    (inst denseL ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ⊓
    (inst denseH ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ⊓
     inst denseLH ![Sum.inl 0, Sum.inl 1, Sum.inl 2])))

def sepP : L.Formula (Fin 3) :=
  ∃' ∃' (inst relOnP ![Sum.inr 0, Sum.inl 2, Sum.inl 2] ⊓
    (inst loP ![Sum.inl 2, Sum.inr 0] ⊓
    ((∀' ∀' ((mF (bv 2) (fv 2)).imp ((mF (bv 3) (fv 2)).imp
      ((inst relP ![Sum.inl 1, Sum.inr 2, Sum.inr 3]).imp
        (inst relP ![Sum.inr 0, Sum.inr 2, Sum.inr 3]))))) ⊓
    (inst injP ![Sum.inr 1, Sum.inl 0] ⊓
      inst denseP ![Sum.inl 2, Sum.inr 0, Sum.inr 1]))))

def chiS : L.Sentence :=
  ∃' ∃' ∃' ∃' ∃' (inst omegaP ![Sum.inr 0] ⊓
    (inst nextP ![Sum.inr 0, Sum.inr 1] ⊓
    (inst nextP ![Sum.inr 1, Sum.inr 2] ⊓
    (inst powP ![Sum.inr 3, Sum.inr 0] ⊓
    (∼(inst injP ![Sum.inr 3, Sum.inr 1]) ⊓
    (inst relOnP ![Sum.inr 4, Sum.inr 2, Sum.inr 2] ⊓
    (inst poP ![Sum.inr 2, Sum.inr 4] ⊓
    ((∀' ((mF (bv 5) (bv 2)).imp (inst sepP ![Sum.inr 0, Sum.inr 4, Sum.inr 5]))) ⊓
    ∼(inst sepP ![Sum.inr 0, Sum.inr 4, Sum.inr 2])))))))))

section MeaningC

variable {N : Type u} (mem : N → N → Prop)

@[simp] theorem realize_pairP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 pairP v xs ↔ PairOf' mem (v 0) (v 1) (v 2) := by
  simp [pairP, PairOf', Language.Formula.Realize, Fin.snoc]

@[simp] theorem realize_opP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 opP v xs ↔
      OrderedPairOf' mem (v 0) (v 1) (v 2) := by
  simp [opP, OrderedPairOf', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_relP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 relP v xs ↔ Relates' mem (v 0) (v 1) (v 2) := by
  simp [relP, Relates', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_relOnP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 relOnP v xs ↔
      RelationOn' mem (v 0) (v 1) (v 2) := by
  simp [relOnP, RelationOn', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_funP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 funP v xs ↔
      FunctionFrom' mem (v 0) (v 1) (v 2) := by
  simp [funP, FunctionFrom', Language.Formula.Realize, Fin.snoc, realize_inst, ExistsUnique]

@[simp] theorem realize_injP (v : Fin 2 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 injP v xs ↔ Injects' mem (v 0) (v 1) := by
  simp [injP, Injects', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_subP (v : Fin 2 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 subP v xs ↔ SubsetOf' mem (v 0) (v 1) := by
  simp [subP, SubsetOf', Language.Formula.Realize, Fin.snoc]

@[simp] theorem realize_powP (v : Fin 2 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 powP v xs ↔ PowerSetOf' mem (v 0) (v 1) := by
  simp [powP, PowerSetOf', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_indP (v : Fin 1 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 indP v xs ↔ InductiveSet' mem (v 0) := by
  simp [indP, InductiveSet', Language.Formula.Realize, Fin.snoc]

@[simp] theorem realize_omegaP (v : Fin 1 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 omegaP v xs ↔ IsOmega' mem (v 0) := by
  simp [omegaP, IsOmega', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_transP (v : Fin 1 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 transP v xs ↔ TransitiveSet' mem (v 0) := by
  simp [transP, TransitiveSet', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_ordP (v : Fin 1 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 ordP v xs ↔ IsOrdinal' mem (v 0) := by
  simp [ordP, IsOrdinal', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_nextP (v : Fin 2 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 nextP v xs ↔ NextCardinal' mem (v 0) (v 1) := by
  simp [nextP, NextCardinal', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_poP (v : Fin 2 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 poP v xs ↔ IsPO' mem (v 0) (v 1) := by
  simp [poP, IsPO', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_loP (v : Fin 2 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 loP v xs ↔ IsLO' mem (v 0) (v 1) := by
  simp [loP, IsLO', Language.Formula.Realize, Fin.snoc, realize_inst]

@[simp] theorem realize_denseP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 denseP v xs ↔
      Dense' mem (v 0) (v 1) (v 2) := by
  simp [denseP, dense0, denseL, denseH, denseLH, Dense', Language.Formula.Realize, Fin.snoc,
    realize_inst]

@[simp] theorem realize_sepP (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 sepP v xs ↔
      HasSep' mem (v 0) (v 1) (v 2) := by
  simp [sepP, HasSep', Language.Formula.Realize, Fin.snoc, realize_inst]

theorem chiS_iff : @Language.Sentence.Realize L N (strOf mem) chiS ↔ Chi' mem := by
  simp [chiS, Chi', Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc, realize_inst]

end MeaningC

section Bridge

variable {M : Type} (E : M → M → Prop)

theorem ibo_nn {X : Type} (le : X → X → Prop) (x : X) : InBasicOpen le none none x := by
  simp [InBasicOpen]

theorem ibo_sn {X : Type} (le : X → X → Prop) (l x : X) :
    InBasicOpen le (some l) none x ↔ (le l x ∧ l ≠ x) := by
  simp [InBasicOpen]

theorem ibo_ns {X : Type} (le : X → X → Prop) (h x : X) :
    InBasicOpen le none (some h) x ↔ (le x h ∧ x ≠ h) := by
  simp [InBasicOpen]

theorem ibo_ss {X : Type} (le : X → X → Prop) (l h x : X) :
    InBasicOpen le (some l) (some h) x ↔ ((le l x ∧ l ≠ x) ∧ (le x h ∧ x ≠ h)) := by
  simp [InBasicOpen]

theorem po_iff (a p : M) :
    IsPO' E a p ↔ IsPartialOrder (Members E a) (OnMembers E a p) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact
      { refl := fun x => h1 x.1 x.2
        trans := fun x y z hxy hyz => h2 x.1 y.1 z.1 x.2 y.2 z.2 hxy hyz
        antisymm := fun x y hxy hyx => Subtype.ext (h3 x.1 y.1 x.2 y.2 hxy hyx) }
  · intro h
    exact ⟨fun x hx => h.refl ⟨x, hx⟩,
      fun x y z hx hy hz hxy hyz => h.trans ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz,
      fun x y hx hy hxy hyx => congrArg Subtype.val (h.antisymm ⟨x, hx⟩ ⟨y, hy⟩ hxy hyx)⟩

theorem lo_iff (a r : M) :
    IsLO' E a r ↔ IsLinearOrder (Members E a) (OnMembers E a r) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hp := (po_iff E a r).1 h1
    exact
      { refl := hp.refl
        trans := hp.trans
        antisymm := hp.antisymm
        total := fun x y => h2 x.1 y.1 x.2 y.2 }
  · intro h
    exact ⟨(po_iff E a r).2 h.toIsPartialOrder, fun x y hx hy => h.total ⟨x, hx⟩ ⟨y, hy⟩⟩

theorem dense_iff (a r d : M) : Dense' E a r d ↔ DenseInOrder E a r d := by
  constructor
  · rintro ⟨hs, h0, hl, hh, hlh⟩
    refine ⟨hs, ?_⟩
    rintro (_ | l) (_ | h) ⟨x, hx⟩
    · obtain ⟨y, hya, hyd⟩ := h0 ⟨x.1, x.2⟩
      exact ⟨⟨y, hya⟩, hyd, ibo_nn _ _⟩
    · have hx' := (ibo_ns _ _ _).1 hx
      obtain ⟨y, hya, hyd, hr, hne⟩ :=
        hh h.1 h.2 ⟨x.1, x.2, hx'.1, fun e => hx'.2 (Subtype.ext e)⟩
      exact ⟨⟨y, hya⟩, hyd, (ibo_ns _ _ _).2 ⟨hr, fun e => hne (congrArg Subtype.val e)⟩⟩
    · have hx' := (ibo_sn _ _ _).1 hx
      obtain ⟨y, hya, hyd, hr, hne⟩ :=
        hl l.1 l.2 ⟨x.1, x.2, hx'.1, fun e => hx'.2 (Subtype.ext e)⟩
      exact ⟨⟨y, hya⟩, hyd, (ibo_sn _ _ _).2 ⟨hr, fun e => hne (congrArg Subtype.val e)⟩⟩
    · have hx' := (ibo_ss _ _ _ _).1 hx
      obtain ⟨y, hya, hyd, ⟨hr1, hne1⟩, hr2, hne2⟩ :=
        hlh l.1 h.1 l.2 h.2 ⟨x.1, x.2, ⟨hx'.1.1, fun e => hx'.1.2 (Subtype.ext e)⟩,
          hx'.2.1, fun e => hx'.2.2 (Subtype.ext e)⟩
      exact ⟨⟨y, hya⟩, hyd, (ibo_ss _ _ _ _).2
        ⟨⟨hr1, fun e => hne1 (congrArg Subtype.val e)⟩,
          hr2, fun e => hne2 (congrArg Subtype.val e)⟩⟩
  · rintro ⟨hs, H⟩
    refine ⟨hs, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hyd, -⟩ := H none none ⟨⟨x, hx⟩, ibo_nn _ _⟩
      exact ⟨y.1, y.2, hyd⟩
    · rintro l hl ⟨x, hx, hr, hne⟩
      obtain ⟨y, hyd, hy⟩ := H (some ⟨l, hl⟩) none
        ⟨⟨x, hx⟩, (ibo_sn _ _ _).2 ⟨hr, fun e => hne (congrArg Subtype.val e)⟩⟩
      have hy' := (ibo_sn _ _ _).1 hy
      exact ⟨y.1, y.2, hyd, hy'.1, fun e => hy'.2 (Subtype.ext e)⟩
    · rintro h hh ⟨x, hx, hr, hne⟩
      obtain ⟨y, hyd, hy⟩ := H none (some ⟨h, hh⟩)
        ⟨⟨x, hx⟩, (ibo_ns _ _ _).2 ⟨hr, fun e => hne (congrArg Subtype.val e)⟩⟩
      have hy' := (ibo_ns _ _ _).1 hy
      exact ⟨y.1, y.2, hyd, hy'.1, fun e => hy'.2 (Subtype.ext e)⟩
    · rintro l h hl hh ⟨x, hx, ⟨hr1, hne1⟩, hr2, hne2⟩
      obtain ⟨y, hyd, hy⟩ := H (some ⟨l, hl⟩) (some ⟨h, hh⟩)
        ⟨⟨x, hx⟩, (ibo_ss _ _ _ _).2 ⟨⟨hr1, fun e => hne1 (congrArg Subtype.val e)⟩,
          hr2, fun e => hne2 (congrArg Subtype.val e)⟩⟩
      have hy' := (ibo_ss _ _ _ _).1 hy
      exact ⟨y.1, y.2, hyd, ⟨hy'.1.1, fun e => hy'.1.2 (Subtype.ext e)⟩,
        hy'.2.1, fun e => hy'.2.2 (Subtype.ext e)⟩

theorem sep_iff (w p a : M) : HasSep' E w p a ↔ HasSeparableExtension E w p a := by
  constructor
  · rintro ⟨r, d, h1, h2, h3, h4, h5⟩
    exact ⟨r, d, h1, (lo_iff E a r).1 h2, fun x y hxy => h3 x.1 y.1 x.2 y.2 hxy, h4,
      (dense_iff E a r d).1 h5⟩
  · rintro ⟨r, d, h1, h2, h3, h4, h5⟩
    exact ⟨r, d, h1, (lo_iff E a r).2 h2, fun x y hx hy hxy => h3 ⟨x, hx⟩ ⟨y, hy⟩ hxy, h4,
      (dense_iff E a r d).2 h5⟩

theorem chi_iff_tail : Chi' E ↔
    ∃ w w₁ w₂ reals p : M,
      IsOmega E w ∧ NextCardinal E w w₁ ∧ NextCardinal E w₁ w₂ ∧
      PowerSetOf E reals w ∧ ¬ Injects E reals w₁ ∧
      RelationOn E p w₂ w₂ ∧ IsPartialOrder (Members E w₂) (OnMembers E w₂ p) ∧
      (∀ a, E a w₂ → HasSeparableExtension E w p a) ∧
      ¬ HasSeparableExtension E w p w₂ := by
  constructor
  · rintro ⟨w, w₁, w₂, reals, p, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨w, w₁, w₂, reals, p, h1, h2, h3, h4, h5, h6, (po_iff E w₂ p).1 h7,
      fun a ha => (sep_iff E w p a).1 (h8 a ha), fun h => h9 ((sep_iff E w p w₂).2 h)⟩
  · rintro ⟨w, w₁, w₂, reals, p, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨w, w₁, w₂, reals, p, h1, h2, h3, h4, h5, h6, (po_iff E w₂ p).2 h7,
      fun a ha => (sep_iff E w p a).2 (h8 a ha), fun h => h9 ((sep_iff E w p w₂).1 h)⟩

end Bridge

theorem landing {N : Type u} (mem : N → N → Prop) [Infinite N] (hN : ZFCAxioms mem)
    (hχ : Chi' mem) : type_of% @OMA.S_mo_271154.main := by
  obtain ⟨E, hE, hT⟩ := descend mem hN
  have h : Chi' E := (chiS_iff E).1 (hT chiS ((chiS_iff mem).2 hχ))
  exact ⟨ℕ, E, hE, (chi_iff_tail E).1 h⟩

theorem landing_converse (h : type_of% @OMA.S_mo_271154.main) :
    ∃ (M : Type) (E : M → M → Prop), ModelsZFC E ∧ Chi' E := by
  obtain ⟨M, E, hZ, ht⟩ := h
  exact ⟨M, E, hZ, (chi_iff_tail E).2 ht⟩

theorem main_of_ambient (h : Chi' zmem) : type_of% @OMA.S_mo_271154.main :=
  haveI := z_infinite
  landing zmem zfset_axioms h

theorem infinite_of_axioms {N : Type u} (mem : N → N → Prop) (h : ZFCAxioms mem) :
    Infinite N := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨e, he⟩ := h.empty
  choose s hs using fun x => h.pairing x x
  have hmem : ∀ x, mem x (s x) := fun x => (hs x x).2 (Or.inl rfl)
  have hinj : Function.Injective s := by
    intro x y hxy
    have h1 : mem x (s y) := hxy ▸ hmem x
    exact ((hs y x).1 h1).elim id id
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj e
  exact he x (hx ▸ hmem x)

structure BVS (B : Type v) [CompleteBooleanAlgebra B] (X : Type u) where
  eq : X → X → B
  mem : X → X → B
  eq_refl : ∀ x, eq x x = ⊤
  eq_symm : ∀ x y, eq x y ≤ eq y x
  eq_trans : ∀ x y z, eq x y ⊓ eq y z ≤ eq x z
  mem_left : ∀ x x' y, eq x x' ⊓ mem x y ≤ mem x' y
  mem_right : ∀ x y y', eq y y' ⊓ mem x y ≤ mem x y'

structure Ult (B : Type v) [CompleteBooleanAlgebra B] where
  carrier : Set B
  top_mem : ⊤ ∈ carrier
  up : ∀ {a b}, a ∈ carrier → a ≤ b → b ∈ carrier
  inf_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  compl_mem_iff : ∀ a, aᶜ ∈ carrier ↔ a ∉ carrier

namespace BVS

variable {B : Type v} [CompleteBooleanAlgebra B] {X : Type u} (S : BVS B X)

def tval {γ : Type} (v : γ → X) : L.Term γ → X
  | .var i => v i
  | .func f _ => Empty.elim f

def val : ∀ {α : Type} {n : ℕ}, L.BoundedFormula α n → (α → X) → (Fin n → X) → B
  | _, _, .falsum, _, _ => ⊥
  | _, _, .equal t₁ t₂, v, xs => S.eq (tval (Sum.elim v xs) t₁) (tval (Sum.elim v xs) t₂)
  | _, _, .rel .mem ts, v, xs =>
      S.mem (tval (Sum.elim v xs) (ts 0)) (tval (Sum.elim v xs) (ts 1))
  | _, _, .imp φ ψ, v, xs => val φ v xs ⇨ val ψ v xs
  | _, _, .all φ, v, xs => ⨅ x, val φ v (Fin.snoc xs x)

section valLemmas

variable {α : Type} {n : ℕ} (v : α → X) (xs : Fin n → X)

theorem val_falsum :
    S.val (Language.BoundedFormula.falsum : L.BoundedFormula α n) v xs = ⊥ := by simp only [val]

theorem val_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    S.val (Language.BoundedFormula.equal t₁ t₂) v xs =
      S.eq (tval (Sum.elim v xs) t₁) (tval (Sum.elim v xs) t₂) := by simp only [val]

theorem val_mem (ts : Fin 2 → L.Term (α ⊕ Fin n)) :
    S.val (Language.BoundedFormula.rel (SetRelation.mem : L.Relations 2) ts) v xs =
      S.mem (tval (Sum.elim v xs) (ts 0)) (tval (Sum.elim v xs) (ts 1)) := by simp only [val]

theorem val_imp (φ ψ : L.BoundedFormula α n) :
    S.val (φ.imp ψ) v xs = S.val φ v xs ⇨ S.val ψ v xs := by simp only [val]

theorem val_all (φ : L.BoundedFormula α (n + 1)) :
    S.val (φ.all) v xs = ⨅ x, S.val φ v (Fin.snoc xs x) := by simp only [val]

theorem val_not (φ : L.BoundedFormula α n) : S.val (∼φ) v xs = (S.val φ v xs)ᶜ := by
  show S.val (φ.imp Language.BoundedFormula.falsum) v xs = _
  rw [val_imp, val_falsum, himp_bot]

theorem val_ex (φ : L.BoundedFormula α (n + 1)) :
    S.val (∃' φ) v xs = ⨆ x, S.val φ v (Fin.snoc xs x) := by
  show S.val ((∼φ).all.imp Language.BoundedFormula.falsum) v xs = _
  rw [val_imp, val_falsum, himp_bot, val_all, compl_iInf]
  congr 1
  funext x
  rw [val_not, compl_compl]

theorem tval_var {γ : Type} (w : γ → X) (i : γ) :
    tval w (Language.Term.var i : L.Term γ) = w i := by
  simp only [tval]

theorem val_mF (s t : L.Term (α ⊕ Fin n)) :
    S.val (mF s t) v xs = S.mem (tval (Sum.elim v xs) s) (tval (Sum.elim v xs) t) := by
  show S.val (Language.BoundedFormula.rel (SetRelation.mem : L.Relations 2) ![s, t]) v xs = _
  rw [val_mem]
  rfl

theorem val_eqF (s t : L.Term (α ⊕ Fin n)) :
    S.val (Language.Term.bdEqual s t) v xs =
      S.eq (tval (Sum.elim v xs) s) (tval (Sum.elim v xs) t) := by
  show S.val (Language.BoundedFormula.equal s t) v xs = _
  rw [val_equal]

theorem val_inf (φ ψ : L.BoundedFormula α n) :
    S.val (φ ⊓ ψ) v xs = S.val φ v xs ⊓ S.val ψ v xs := by
  show S.val (∼(φ.imp (∼ψ))) v xs = _
  rw [val_not, val_imp, val_not, himp_eq, compl_sup, compl_compl, compl_compl, inf_comm]

theorem val_sup (φ ψ : L.BoundedFormula α n) :
    S.val (φ ⊔ ψ) v xs = S.val φ v xs ⊔ S.val ψ v xs := by
  show S.val ((∼φ).imp ψ) v xs = _
  rw [val_imp, val_not, himp_eq, compl_compl, sup_comm]

theorem val_iff (φ ψ : L.BoundedFormula α n) :
    S.val (φ.iff ψ) v xs =
      (S.val φ v xs ⇨ S.val ψ v xs) ⊓ (S.val ψ v xs ⇨ S.val φ v xs) := by
  show S.val (φ.imp ψ ⊓ ψ.imp φ) v xs = _
  rw [val_inf, val_imp, val_imp]

end valLemmas

theorem tval_congr {γ : Type} (w w' : γ → X) (d : B) (h : ∀ i, d ≤ S.eq (w i) (w' i))
    (t : L.Term γ) : d ≤ S.eq (tval w t) (tval w' t) := by
  cases t with
  | var i => exact h i
  | func f _ => exact Empty.elim f

theorem val_congr {α : Type} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ (v v' : α → X) (xs xs' : Fin n → X) (d : B), (∀ i, d ≤ S.eq (v i) (v' i)) →
      (∀ j, d ≤ S.eq (xs j) (xs' j)) → d ⊓ S.val φ v xs ≤ S.val φ v' xs' := by
  induction φ with
  | falsum =>
    intro v v' xs xs' d _ _
    rw [val_falsum, val_falsum]
    exact inf_le_right
  | equal t₁ t₂ =>
    intro v v' xs xs' d hv hx
    rw [val_equal, val_equal]
    have hw : ∀ i, d ≤ S.eq (Sum.elim v xs i) (Sum.elim v' xs' i) := by
      rintro (i | j)
      · exact hv i
      · exact hx j
    have h1 := S.tval_congr _ _ d hw t₁
    have h2 := S.tval_congr _ _ d hw t₂
    refine le_trans ?_ (S.eq_trans _ (tval (Sum.elim v xs) t₂) _)
    refine le_inf ?_ (inf_le_left.trans h2)
    refine le_trans ?_ (S.eq_trans _ (tval (Sum.elim v xs) t₁) _)
    exact le_inf (inf_le_left.trans (h1.trans (S.eq_symm _ _))) inf_le_right
  | rel R ts =>
    intro v v' xs xs' d hv hx
    cases R
    rw [val_mem, val_mem]
    have hw : ∀ i, d ≤ S.eq (Sum.elim v xs i) (Sum.elim v' xs' i) := by
      rintro (i | j)
      · exact hv i
      · exact hx j
    have h1 := S.tval_congr _ _ d hw (ts 0)
    have h2 := S.tval_congr _ _ d hw (ts 1)
    refine le_trans ?_ (S.mem_right _ (tval (Sum.elim v xs) (ts 1)) _)
    refine le_inf (inf_le_left.trans h2) ?_
    refine le_trans ?_ (S.mem_left (tval (Sum.elim v xs) (ts 0)) _ _)
    exact le_inf (inf_le_left.trans h1) inf_le_right
  | imp φ ψ ihφ ihψ =>
    intro v v' xs xs' d hv hx
    rw [val_imp, val_imp, le_himp_iff]
    have hv' : ∀ i, d ≤ S.eq (v' i) (v i) := fun i => (hv i).trans (S.eq_symm _ _)
    have hx' : ∀ j, d ≤ S.eq (xs' j) (xs j) := fun j => (hx j).trans (S.eq_symm _ _)
    have h1 : d ⊓ S.val φ v' xs' ≤ S.val φ v xs := ihφ v' v xs' xs d hv' hx'
    refine le_trans ?_ (ihψ v v' xs xs' d hv hx)
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    have h2 : d ⊓ (S.val φ v xs ⇨ S.val ψ v xs) ⊓ S.val φ v' xs' ≤
        (S.val φ v xs ⇨ S.val ψ v xs) ⊓ S.val φ v xs :=
      le_inf (inf_le_left.trans inf_le_right)
        (le_trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right) h1)
    exact h2.trans himp_inf_le
  | all φ ih =>
    intro v v' xs xs' d hv hx
    rw [val_all, val_all]
    refine le_iInf fun x => ?_
    refine le_trans (inf_le_inf_left d (iInf_le _ x)) ?_
    refine ih v v' (Fin.snoc xs x) (Fin.snoc xs' x) d hv ?_
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [S.eq_refl]
    · simpa using hx k

def MinPrinciple : Prop :=
  ∀ {α : Type} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (v : α → X) (xs : Fin n → X),
    ∃ x, S.val φ v (Fin.snoc xs x) ≤ ⨅ y, S.val φ v (Fin.snoc xs y)

def Mixing : Prop :=
  ∀ (ι : Type v) (a : ι → B) (x : ι → X), (∀ i j, i ≠ j → Disjoint (a i) (a j)) →
    ∃ y, ∀ i, a i ≤ S.eq y (x i)

theorem max_principle (hmix : S.Mixing) (P : X → B) (hP : ∀ x y, S.eq x y ⊓ P x ≤ P y) :
    ∃ x₀, ⨆ y, P y ≤ P x₀ := by
  classical
  let ι : Type v := Set.range P
  have hy : ∀ b : ι, ∃ y, P y = b.1 := fun b => b.2
  choose y hy using hy
  let lt : ι → ι → Prop := WellOrderingRel
  let s : ι → B := fun b => ⨆ (c : ι) (_ : lt c b), c.1
  let a : ι → B := fun b => b.1 \ s b
  have hdis : ∀ i j, i ≠ j → Disjoint (a i) (a j) := by
    have key : ∀ i j, lt j i → Disjoint (a i) (a j) := by
      intro i j hji
      have h1 : a j ≤ s i :=
        le_trans sdiff_le (le_iSup₂ (f := fun (c : ι) (_ : lt c i) => c.1) j hji)
      exact (disjoint_sdiff_self_left).mono_right h1
    intro i j hij
    rcases trichotomous_of lt i j with h | h | h
    · exact (key j i h).symm
    · exact absurd h hij
    · exact key i j h
  obtain ⟨x₀, hx₀⟩ := hmix ι a y hdis
  have hle : ∀ b : ι, a b ≤ P x₀ := by
    intro b
    have h1 : a b ≤ S.eq (y b) x₀ := (hx₀ b).trans (S.eq_symm _ _)
    have h2 : a b ≤ P (y b) := by rw [hy b]; exact sdiff_le
    exact (le_inf h1 h2).trans (hP _ _)
  have hcov : ∀ b : ι, b.1 ≤ ⨆ c, a c := by
    intro b
    induction b using (IsWellFounded.wf (r := lt)).induction with
    | _ b ih =>
      have h1 : b.1 ≤ s b ⊔ a b := sdiff_le_iff.1 le_rfl
      refine h1.trans (sup_le ?_ (le_iSup a b))
      exact iSup₂_le fun c hc => ih c hc
  refine ⟨x₀, iSup_le fun z => ?_⟩
  exact (hcov ⟨P z, z, rfl⟩).trans (iSup_le hle)

theorem minPrinciple_of_mixing (hmix : S.Mixing) : S.MinPrinciple := by
  intro α n φ v xs
  obtain ⟨x₀, hx₀⟩ := S.max_principle hmix (fun x => (S.val φ v (Fin.snoc xs x))ᶜ) (by
    intro x y
    have h : S.eq x y ⊓ S.val φ v (Fin.snoc xs y) ≤ S.val φ v (Fin.snoc xs x) := by
      refine S.val_congr φ v v (Fin.snoc xs y) (Fin.snoc xs x) (S.eq x y)
        (fun i => by rw [S.eq_refl]; exact le_top) ?_
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa using S.eq_symm x y
      · simp [S.eq_refl]
    show S.eq x y ⊓ (S.val φ v (Fin.snoc xs x))ᶜ ≤ (S.val φ v (Fin.snoc xs y))ᶜ
    rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    refine le_trans (le_inf ?_ (inf_le_left.trans inf_le_right)) (le_of_eq inf_compl_eq_bot)
    exact le_trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right) h)
  refine ⟨x₀, ?_⟩
  rw [← compl_le_compl_iff_le, compl_iInf]
  exact hx₀

variable (U : Ult B)

theorem Ult.bot_notMem : (⊥ : B) ∉ U.carrier := by
  intro h
  have h1 := (U.compl_mem_iff (⊤ : B)).1 (by simpa using h)
  exact h1 U.top_mem

theorem Ult.imp_mem (a b : B) : (a ⇨ b) ∈ U.carrier ↔ (a ∈ U.carrier → b ∈ U.carrier) := by
  constructor
  · intro h ha
    exact U.up (U.inf_mem h ha) himp_inf_le
  · intro h
    rw [himp_eq]
    by_cases ha : a ∈ U.carrier
    · exact U.up (h ha) le_sup_left
    · exact U.up ((U.compl_mem_iff a).2 ha) le_sup_right

def setoid : Setoid X where
  r x y := S.eq x y ∈ U.carrier
  iseqv :=
    { refl := fun x => by rw [S.eq_refl]; exact U.top_mem
      symm := fun {x y} h => U.up h (S.eq_symm x y)
      trans := fun {x y z} h1 h2 => U.up (U.inf_mem h1 h2) (S.eq_trans x y z) }

def Q : Type u := Quotient (S.setoid U)

def cls (x : X) : S.Q U := Quotient.mk (S.setoid U) x

theorem cls_eq (x y : X) : S.cls U x = S.cls U y ↔ S.eq x y ∈ U.carrier :=
  Quotient.eq (r := S.setoid U)

theorem cls_surj : Function.Surjective (S.cls U) := Quotient.mk_surjective

def memQ : S.Q U → S.Q U → Prop :=
  Quotient.lift₂ (s₁ := S.setoid U) (s₂ := S.setoid U) (fun x y => S.mem x y ∈ U.carrier)
    (by
      intro x y x' y' (hx : S.eq x x' ∈ U.carrier) (hy : S.eq y y' ∈ U.carrier)
      apply propext
      constructor
      · intro h
        have h1 : S.mem x' y ∈ U.carrier := U.up (U.inf_mem hx h) (S.mem_left x x' y)
        exact U.up (U.inf_mem hy h1) (S.mem_right x' y y')
      · intro h
        have hx' : S.eq x' x ∈ U.carrier := U.up hx (S.eq_symm x x')
        have hy' : S.eq y' y ∈ U.carrier := U.up hy (S.eq_symm y y')
        have h1 : S.mem x y' ∈ U.carrier := U.up (U.inf_mem hx' h) (S.mem_left x' x y')
        exact U.up (U.inf_mem hy' h1) (S.mem_right x y' y))

theorem memQ_cls (x y : X) : S.memQ U (S.cls U x) (S.cls U y) ↔ S.mem x y ∈ U.carrier := Iff.rfl

theorem realize_term {γ : Type} (v : γ → X) (t : L.Term γ) :
    @Language.Term.realize L (S.Q U) (strOf (S.memQ U)) γ (fun i => S.cls U (v i)) t =
      S.cls U (tval v t) := by
  cases t with
  | var i => rfl
  | func f _ => exact Empty.elim f

theorem elim_mk {α : Type} {n : ℕ} (v : α → X) (xs : Fin n → X) :
    (Sum.elim (fun i => S.cls U (v i)) (fun i => S.cls U (xs i)) : α ⊕ Fin n → S.Q U) =
      fun i => S.cls U (Sum.elim v xs i) := by
  funext i
  cases i <;> rfl

theorem snoc_mk {n : ℕ} (xs : Fin n → X) (x : X) :
    (Fin.snoc (fun i => S.cls U (xs i)) (S.cls U x) : Fin (n + 1) → S.Q U) =
      fun i => S.cls U ((Fin.snoc xs x : Fin (n + 1) → X) i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

theorem los (hmin : S.MinPrinciple) : ∀ {α : Type} {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → X) (xs : Fin n → X),
    @Language.BoundedFormula.Realize L (S.Q U) (strOf (S.memQ U)) α n φ
      (fun i => S.cls U (v i)) (fun i => S.cls U (xs i)) ↔ S.val φ v xs ∈ U.carrier := by
  intro α n φ
  induction φ with
  | falsum =>
    intro v xs
    rw [val_falsum]
    exact ⟨fun h => h.elim, fun h => (Ult.bot_notMem U h).elim⟩
  | equal t₁ t₂ =>
    intro v xs
    rw [val_equal, ← cls_eq, ← realize_term, ← realize_term, ← elim_mk]
    exact Iff.rfl
  | rel R ts =>
    intro v xs
    cases R
    rw [val_mem, ← memQ_cls, ← realize_term, ← realize_term, ← elim_mk]
    exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro v xs
    rw [val_imp, Ult.imp_mem, ← ihφ v xs, ← ihψ v xs]
    exact Iff.rfl
  | all φ ih =>
    intro v xs
    rw [val_all]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := hmin φ v xs
      refine U.up ((ih v (Fin.snoc xs x)).1 ?_) hx
      have h1 : @Language.BoundedFormula.Realize L (S.Q U) (strOf (S.memQ U)) _ _ φ
          (fun i => S.cls U (v i)) (Fin.snoc (fun i => S.cls U (xs i)) (S.cls U x)) :=
        h (S.cls U x)
      rw [snoc_mk] at h1
      exact h1
    · intro h q
      obtain ⟨x, rfl⟩ := S.cls_surj U q
      show @Language.BoundedFormula.Realize L (S.Q U) (strOf (S.memQ U)) _ _ φ
          (fun i => S.cls U (v i)) (Fin.snoc (fun i => S.cls U (xs i)) (S.cls U x))
      rw [snoc_mk]
      exact (ih v (Fin.snoc xs x)).2 (U.up h (iInf_le _ x))

theorem los_formula (hmin : S.MinPrinciple) {α : Type} (φ : L.Formula α) (v : α → X)
    (xs : Fin 0 → X) :
    @Language.Formula.Realize L (S.Q U) (strOf (S.memQ U)) α φ (fun i => S.cls U (v i)) ↔
      S.val φ v xs ∈ U.carrier := by
  rw [← S.los U hmin φ v xs]
  have key : ∀ (ys ys' : Fin 0 → S.Q U),
      @Language.BoundedFormula.Realize L (S.Q U) (strOf (S.memQ U)) α 0 φ
        (fun i => S.cls U (v i)) ys →
      @Language.BoundedFormula.Realize L (S.Q U) (strOf (S.memQ U)) α 0 φ
        (fun i => S.cls U (v i)) ys' := fun ys ys' h => by
    rwa [Subsingleton.elim ys' ys]
  exact ⟨key _ _, key _ _⟩

theorem los_sentence (hmin : S.MinPrinciple) (σ : L.Sentence) (v : Empty → X)
    (xs : Fin 0 → X) :
    @Language.Sentence.Realize L (S.Q U) (strOf (S.memQ U)) σ ↔ S.val σ v xs ∈ U.carrier := by
  rw [← S.los_formula U hmin σ v xs]
  have key : ∀ (w w' : Empty → S.Q U),
      @Language.Formula.Realize L (S.Q U) (strOf (S.memQ U)) _ σ w →
      @Language.Formula.Realize L (S.Q U) (strOf (S.memQ U)) _ σ w' := fun w w' h => by
    rwa [Subsingleton.elim w' w]
  exact ⟨key _ _, key _ _⟩

theorem exists_ult (b : B) (hb : b ≠ ⊥) : ∃ U : Ult B, b ∈ U.carrier := by
  have hproper : (Order.Ideal.principal bᶜ).IsProper := by
    apply Order.Ideal.isProper_of_notMem (p := ⊤)
    rw [Order.Ideal.mem_principal, top_le_iff, compl_eq_top]
    exact hb
  obtain ⟨J, hJ, hmax⟩ := hproper.exists_le_maximal
  have hprime : J.IsPrime := Order.Ideal.IsMaximal.isPrime
  have hJp : J.IsProper := hprime.toIsProper
  refine ⟨{ carrier := {a | aᶜ ∈ J}
            top_mem := ?_
            up := ?_
            inf_mem := ?_
            compl_mem_iff := ?_ }, ?_⟩
  · show (⊤ : B)ᶜ ∈ J
    rw [compl_top]
    exact J.bot_mem
  · intro a c ha hac
    exact J.lower (compl_le_compl hac) ha
  · intro a c ha hc
    show (a ⊓ c)ᶜ ∈ J
    rw [compl_inf]
    exact Order.Ideal.sup_mem ha hc
  · intro a
    show aᶜᶜ ∈ J ↔ ¬ aᶜ ∈ J
    rw [compl_compl]
    constructor
    · intro ha hac
      exact hJp.notMem_of_compl_mem hac ha
    · intro hac
      exact (hprime.mem_or_compl_mem).resolve_right hac
  · exact Order.Ideal.principal_le_iff.1 hJ

structure ZFCIn : Prop where
  ext : ∀ v xs, S.val extS v xs ∈ U.carrier
  empty : ∀ v xs, S.val emptyS v xs ∈ U.carrier
  pairing : ∀ v xs, S.val pairS v xs ∈ U.carrier
  union : ∀ v xs, S.val unionS v xs ∈ U.carrier
  power : ∀ v xs, S.val powerS v xs ∈ U.carrier
  inf : ∀ v xs, S.val infS v xs ∈ U.carrier
  found : ∀ v xs, S.val foundS v xs ∈ U.carrier
  choice : ∀ v xs, S.val choiceS v xs ∈ U.carrier
  sep : ∀ {P : Type} (φ : L.Formula (P ⊕ Fin 1)) (a : P) (v : P → X) (xs : Fin 0 → X),
    S.val (sepF φ a) v xs ∈ U.carrier
  repl : ∀ {P : Type} (φ : L.Formula (P ⊕ Fin 2)) (a : P) (v : P → X) (xs : Fin 0 → X),
    S.val (replF φ a) v xs ∈ U.carrier

theorem quotient_axioms (hmin : S.MinPrinciple) (h : S.ZFCIn U) : ZFCAxioms (S.memQ U) where
  ext := (extS_iff _).1 ((S.los_sentence U hmin extS (fun e => e.elim) Fin.elim0).2 (h.ext _ _))
  empty := (emptyS_iff _).1
    ((S.los_sentence U hmin emptyS (fun e => e.elim) Fin.elim0).2 (h.empty _ _))
  pairing := (pairS_iff _).1
    ((S.los_sentence U hmin pairS (fun e => e.elim) Fin.elim0).2 (h.pairing _ _))
  union := (unionS_iff _).1
    ((S.los_sentence U hmin unionS (fun e => e.elim) Fin.elim0).2 (h.union _ _))
  power := (powerS_iff _).1
    ((S.los_sentence U hmin powerS (fun e => e.elim) Fin.elim0).2 (h.power _ _))
  inf := (infS_iff _).1 ((S.los_sentence U hmin infS (fun e => e.elim) Fin.elim0).2 (h.inf _ _))
  found := (foundS_iff _).1
    ((S.los_sentence U hmin foundS (fun e => e.elim) Fin.elim0).2 (h.found _ _))
  choice := (choiceS_iff _).1
    ((S.los_sentence U hmin choiceS (fun e => e.elim) Fin.elim0).2 (h.choice _ _))
  sep := by
    intro P φ a w
    obtain ⟨v, rfl⟩ : ∃ v : P → X, w = fun i => S.cls U (v i) :=
      ⟨fun i => (S.cls_surj U (w i)).choose,
        funext fun i => (S.cls_surj U (w i)).choose_spec.symm⟩
    exact (sepF_iff (S.memQ U) φ a _).1
      ((S.los_formula U hmin (sepF φ a) v Fin.elim0).2 (h.sep φ a v _))
  repl := by
    intro P φ a w
    obtain ⟨v, rfl⟩ : ∃ v : P → X, w = fun i => S.cls U (v i) :=
      ⟨fun i => (S.cls_surj U (w i)).choose,
        funext fun i => (S.cls_surj U (w i)).choose_spec.symm⟩
    exact (replF_iff (S.memQ U) φ a _).1
      ((S.los_formula U hmin (replF φ a) v Fin.elim0).2 (h.repl φ a v _))

theorem main_of_bvs (hmin : S.MinPrinciple) (h : S.ZFCIn U)
    (hχ : ∀ v xs, S.val chiS v xs ∈ U.carrier) : type_of% @OMA.S_mo_271154.main := by
  have hax := S.quotient_axioms U hmin h
  haveI := infinite_of_axioms _ hax
  exact landing (S.memQ U) hax
    ((chiS_iff _).1 ((S.los_sentence U hmin chiS (fun e => e.elim) Fin.elim0).2 (hχ _ _)))

end BVS

inductive BSet (B : Type v) : Type (v + 1)
  | mk (ι : Type v) (A : ι → BSet B) (d : ι → B) : BSet B

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

def Idx : BSet B → Type v
  | mk ι _ _ => ι

def elt : (x : BSet B) → x.Idx → BSet B
  | mk _ A _ => A

def dom : (x : BSet B) → x.Idx → B
  | mk _ _ d => d

def beq : BSet B → BSet B → B
  | mk _ A d, mk _ A' d' =>
    (⨅ i, d i ⇨ ⨆ j, d' j ⊓ beq (A i) (A' j)) ⊓ (⨅ j, d' j ⇨ ⨆ i, d i ⊓ beq (A i) (A' j))

def bmem (x y : BSet B) : B := ⨆ j : y.Idx, y.dom j ⊓ beq x (y.elt j)

theorem beq_def (x y : BSet B) : beq x y =
    (⨅ i, x.dom i ⇨ ⨆ j, y.dom j ⊓ beq (x.elt i) (y.elt j)) ⊓
    (⨅ j, y.dom j ⇨ ⨆ i, x.dom i ⊓ beq (x.elt i) (y.elt j)) := by
  cases x
  cases y
  rw [beq]
  rfl

theorem beq_le_left (x y : BSet B) (i : x.Idx) : beq x y ⊓ x.dom i ≤ bmem (x.elt i) y := by
  rw [beq_def]
  exact (inf_le_inf_right _ (inf_le_left.trans (iInf_le _ i))).trans himp_inf_le

theorem beq_le_right (x y : BSet B) (j : y.Idx) :
    beq x y ⊓ y.dom j ≤ ⨆ i, x.dom i ⊓ beq (x.elt i) (y.elt j) := by
  rw [beq_def]
  exact (inf_le_inf_right _ (inf_le_right.trans (iInf_le _ j))).trans himp_inf_le

theorem le_beq (x y : BSet B) (c : B) (h1 : ∀ i, c ⊓ x.dom i ≤ bmem (x.elt i) y)
    (h2 : ∀ j, c ⊓ y.dom j ≤ ⨆ i, x.dom i ⊓ beq (x.elt i) (y.elt j)) : c ≤ beq x y := by
  rw [beq_def]
  exact le_inf (le_iInf fun i => le_himp_iff.2 (h1 i)) (le_iInf fun j => le_himp_iff.2 (h2 j))

theorem beq_refl (x : BSet B) : beq x x = ⊤ := by
  induction x with
  | mk ι A d ih =>
    rw [eq_top_iff]
    apply le_beq
    · intro i
      show ⊤ ⊓ d i ≤ ⨆ j, d j ⊓ beq (A i) (A j)
      refine le_iSup_of_le i ?_
      rw [ih i, inf_top_eq]
      exact inf_le_right
    · intro j
      show ⊤ ⊓ d j ≤ ⨆ i, d i ⊓ beq (A i) (A j)
      refine le_iSup_of_le j ?_
      rw [ih j, inf_top_eq]
      exact inf_le_right

theorem beq_symm_le (x : BSet B) : ∀ y : BSet B, beq x y ≤ beq y x := by
  induction x with
  | mk ι A d ih =>
    intro y
    apply le_beq
    · intro j
      refine (beq_le_right (mk ι A d) y j).trans ?_
      show (⨆ i, d i ⊓ beq (A i) (y.elt j)) ≤ ⨆ i, d i ⊓ beq (y.elt j) (A i)
      exact iSup_mono fun i => inf_le_inf_left _ (ih i (y.elt j))
    · intro i
      refine (beq_le_left (mk ι A d) y i).trans ?_
      show (⨆ j, y.dom j ⊓ beq (A i) (y.elt j)) ≤ ⨆ j, y.dom j ⊓ beq (y.elt j) (A i)
      exact iSup_mono fun j => inf_le_inf_left _ (ih i (y.elt j))

theorem beq_symm (x y : BSet B) : beq x y = beq y x :=
  le_antisymm (beq_symm_le x y) (beq_symm_le y x)

theorem beq_trans (x : BSet B) : ∀ y z : BSet B, beq x y ⊓ beq y z ≤ beq x z := by
  induction x with
  | mk ι A d ih =>
    intro y z
    apply le_beq
    · intro i
      have a1 : beq (mk ι A d) y ⊓ beq y z ⊓ d i ≤ bmem (A i) y ⊓ beq y z :=
        le_inf ((inf_le_inf_right _ inf_le_left).trans (beq_le_left (mk ι A d) y i))
          (inf_le_left.trans inf_le_right)
      refine a1.trans ?_
      show (⨆ j, y.dom j ⊓ beq (A i) (y.elt j)) ⊓ beq y z ≤ _
      rw [iSup_inf_eq]
      refine iSup_le fun j => ?_
      have a2 : y.dom j ⊓ beq (A i) (y.elt j) ⊓ beq y z ≤
          beq (A i) (y.elt j) ⊓ bmem (y.elt j) z :=
        le_inf (inf_le_left.trans inf_le_right)
          ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans (beq_le_left y z j))
      refine a2.trans ?_
      show beq (A i) (y.elt j) ⊓ (⨆ k, z.dom k ⊓ beq (y.elt j) (z.elt k)) ≤
        ⨆ k, z.dom k ⊓ beq (A i) (z.elt k)
      rw [inf_iSup_eq]
      refine iSup_le fun k => le_iSup_of_le k ?_
      exact le_inf (inf_le_right.trans inf_le_left)
        ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (ih i _ _))
    · intro k
      have a1 : beq (mk ι A d) y ⊓ beq y z ⊓ z.dom k ≤
          beq (mk ι A d) y ⊓ ⨆ j, y.dom j ⊓ beq (y.elt j) (z.elt k) :=
        le_inf (inf_le_left.trans inf_le_left)
          ((inf_le_inf_right _ inf_le_right).trans (beq_le_right y z k))
      refine a1.trans ?_
      rw [inf_iSup_eq]
      refine iSup_le fun j => ?_
      have a2 : beq (mk ι A d) y ⊓ (y.dom j ⊓ beq (y.elt j) (z.elt k)) ≤
          (⨆ i, d i ⊓ beq (A i) (y.elt j)) ⊓ beq (y.elt j) (z.elt k) :=
        le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
          (beq_le_right (mk ι A d) y j)) (inf_le_right.trans inf_le_right)
      refine a2.trans ?_
      rw [iSup_inf_eq]
      refine iSup_le fun i => ?_
      show d i ⊓ beq (A i) (y.elt j) ⊓ beq (y.elt j) (z.elt k) ≤
        ⨆ i, d i ⊓ beq (A i) (z.elt k)
      refine le_iSup_of_le i ?_
      exact le_inf (inf_le_left.trans inf_le_left)
        ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (ih i _ _))

theorem bmem_left (x x' y : BSet B) : beq x x' ⊓ bmem x y ≤ bmem x' y := by
  show beq x x' ⊓ (⨆ j, y.dom j ⊓ beq x (y.elt j)) ≤ ⨆ j, y.dom j ⊓ beq x' (y.elt j)
  rw [inf_iSup_eq]
  refine iSup_le fun j => le_iSup_of_le j ?_
  refine le_inf (inf_le_right.trans inf_le_left) ?_
  exact (le_inf (inf_le_left.trans (beq_symm_le x x')) (inf_le_right.trans inf_le_right)).trans
    (beq_trans x' x _)

theorem bmem_right (x y y' : BSet B) : beq y y' ⊓ bmem x y ≤ bmem x y' := by
  show beq y y' ⊓ (⨆ j, y.dom j ⊓ beq x (y.elt j)) ≤ bmem x y'
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  have a1 : beq y y' ⊓ (y.dom j ⊓ beq x (y.elt j)) ≤ bmem (y.elt j) y' ⊓ beq x (y.elt j) :=
    le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (beq_le_left y y' j))
      (inf_le_right.trans inf_le_right)
  refine a1.trans ?_
  show (⨆ k, y'.dom k ⊓ beq (y.elt j) (y'.elt k)) ⊓ beq x (y.elt j) ≤
    ⨆ k, y'.dom k ⊓ beq x (y'.elt k)
  rw [iSup_inf_eq]
  refine iSup_le fun k => le_iSup_of_le k ?_
  exact le_inf (inf_le_left.trans inf_le_left)
    ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (beq_trans x _ _))

def bvs (B : Type v) [CompleteBooleanAlgebra B] : BVS B (BSet B) where
  eq := beq
  mem := bmem
  eq_refl := beq_refl
  eq_symm := fun x y => beq_symm_le x y
  eq_trans := fun x y z => beq_trans x y z
  mem_left := bmem_left
  mem_right := bmem_right

theorem bvs_mixing : (bvs B).Mixing := by
  classical
  intro ι a x hdis
  refine ⟨mk (Σ i, (x i).Idx) (fun p => (x p.1).elt p.2) (fun p => a p.1 ⊓ (x p.1).dom p.2),
    fun i => ?_⟩
  show a i ≤ beq _ (x i)
  apply le_beq
  · rintro ⟨i', k⟩
    show a i ⊓ (a i' ⊓ (x i').dom k) ≤ ⨆ j, (x i).dom j ⊓ beq ((x i').elt k) ((x i).elt j)
    by_cases h : i' = i
    · subst h
      refine le_iSup_of_le k ?_
      rw [beq_refl, inf_top_eq]
      exact inf_le_right.trans inf_le_right
    · have h1 : a i ⊓ a i' ≤ ⊥ := (hdis i i' (Ne.symm h)).le_bot
      exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans h1).trans bot_le
  · intro j
    show a i ⊓ (x i).dom j ≤
      ⨆ p : Σ i, (x i).Idx, (a p.1 ⊓ (x p.1).dom p.2) ⊓ beq ((x p.1).elt p.2) ((x i).elt j)
    refine le_iSup_of_le ⟨i, j⟩ ?_
    show a i ⊓ (x i).dom j ≤ (a i ⊓ (x i).dom j) ⊓ beq ((x i).elt j) ((x i).elt j)
    rw [beq_refl, inf_top_eq]

theorem bvs_minPrinciple : (bvs B).MinPrinciple := (bvs B).minPrinciple_of_mixing bvs_mixing

end BSet

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

@[simp] theorem bvs_mem (x y : BSet B) : (bvs B).mem x y = bmem x y := rfl

@[simp] theorem bvs_eq (x y : BSet B) : (bvs B).eq x y = beq x y := rfl

theorem dom_le_bmem (x : BSet B) (i : x.Idx) : x.dom i ≤ bmem (x.elt i) x := by
  show x.dom i ≤ ⨆ j, x.dom j ⊓ beq (x.elt i) (x.elt j)
  refine le_iSup_of_le i ?_
  rw [beq_refl, inf_top_eq]

theorem le_beq' (x y : BSet B) (c : B) (h1 : ∀ i, c ⊓ x.dom i ≤ bmem (x.elt i) y)
    (h2 : ∀ j, c ⊓ y.dom j ≤ bmem (y.elt j) x) : c ≤ beq x y := by
  apply le_beq x y c h1
  intro j
  refine (h2 j).trans (le_of_eq ?_)
  show (⨆ i, x.dom i ⊓ beq (y.elt j) (x.elt i)) = ⨆ i, x.dom i ⊓ beq (x.elt i) (y.elt j)
  congr 1
  funext i
  rw [beq_symm]

theorem ext_le (a b : BSet B) :
    (⨅ x, (bmem x a ⇨ bmem x b) ⊓ (bmem x b ⇨ bmem x a)) ≤ beq a b := by
  apply le_beq'
  · intro i
    refine le_trans (le_inf ?_ (inf_le_right.trans (dom_le_bmem a i))) himp_inf_le
    exact inf_le_left.trans ((iInf_le _ (a.elt i)).trans inf_le_left)
  · intro j
    refine le_trans (le_inf ?_ (inf_le_right.trans (dom_le_bmem b j))) himp_inf_le
    exact inf_le_left.trans ((iInf_le _ (b.elt j)).trans inf_le_right)

def empty : BSet B := mk PEmpty (fun e => e.elim) (fun e => e.elim)

theorem bmem_empty (x : BSet B) : bmem x (empty : BSet B) = ⊥ := by
  show (⨆ j : PEmpty, _) = ⊥
  exact iSup_of_empty _

def pair (x y : BSet B) : BSet B :=
  mk (ULift Bool) (fun b => cond b.down x y) (fun _ => ⊤)

theorem bmem_pair (z x y : BSet B) : bmem z (pair x y) = beq z x ⊔ beq z y := by
  show (⨆ j : ULift Bool, ⊤ ⊓ beq z (cond j.down x y)) = _
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨_ | _⟩
    · exact inf_le_right.trans le_sup_right
    · exact inf_le_right.trans le_sup_left
  · refine sup_le ?_ ?_
    · exact le_iSup_of_le ⟨true⟩ (le_inf le_top le_rfl)
    · exact le_iSup_of_le ⟨false⟩ (le_inf le_top le_rfl)

def sUnion (a : BSet B) : BSet B :=
  mk (Σ i : a.Idx, (a.elt i).Idx) (fun p => (a.elt p.1).elt p.2)
    (fun p => a.dom p.1 ⊓ (a.elt p.1).dom p.2)

theorem bmem_sUnion (z a : BSet B) : bmem z (sUnion a) = ⨆ x, bmem x a ⊓ bmem z x := by
  apply le_antisymm
  · show (⨆ p : Σ i : a.Idx, (a.elt i).Idx,
      (a.dom p.1 ⊓ (a.elt p.1).dom p.2) ⊓ beq z ((a.elt p.1).elt p.2)) ≤ _
    refine iSup_le ?_
    rintro ⟨i, k⟩
    refine le_iSup_of_le (a.elt i) (le_inf ?_ ?_)
    · exact (inf_le_left.trans inf_le_left).trans (dom_le_bmem a i)
    · show _ ≤ ⨆ k, (a.elt i).dom k ⊓ beq z ((a.elt i).elt k)
      exact le_iSup_of_le k (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  · refine iSup_le fun x => ?_
    show (⨆ i, a.dom i ⊓ beq x (a.elt i)) ⊓ bmem z x ≤ _
    rw [iSup_inf_eq]
    refine iSup_le fun i => ?_
    have h1 : a.dom i ⊓ beq x (a.elt i) ⊓ bmem z x ≤ a.dom i ⊓ bmem z (a.elt i) :=
      le_inf (inf_le_left.trans inf_le_left)
        ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (bmem_right z x _))
    refine h1.trans ?_
    show a.dom i ⊓ (⨆ k, (a.elt i).dom k ⊓ beq z ((a.elt i).elt k)) ≤
      ⨆ p : Σ i : a.Idx, (a.elt i).Idx,
        (a.dom p.1 ⊓ (a.elt p.1).dom p.2) ⊓ beq z ((a.elt p.1).elt p.2)
    rw [inf_iSup_eq]
    refine iSup_le fun k => le_iSup_of_le ⟨i, k⟩ ?_
    exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)

end BSet

namespace BVS

variable {B : Type v} [CompleteBooleanAlgebra B] {X : Type u} (S : BVS B X)

theorem val_extS (v : Empty → X) (xs : Fin 0 → X) : S.val extS v xs =
    ⨅ a, ⨅ b, (⨅ x, (S.mem x a ⇨ S.mem x b) ⊓ (S.mem x b ⇨ S.mem x a)) ⇨ S.eq a b := by
  simp [extS, val_all, val_imp, val_iff, val_mF, val_eqF, tval_var, Fin.snoc]

theorem val_emptyS (v : Empty → X) (xs : Fin 0 → X) : S.val emptyS v xs =
    ⨆ a, ⨅ x, (S.mem x a)ᶜ := by
  simp [emptyS, val_all, val_ex, val_not, val_mF, tval_var, Fin.snoc]

theorem val_pairF {α : Type} {n : ℕ} (p x y : Fin n) (v : α → X) (xs : Fin n → X) :
    S.val (pairF p x y) v xs =
      ⨅ z, (S.mem z (xs p) ⇨ S.eq z (xs x) ⊔ S.eq z (xs y)) ⊓
        (S.eq z (xs x) ⊔ S.eq z (xs y) ⇨ S.mem z (xs p)) := by
  simp [pairF, val_all, val_iff, val_sup, val_mF, val_eqF, tval_var]

theorem val_pairS (v : Empty → X) (xs : Fin 0 → X) : S.val pairS v xs =
    ⨅ x, ⨅ y, ⨆ p, ⨅ z, (S.mem z p ⇨ S.eq z x ⊔ S.eq z y) ⊓
        (S.eq z x ⊔ S.eq z y ⇨ S.mem z p) := by
  simp [pairS, val_all, val_ex, val_pairF, Fin.snoc]

theorem val_unionF {α : Type} {n : ℕ} (u a : Fin n) (v : α → X) (xs : Fin n → X) :
    S.val (unionF u a) v xs =
      ⨅ z, (S.mem z (xs u) ⇨ ⨆ x, S.mem x (xs a) ⊓ S.mem z x) ⊓
        ((⨆ x, S.mem x (xs a) ⊓ S.mem z x) ⇨ S.mem z (xs u)) := by
  simp [unionF, val_all, val_ex, val_iff, val_inf, val_mF, tval_var]

theorem val_unionS (v : Empty → X) (xs : Fin 0 → X) : S.val unionS v xs =
    ⨅ a, ⨆ u, ⨅ z, (S.mem z u ⇨ ⨆ x, S.mem x a ⊓ S.mem z x) ⊓
        ((⨆ x, S.mem x a ⊓ S.mem z x) ⇨ S.mem z u) := by
  simp [unionS, val_all, val_ex, val_unionF, Fin.snoc]

end BVS

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

theorem top_extS (v : Empty → BSet B) (xs : Fin 0 → BSet B) : (bvs B).val extS v xs = ⊤ := by
  rw [BVS.val_extS]
  simp only [iInf_eq_top, himp_eq_top_iff, bvs_mem, bvs_eq]
  exact fun a b => ext_le a b

theorem top_emptyS (v : Empty → BSet B) (xs : Fin 0 → BSet B) :
    (bvs B).val emptyS v xs = ⊤ := by
  rw [BVS.val_emptyS, eq_top_iff]
  refine le_iSup_of_le empty ?_
  simp [bmem_empty]

theorem top_pairS (v : Empty → BSet B) (xs : Fin 0 → BSet B) : (bvs B).val pairS v xs = ⊤ := by
  rw [BVS.val_pairS]
  simp only [iInf_eq_top]
  intro x y
  rw [eq_top_iff]
  refine le_iSup_of_le (pair x y) ?_
  simp [bmem_pair]

theorem top_unionS (v : Empty → BSet B) (xs : Fin 0 → BSet B) :
    (bvs B).val unionS v xs = ⊤ := by
  rw [BVS.val_unionS]
  simp only [iInf_eq_top]
  intro a
  rw [eq_top_iff]
  refine le_iSup_of_le (sUnion a) ?_
  simp [bmem_sUnion]

end BSet

namespace BVS

variable {B : Type v} [CompleteBooleanAlgebra B] {X : Type u} (S : BVS B X)

theorem val_powerS (v : Empty → X) (xs : Fin 0 → X) : S.val powerS v xs =
    ⨅ a, ⨆ p, ⨅ x, (S.mem x p ⇨ ⨅ y, S.mem y x ⇨ S.mem y a) ⊓
      ((⨅ y, S.mem y x ⇨ S.mem y a) ⇨ S.mem x p) := by
  simp [powerS, val_all, val_ex, val_iff, val_imp, val_mF, tval_var, Fin.snoc]

theorem val_infS (v : Empty → X) (xs : Fin 0 → X) : S.val infS v xs =
    ⨆ a, (⨆ e, S.mem e a ⊓ ⨅ x, (S.mem x e)ᶜ) ⊓
      ⨅ x, S.mem x a ⇨ ⨆ s, S.mem s a ⊓
        ⨅ y, (S.mem y s ⇨ S.mem y x ⊔ S.eq y x) ⊓ (S.mem y x ⊔ S.eq y x ⇨ S.mem y s) := by
  simp [infS, val_all, val_ex, val_iff, val_imp, val_inf, val_sup, val_not, val_mF, val_eqF,
    tval_var, Fin.snoc]

theorem val_foundS (v : Empty → X) (xs : Fin 0 → X) : S.val foundS v xs =
    ⨅ a, (⨆ x, S.mem x a) ⇨ ⨆ x, S.mem x a ⊓ ⨅ y, S.mem y x ⇨ (S.mem y a)ᶜ := by
  simp [foundS, val_all, val_ex, val_imp, val_inf, val_not, val_mF, tval_var, Fin.snoc]

theorem Ult.inf_mem_iff (U : Ult B) (a b : B) :
    a ⊓ b ∈ U.carrier ↔ a ∈ U.carrier ∧ b ∈ U.carrier :=
  ⟨fun h => ⟨U.up h inf_le_left, U.up h inf_le_right⟩, fun h => U.inf_mem h.1 h.2⟩

end BVS

theorem exists_disjoint_refinement {B : Type v} [CompleteBooleanAlgebra B] {ι : Type v}
    (f : ι → B) : ∃ e : ι → B, (∀ i, e i ≤ f i) ∧ (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧
      (⨆ i, f i) ≤ ⨆ i, e i := by
  classical
  let lt : ι → ι → Prop := WellOrderingRel
  let s : ι → B := fun i => ⨆ (j : ι) (_ : lt j i), f j
  refine ⟨fun i => f i \ s i, fun i => sdiff_le, ?_, ?_⟩
  · have key : ∀ i j, lt j i → Disjoint (f i \ s i) (f j \ s j) := by
      intro i j hji
      have h1 : f j \ s j ≤ s i :=
        le_trans sdiff_le (le_iSup₂ (f := fun (c : ι) (_ : lt c i) => f c) j hji)
      exact (disjoint_sdiff_self_left).mono_right h1
    intro i j hij
    rcases trichotomous_of lt i j with h | h | h
    · exact (key j i h).symm
    · exact absurd h hij
    · exact key i j h
  · have hcov : ∀ i : ι, f i ≤ ⨆ j, f j \ s j := by
      intro i
      induction i using (IsWellFounded.wf (r := lt)).induction with
      | _ i ih =>
        have h1 : f i ≤ s i ⊔ f i \ s i := sdiff_le_iff.1 le_rfl
        refine h1.trans (sup_le ?_ (le_iSup (fun j => f j \ s j) i))
        exact iSup₂_le fun c hc => ih c hc
    exact iSup_le hcov

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

def succ (x : BSet B) : BSet B :=
  mk (Option x.Idx) (fun o => o.elim x x.elt) (fun o => o.elim ⊤ x.dom)

theorem bmem_succ (y x : BSet B) : bmem y (succ x) = bmem y x ⊔ beq y x := by
  show (⨆ o : Option x.Idx, (o.elim ⊤ x.dom) ⊓ beq y (o.elim x x.elt)) = _
  rw [iSup_option, sup_comm]
  show (⨆ k, x.dom k ⊓ beq y (x.elt k)) ⊔ ⊤ ⊓ beq y x = _
  rw [top_inf_eq]
  rfl

def ofNat : ℕ → BSet B
  | 0 => empty
  | n + 1 => succ (ofNat n)

def omega : BSet B := mk (ULift ℕ) (fun n => ofNat n.down) (fun _ => ⊤)

theorem ofNat_bmem_omega (n : ℕ) : bmem (ofNat n) (omega : BSet B) = ⊤ := by
  rw [eq_top_iff]
  show ⊤ ≤ ⨆ j : ULift ℕ, ⊤ ⊓ beq (ofNat n) (ofNat j.down)
  refine le_iSup_of_le ⟨n⟩ ?_
  rw [beq_refl, inf_top_eq]

theorem bmem_omega_le (x : BSet B) : bmem x (omega : BSet B) ≤ ⨆ n : ℕ, beq x (ofNat n) := by
  show (⨆ j : ULift ℕ, ⊤ ⊓ beq x (ofNat j.down)) ≤ _
  exact iSup_le fun j => le_iSup_of_le j.down inf_le_right

theorem top_infS (v : Empty → BSet B) (xs : Fin 0 → BSet B) : (bvs B).val infS v xs = ⊤ := by
  rw [BVS.val_infS, eq_top_iff]
  simp only [bvs_mem, bvs_eq]
  refine le_iSup_of_le omega (le_inf ?_ ?_)
  · refine le_iSup_of_le empty (le_inf ?_ ?_)
    · exact le_of_eq (ofNat_bmem_omega 0).symm
    · simp [bmem_empty]
  · refine le_iInf fun x => ?_
    rw [le_himp_iff]
    refine (inf_le_right.trans (bmem_omega_le x)).trans ?_
    refine iSup_le fun n => le_iSup_of_le (ofNat (n + 1)) (le_inf ?_ (le_iInf fun y => le_inf ?_ ?_))
    · rw [ofNat_bmem_omega]
      exact le_top
    · rw [le_himp_iff, show (ofNat (n + 1) : BSet B) = succ (ofNat n) from rfl, bmem_succ,
        inf_sup_left]
      refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)
      · exact (le_inf (inf_le_left.trans (beq_symm_le _ _)) inf_le_right).trans
          (bmem_right y _ x)
      · exact (le_inf inf_le_right (inf_le_left.trans (beq_symm_le _ _))).trans
          (beq_trans y _ x)
    · rw [le_himp_iff, show (ofNat (n + 1) : BSet B) = succ (ofNat n) from rfl, bmem_succ,
        inf_sup_left]
      refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)
      · exact bmem_right y x _
      · exact (le_inf inf_le_right inf_le_left).trans (beq_trans y x _)

theorem found_aux (a : BSet B) (c : B)
    (hc : ∀ x, c ⊓ bmem x a ≤ ⨆ y, bmem y x ⊓ bmem y a) : ∀ x, c ⊓ bmem x a ≤ ⊥ := by
  intro x
  induction x with
  | mk ι A d ih =>
    refine le_trans (le_inf inf_le_left (hc _)) ?_
    rw [inf_iSup_eq]
    refine iSup_le fun y => ?_
    show c ⊓ ((⨆ k, d k ⊓ beq y (A k)) ⊓ bmem y a) ≤ ⊥
    rw [iSup_inf_eq, inf_iSup_eq]
    refine iSup_le fun k => ?_
    refine le_trans (le_inf inf_le_left ?_) (ih k)
    exact (inf_le_right.trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans
      (bmem_left y (A k) a)

theorem top_foundS (v : Empty → BSet B) (xs : Fin 0 → BSet B) :
    (bvs B).val foundS v xs = ⊤ := by
  rw [BVS.val_foundS]
  simp only [iInf_eq_top, himp_eq_top_iff, bvs_mem]
  intro a
  have hD : ∀ x, (⨅ y, bmem y x ⇨ (bmem y a)ᶜ)ᶜ = ⨆ y, bmem y x ⊓ bmem y a := by
    intro x
    rw [compl_iInf]
    congr 1
    funext y
    rw [himp_eq, compl_sup, compl_compl, compl_compl]
    exact inf_comm _ _
  refine iSup_le fun x => ?_
  have key := found_aux a (⨆ x, bmem x a ⊓ ⨅ y, bmem y x ⇨ (bmem y a)ᶜ)ᶜ (fun x => by
    rw [← hD x, le_compl_iff_disjoint_right, disjoint_iff_inf_le, inf_assoc]
    exact (inf_le_inf_left _
      (le_iSup (fun x => bmem x a ⊓ ⨅ y, bmem y x ⇨ (bmem y a)ᶜ) x)).trans
      (le_of_eq compl_inf_eq_bot)) x
  have hdis : Disjoint (bmem x a) (⨆ x, bmem x a ⊓ ⨅ y, bmem y x ⇨ (bmem y a)ᶜ)ᶜ :=
    disjoint_iff_inf_le.2 (by rw [inf_comm]; exact key)
  exact (le_compl_iff_disjoint_right.2 hdis).trans (le_of_eq (compl_compl _))

def sub (a : BSet B) (χ : a.Idx → B) : BSet B := mk a.Idx a.elt (fun i => a.dom i ⊓ χ i)

def pow (a : BSet B) : BSet B := mk (a.Idx → B) (fun χ => sub a χ) (fun _ => ⊤)

theorem bmem_sub_le (y a : BSet B) (χ : a.Idx → B) : bmem y (sub a χ) ≤ bmem y a := by
  show (⨆ i, (a.dom i ⊓ χ i) ⊓ beq y (a.elt i)) ≤ ⨆ i, a.dom i ⊓ beq y (a.elt i)
  exact iSup_mono fun i => inf_le_inf_right _ inf_le_left

theorem bmem_pow (x a : BSet B) : bmem x (pow a) = ⨅ y, bmem y x ⇨ bmem y a := by
  apply le_antisymm
  · show (⨆ χ : a.Idx → B, ⊤ ⊓ beq x (sub a χ)) ≤ _
    refine iSup_le fun χ => le_iInf fun y => ?_
    rw [le_himp_iff]
    exact ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
      (bmem_right y x (sub a χ))).trans (bmem_sub_le y a χ)
  · show _ ≤ ⨆ χ : a.Idx → B, ⊤ ⊓ beq x (sub a χ)
    refine le_iSup_of_le (fun i => bmem (a.elt i) x) (le_inf le_top ?_)
    apply le_beq'
    · intro k
      have h1 : (⨅ y, bmem y x ⇨ bmem y a) ⊓ x.dom k ≤ bmem (x.elt k) a :=
        (le_inf (inf_le_left.trans (iInf_le _ (x.elt k)))
          (inf_le_right.trans (dom_le_bmem x k))).trans himp_inf_le
      have h2 : (⨅ y, bmem y x ⇨ bmem y a) ⊓ x.dom k ≤ bmem (x.elt k) x :=
        inf_le_right.trans (dom_le_bmem x k)
      refine (le_inf h1 h2).trans ?_
      show (⨆ i, a.dom i ⊓ beq (x.elt k) (a.elt i)) ⊓ bmem (x.elt k) x ≤
        ⨆ i, (a.dom i ⊓ bmem (a.elt i) x) ⊓ beq (x.elt k) (a.elt i)
      rw [iSup_inf_eq]
      refine iSup_le fun i => le_iSup_of_le i ?_
      refine le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right)
      exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        (bmem_left (x.elt k) (a.elt i) x)
    · intro i
      exact inf_le_right.trans inf_le_right

theorem top_powerS (v : Empty → BSet B) (xs : Fin 0 → BSet B) :
    (bvs B).val powerS v xs = ⊤ := by
  rw [BVS.val_powerS]
  simp only [iInf_eq_top]
  intro a
  rw [eq_top_iff]
  refine le_iSup_of_le (pow a) ?_
  simp [bmem_pow]

def sepName (a : BSet B) (f : BSet B → B) : BSet B :=
  mk a.Idx a.elt (fun i => a.dom i ⊓ f (a.elt i))

theorem bmem_sepName (a : BSet B) (f : BSet B → B) (hf : ∀ x y, beq x y ⊓ f x ≤ f y)
    (x : BSet B) : bmem x (sepName a f) = bmem x a ⊓ f x := by
  apply le_antisymm
  · show (⨆ i, (a.dom i ⊓ f (a.elt i)) ⊓ beq x (a.elt i)) ≤ _
    refine iSup_le fun i => le_inf ?_ ?_
    · show _ ≤ ⨆ i, a.dom i ⊓ beq x (a.elt i)
      exact le_iSup_of_le i (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    · exact (le_inf (inf_le_right.trans (beq_symm_le _ _))
        (inf_le_left.trans inf_le_right)).trans (hf _ _)
  · show (⨆ i, a.dom i ⊓ beq x (a.elt i)) ⊓ f x ≤
      ⨆ i, (a.dom i ⊓ f (a.elt i)) ⊓ beq x (a.elt i)
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_iSup_of_le i ?_
    refine le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right)
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (hf _ _)

variable (U : Ult B)

theorem q_sep {P : Type} (φ : L.Formula (P ⊕ Fin 1)) (a : P) (w : P → (bvs B).Q U) :
    ∃ b, ∀ x, (bvs B).memQ U x b ↔ (bvs B).memQ U x (w a) ∧
      @Language.Formula.Realize L _ (strOf ((bvs B).memQ U)) _ φ (Sum.elim w (fun _ => x)) := by
  obtain ⟨v, rfl⟩ : ∃ v : P → BSet B, w = fun i => (bvs B).cls U (v i) :=
    ⟨fun i => ((bvs B).cls_surj U (w i)).choose,
      funext fun i => ((bvs B).cls_surj U (w i)).choose_spec.symm⟩
  let f : BSet B → B := fun x => (bvs B).val φ (Sum.elim v (fun _ => x)) Fin.elim0
  have hf : ∀ x y, beq x y ⊓ f x ≤ f y := by
    intro x y
    refine (bvs B).val_congr φ _ _ _ _ (beq x y) ?_ (fun j => j.elim0)
    rintro (i | i)
    · show _ ≤ beq (v i) (v i)
      rw [beq_refl]
      exact le_top
    · exact le_rfl
  refine ⟨(bvs B).cls U (sepName (v a) f), fun q => ?_⟩
  obtain ⟨x, rfl⟩ := (bvs B).cls_surj U q
  rw [BVS.memQ_cls, BVS.memQ_cls, bvs_mem, bvs_mem, bmem_sepName _ _ hf, BVS.Ult.inf_mem_iff]
  refine and_congr Iff.rfl ?_
  rw [← (bvs B).los_formula U bvs_minPrinciple φ (Sum.elim v (fun _ => x)) Fin.elim0]
  have h : (fun i => (bvs B).cls U (Sum.elim v (fun _ : Fin 1 => x) i)) =
      Sum.elim (fun i => (bvs B).cls U (v i)) (fun _ : Fin 1 => (bvs B).cls U x) := by
    funext i
    cases i <;> rfl
  rw [h]

theorem q_repl {P : Type} (φ : L.Formula (P ⊕ Fin 2)) (a : P) (w : P → (bvs B).Q U) :
    (∀ x, (bvs B).memQ U x (w a) → ∃! y,
      @Language.Formula.Realize L _ (strOf ((bvs B).memQ U)) _ φ (Sum.elim w ![x, y])) →
    ∃ b, ∀ y, (bvs B).memQ U y b ↔ ∃ x, (bvs B).memQ U x (w a) ∧
      @Language.Formula.Realize L _ (strOf ((bvs B).memQ U)) _ φ (Sum.elim w ![x, y]) := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v : P → BSet B, w = fun i => (bvs B).cls U (v i) :=
    ⟨fun i => ((bvs B).cls_surj U (w i)).choose,
      funext fun i => ((bvs B).cls_surj U (w i)).choose_spec.symm⟩
  intro H
  let F : BSet B → BSet B → B := fun x y => (bvs B).val φ (Sum.elim v ![x, y]) Fin.elim0
  have hF : ∀ x x' y y', beq x x' ⊓ beq y y' ⊓ F x y ≤ F x' y' := by
    intro x x' y y'
    refine (bvs B).val_congr φ _ _ _ _ (beq x x' ⊓ beq y y') ?_ (fun j => j.elim0)
    rintro (i | i)
    · show _ ≤ beq (v i) (v i)
      rw [beq_refl]
      exact le_top
    · fin_cases i
      · exact inf_le_left
      · exact inf_le_right
  have hF1 : ∀ x x' y, beq x x' ⊓ F x y ≤ F x' y := by
    intro x x' y
    have h := hF x x' y y
    rw [beq_refl, inf_top_eq] at h
    exact h
  have hF2 : ∀ x y y', beq y y' ⊓ F x y ≤ F x y' := by
    intro x y y'
    have h := hF x x y y'
    rw [beq_refl, top_inf_eq] at h
    exact h
  have hlos : ∀ x y, @Language.Formula.Realize L _ (strOf ((bvs B).memQ U)) _ φ
      (Sum.elim (fun i => (bvs B).cls U (v i)) ![(bvs B).cls U x, (bvs B).cls U y]) ↔
      F x y ∈ U.carrier := by
    intro x y
    rw [← (bvs B).los_formula U bvs_minPrinciple φ (Sum.elim v ![x, y]) Fin.elim0]
    have h : (fun i => (bvs B).cls U (Sum.elim v ![x, y] i)) =
        Sum.elim (fun i => (bvs B).cls U (v i)) ![(bvs B).cls U x, (bvs B).cls U y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    rw [h]
  let R : (v a).Idx → Type v := fun i => Set.range (fun y => F ((v a).elt i) y)
  have hrep : ∀ i (r : R i), ∃ y, F ((v a).elt i) y = r.1 := fun i r => r.2
  choose rep hrep using hrep
  let b : BSet B := mk (Σ i, R i) (fun p => rep p.1 p.2) (fun p => (v a).dom p.1 ⊓ p.2.1)
  have hb : ∀ y, bmem y b =
      ⨆ p : Σ i, R i, ((v a).dom p.1 ⊓ p.2.1) ⊓ beq y (rep p.1 p.2) := fun y => rfl
  refine ⟨(bvs B).cls U b, fun q => ?_⟩
  obtain ⟨y, rfl⟩ := (bvs B).cls_surj U q
  constructor
  · intro hy
    have hy' : bmem y b ∈ U.carrier := hy
    have hA : bmem y b ≤ ⨆ x, bmem x (v a) ⊓ F x y := by
      rw [hb]
      refine iSup_le ?_
      rintro ⟨i, r⟩
      refine le_iSup_of_le ((v a).elt i)
        (le_inf ((inf_le_left.trans inf_le_left).trans (dom_le_bmem (v a) i)) ?_)
      have h := hF2 ((v a).elt i) (rep i r) y
      rw [hrep] at h
      exact (le_inf (inf_le_right.trans (beq_symm_le _ _))
        (inf_le_left.trans inf_le_right)).trans h
    obtain ⟨x₀, hx₀⟩ := (bvs B).max_principle bvs_mixing (fun x => bmem x (v a) ⊓ F x y)
      (fun x x' => le_inf
        ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (bmem_left x x' (v a)))
        ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hF1 x x' y)))
    have h2 : bmem x₀ (v a) ⊓ F x₀ y ∈ U.carrier := U.up hy' (hA.trans hx₀)
    exact ⟨(bvs B).cls U x₀, U.up h2 inf_le_left, (hlos x₀ y).2 (U.up h2 inf_le_right)⟩
  · rintro ⟨qx, hqx, hφ⟩
    obtain ⟨x, rfl⟩ := (bvs B).cls_surj U qx
    have hxa : bmem x (v a) ∈ U.carrier := hqx
    have hFxy : F x y ∈ U.carrier := (hlos x y).1 hφ
    obtain ⟨e, he_le, he_dis, he_sup⟩ :=
      exists_disjoint_refinement (fun i => (v a).dom i ⊓ beq x ((v a).elt i))
    obtain ⟨y'', hy''⟩ := bvs_mixing (v a).Idx e
      (fun i => rep i ⟨F ((v a).elt i) y, y, rfl⟩) he_dis
    have hy''' : ∀ i, e i ≤ beq y'' (rep i ⟨F ((v a).elt i) y, y, rfl⟩) := hy''
    have hsupU : (⨆ i, e i) ⊓ F x y ∈ U.carrier := U.inf_mem (U.up hxa he_sup) hFxy
    have hstep : ∀ i, e i ⊓ F x y ≤ F ((v a).elt i) y := fun i =>
      (le_inf (inf_le_left.trans ((he_le i).trans inf_le_right)) inf_le_right).trans
        (hF1 x _ y)
    have hB : (⨆ i, e i) ⊓ F x y ≤ bmem y'' b := by
      rw [iSup_inf_eq, hb]
      refine iSup_le fun i => le_iSup_of_le ⟨i, ⟨F ((v a).elt i) y, y, rfl⟩⟩ ?_
      exact le_inf (le_inf (inf_le_left.trans ((he_le i).trans inf_le_left)) (hstep i))
        (inf_le_left.trans (hy''' i))
    have hC : (⨆ i, e i) ⊓ F x y ≤ F x y'' := by
      rw [iSup_inf_eq]
      refine iSup_le fun i => ?_
      have h3 := hF ((v a).elt i) x (rep i ⟨F ((v a).elt i) y, y, rfl⟩) y''
      rw [hrep] at h3
      refine le_trans (le_inf (le_inf ?_ ?_) (hstep i)) h3
      · exact inf_le_left.trans (((he_le i).trans inf_le_right).trans (beq_symm_le _ _))
      · exact inf_le_left.trans ((hy''' i).trans (beq_symm_le _ _))
    obtain ⟨y₁, -, huniq⟩ := H ((bvs B).cls U x) hqx
    have e1 : (bvs B).cls U y = y₁ := huniq _ hφ
    have e2 : (bvs B).cls U y'' = y₁ := huniq _ ((hlos x y'').2 (U.up hsupU hC))
    have e3 : (bvs B).cls U y = (bvs B).cls U y'' := e1.trans e2.symm
    rw [e3]
    exact U.up hsupU hB

theorem names_axioms
    (hchoice : ∀ a : (bvs B).Q U, (∀ x, (bvs B).memQ U x a → ∃ y, (bvs B).memQ U y x) →
      ∃ u f, UnionOf' ((bvs B).memQ U) u a ∧ FunctionFrom' ((bvs B).memQ U) f a u ∧
        ∀ x y, Relates' ((bvs B).memQ U) f x y → (bvs B).memQ U y x) :
    ZFCAxioms ((bvs B).memQ U) where
  ext := (extS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple extS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_extS]; exact U.top_mem))
  empty := (emptyS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple emptyS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_emptyS]; exact U.top_mem))
  pairing := (pairS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple pairS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_pairS]; exact U.top_mem))
  union := (unionS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple unionS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_unionS]; exact U.top_mem))
  power := (powerS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple powerS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_powerS]; exact U.top_mem))
  inf := (infS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple infS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_infS]; exact U.top_mem))
  found := (foundS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple foundS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_foundS]; exact U.top_mem))
  choice := hchoice
  sep := fun φ a w => q_sep U φ a w
  repl := fun φ a w => q_repl U φ a w

end BSet

theorem op_inj {N : Type u} (mem : N → N → Prop) {p x y x' y' : N}
    (h : OrderedPairOf' mem p x y) (h' : OrderedPairOf' mem p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨s', t', hs', ht', hp'⟩ := h'
  have hx : x = x' := by
    have h1 : mem s p := (hp s).2 (Or.inl rfl)
    rcases (hp' s).1 h1 with e | e
    · have h2 : mem x' s := by rw [e]; exact (hs' x').2 (Or.inl rfl)
      exact ((hs x').1 h2).elim Eq.symm Eq.symm
    · have h2 : mem x' s := by rw [e]; exact (ht' x').2 (Or.inl rfl)
      exact ((hs x').1 h2).elim Eq.symm Eq.symm
  subst hx
  refine ⟨rfl, ?_⟩
  have h2 : mem t p := (hp t).2 (Or.inr rfl)
  have h2' : mem t' p := (hp' t').2 (Or.inr rfl)
  have hyt : mem y t := (ht y).2 (Or.inr rfl)
  have hyt' : mem y' t' := (ht' y').2 (Or.inr rfl)
  rcases (hp' t).1 h2 with e | e
  · have hyx : y = x := by
      have h3 : mem y s' := by rw [← e]; exact hyt
      exact ((hs' y).1 h3).elim id id
    rcases (hp t').1 h2' with e' | e'
    · have h3 : mem y' s := by rw [← e']; exact hyt'
      rw [hyx]
      exact (((hs y').1 h3).elim id id).symm
    · have h3 : mem y' t := by rw [← e']; exact hyt'
      rcases (ht y').1 h3 with h4 | h4
      · rw [hyx]
        exact h4.symm
      · exact h4.symm
  · have h3 : mem y t' := by rw [← e]; exact hyt
    rcases (ht' y).1 h3 with h4 | h4
    · have h5 : mem y' t := by rw [e]; exact hyt'
      rcases (ht y').1 h5 with h6 | h6
      · rw [h4, h6]
      · exact h6.symm
    · exact h4

namespace BVS

variable {B : Type v} [CompleteBooleanAlgebra B]

theorem le_of_forall_ult {c d : B} (h : ∀ U : Ult B, c ∈ U.carrier → d ∈ U.carrier) :
    c ≤ d := by
  by_contra hcd
  have hne : c ⊓ dᶜ ≠ ⊥ := by
    intro h0
    exact hcd (disjoint_compl_right_iff.1 (disjoint_iff.2 h0))
  obtain ⟨U, hU⟩ := exists_ult (c ⊓ dᶜ) hne
  have h1 := h U (U.up hU inf_le_left)
  have h2 : dᶜ ∈ U.carrier := U.up hU inf_le_right
  exact (U.compl_mem_iff d).1 h2 h1

theorem Ult.sup_mem_iff (U : Ult B) (a b : B) :
    a ⊔ b ∈ U.carrier ↔ a ∈ U.carrier ∨ b ∈ U.carrier := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    have h1 : aᶜ ⊓ bᶜ ∈ U.carrier :=
      U.inf_mem ((U.compl_mem_iff a).2 hcon.1) ((U.compl_mem_iff b).2 hcon.2)
    rw [← compl_sup] at h1
    exact (U.compl_mem_iff _).1 h1 h
  · rintro (h | h)
    · exact U.up h le_sup_left
    · exact U.up h le_sup_right

end BVS

def refine {B : Type v} [CompleteBooleanAlgebra B] {ι : Type v} (f : ι → B) (i : ι) : B :=
  f i \ ⨆ (j : ι) (_ : WellOrderingRel j i), f j

section Refine

variable {B : Type v} [CompleteBooleanAlgebra B] {ι : Type v}

theorem refine_le (f : ι → B) (i : ι) : refine f i ≤ f i := sdiff_le

theorem refine_disjoint (f : ι → B) : ∀ i j, i ≠ j → Disjoint (refine f i) (refine f j) := by
  have key : ∀ i j, WellOrderingRel j i → Disjoint (refine f i) (refine f j) := by
    intro i j hji
    have h1 : refine f j ≤ ⨆ (c : ι) (_ : WellOrderingRel c i), f c :=
      le_trans sdiff_le (le_iSup₂ (f := fun (c : ι) (_ : WellOrderingRel c i) => f c) j hji)
    exact (disjoint_sdiff_self_left).mono_right h1
  intro i j hij
  rcases trichotomous_of (WellOrderingRel (α := ι)) i j with h | h | h
  · exact (key j i h).symm
  · exact absurd h hij
  · exact key i j h

theorem le_iSup_refine (f : ι → B) : (⨆ i, f i) ≤ ⨆ i, refine f i := by
  have hcov : ∀ i : ι, f i ≤ ⨆ j, refine f j := by
    intro i
    induction i using (IsWellFounded.wf (r := (WellOrderingRel (α := ι)))).induction with
    | _ i ih =>
      have h1 : f i ≤ (⨆ (j : ι) (_ : WellOrderingRel j i), f j) ⊔ refine f i :=
        sdiff_le_iff.1 le_rfl
      refine h1.trans (sup_le ?_ (le_iSup (fun j => refine f j) i))
      exact iSup₂_le fun c hc => ih c hc
  exact iSup_le hcov

theorem refine_congr (c : B) (f f' : ι → B) (h1 : ∀ i, c ⊓ f i ≤ f' i)
    (h2 : ∀ i, c ⊓ f' i ≤ f i) (i : ι) : c ⊓ refine f i ≤ refine f' i := by
  rw [refine, refine, le_sdiff]
  constructor
  · exact (inf_le_inf_left _ sdiff_le).trans (h1 i)
  · rw [disjoint_iff_inf_le]
    have h3 : c ⊓ (⨆ (j : ι) (_ : WellOrderingRel j i), f' j) ≤
        ⨆ (j : ι) (_ : WellOrderingRel j i), f j := by
      rw [inf_iSup₂_eq]
      exact iSup₂_mono fun j _ => h2 j
    have h4 : c ⊓ (f i \ ⨆ (j : ι) (_ : WellOrderingRel j i), f j) ⊓
        (⨆ (j : ι) (_ : WellOrderingRel j i), f' j) ≤
        (f i \ ⨆ (j : ι) (_ : WellOrderingRel j i), f j) ⊓
          ⨆ (j : ι) (_ : WellOrderingRel j i), f j :=
      le_inf (inf_le_left.trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h3)
    exact h4.trans (disjoint_sdiff_self_left).le_bot

end Refine

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B] (U : Ult B)

abbrev qcls (x : BSet B) : (bvs B).Q U := (bvs B).cls U x

abbrev qmem : (bvs B).Q U → (bvs B).Q U → Prop := (bvs B).memQ U

theorem qcls_surj : Function.Surjective (qcls U) := (bvs B).cls_surj U

theorem qcls_eq (x y : BSet B) : qcls U x = qcls U y ↔ beq x y ∈ U.carrier :=
  (bvs B).cls_eq U x y

theorem q_ext : ∀ a b : (bvs B).Q U, (∀ x, qmem U x a ↔ qmem U x b) → a = b :=
  (extS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple extS (fun e => e.elim)
    Fin.elim0).2 (by rw [top_extS]; exact U.top_mem))

theorem q_pair (x y : BSet B) : PairOf' (qmem U) (qcls U (pair x y)) (qcls U x) (qcls U y) := by
  intro z
  obtain ⟨z, rfl⟩ := qcls_surj U z
  show bmem z (pair x y) ∈ U.carrier ↔ _
  rw [bmem_pair, BVS.Ult.sup_mem_iff, qcls_eq, qcls_eq]

theorem q_pair_unique {s : (bvs B).Q U} {x y : BSet B}
    (h : PairOf' (qmem U) s (qcls U x) (qcls U y)) : s = qcls U (pair x y) :=
  q_ext U _ _ (fun z => (h z).trans (q_pair U x y z).symm)

def opair (x y : BSet B) : BSet B := pair (pair x x) (pair x y)

theorem q_opair (x y : BSet B) :
    OrderedPairOf' (qmem U) (qcls U (opair x y)) (qcls U x) (qcls U y) :=
  ⟨_, _, q_pair U x x, q_pair U x y, q_pair U (pair x x) (pair x y)⟩

theorem q_opair_iff (p x y : BSet B) :
    OrderedPairOf' (qmem U) (qcls U p) (qcls U x) (qcls U y) ↔ beq p (opair x y) ∈ U.carrier := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    obtain rfl := q_pair_unique U hs
    obtain rfl := q_pair_unique U ht
    exact (qcls_eq U _ _).1 (q_pair_unique U hp)
  · intro h
    have e : qcls U p = qcls U (opair x y) := (qcls_eq U _ _).2 h
    rw [e]
    exact q_opair U x y

theorem opair_inj_le (x y x' y' : BSet B) :
    beq (opair x y) (opair x' y') ≤ beq x x' ⊓ beq y y' :=
  BVS.le_of_forall_ult fun U h => by
    have e : qcls U (opair x y) = qcls U (opair x' y') := (qcls_eq U _ _).2 h
    have h1 := q_opair U x y
    have h2 := q_opair U x' y'
    rw [← e] at h2
    obtain ⟨e1, e2⟩ := op_inj _ h1 h2
    exact U.inf_mem ((qcls_eq U _ _).1 e1) ((qcls_eq U _ _).1 e2)

theorem opair_congr_le (x y x' y' : BSet B) :
    beq x x' ⊓ beq y y' ≤ beq (opair x y) (opair x' y') :=
  BVS.le_of_forall_ult fun U h => by
    have e1 : qcls U x = qcls U x' := (qcls_eq U _ _).2 (U.up h inf_le_left)
    have e2 : qcls U y = qcls U y' := (qcls_eq U _ _).2 (U.up h inf_le_right)
    have h1 := q_opair U x y
    rw [e1, e2] at h1
    exact (q_opair_iff U _ x' y').1 h1

theorem choice_names (a : BSet B) : ∃ (g : BSet B → BSet B) (F : BSet B),
    (∀ x x', beq x x' ⊓ bmem x a ≤ beq (g x) (g x')) ∧
    (∀ x, bmem x a ⊓ (⨆ z, bmem z x) ≤ bmem (g x) x) ∧
    (∀ x z, bmem (opair x z) F = bmem x a ⊓ beq z (g x)) ∧
    (∀ p, bmem p F ≤ ⨆ x, bmem x a ⊓ beq p (opair x (g x))) := by
  classical
  have hy : ∀ i : a.Idx, ∃ y, (⨆ z, bmem z (a.elt i)) ≤ bmem y (a.elt i) := fun i =>
    (bvs B).max_principle bvs_mixing (fun z => bmem z (a.elt i)) (fun z z' => bmem_left z z' _)
  choose y hy using hy
  let f : BSet B → a.Idx → B := fun x i => a.dom i ⊓ beq x (a.elt i)
  have hg : ∀ x, ∃ g, ∀ i, refine (f x) i ≤ beq g (y i) := fun x =>
    bvs_mixing a.Idx (refine (f x)) y (refine_disjoint _)
  choose g hg using hg
  have hcov : ∀ x, bmem x a ≤ ⨆ i, refine (f x) i := fun x => le_iSup_refine (f x)
  have hgext : ∀ x x', beq x x' ⊓ bmem x a ≤ beq (g x) (g x') := by
    intro x x'
    refine (inf_le_inf_left _ (hcov x)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    have h1 : beq x x' ⊓ refine (f x) i ≤ refine (f x') i :=
      refine_congr _ _ _
        (fun j => le_inf (inf_le_right.trans inf_le_left)
          ((le_inf (inf_le_left.trans (beq_symm_le _ _))
            (inf_le_right.trans inf_le_right)).trans (beq_trans x' x _)))
        (fun j => le_inf (inf_le_right.trans inf_le_left)
          ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (beq_trans x x' _))) i
    have h2 : beq x x' ⊓ refine (f x) i ≤ beq (g x) (y i) ⊓ beq (y i) (g x') :=
      le_inf (inf_le_right.trans (hg x i)) (h1.trans ((hg x' i).trans (beq_symm_le _ _)))
    exact h2.trans (beq_trans _ _ _)
  have hgmem : ∀ x, bmem x a ⊓ (⨆ z, bmem z x) ≤ bmem (g x) x := by
    intro x
    refine (inf_le_inf_right _ (hcov x)).trans ?_
    rw [iSup_inf_eq]
    refine iSup_le fun i => ?_
    have r1 : refine (f x) i ≤ beq x (a.elt i) := (refine_le _ i).trans inf_le_right
    have r2 : refine (f x) i ⊓ (⨆ z, bmem z x) ≤ bmem (y i) (a.elt i) := by
      refine le_trans ?_ (hy i)
      rw [inf_iSup_eq]
      exact iSup_le fun z => le_iSup_of_le z ((inf_le_inf_right _ r1).trans (bmem_right z x _))
    have r3 : refine (f x) i ⊓ (⨆ z, bmem z x) ≤ bmem (y i) x :=
      (le_inf (inf_le_left.trans (r1.trans (beq_symm_le _ _))) r2).trans
        (bmem_right (y i) _ x)
    exact (le_inf (inf_le_left.trans ((hg x i).trans (beq_symm_le _ _))) r3).trans
      (bmem_left (y i) (g x) x)
  refine ⟨g, mk a.Idx (fun i => opair (a.elt i) (g (a.elt i))) a.dom, hgext, hgmem, ?_, ?_⟩
  · intro x z
    apply le_antisymm
    · show (⨆ i, a.dom i ⊓ beq (opair x z) (opair (a.elt i) (g (a.elt i)))) ≤ _
      refine iSup_le fun i => ?_
      refine (inf_le_inf_left _ (opair_inj_le x z (a.elt i) (g (a.elt i)))).trans (le_inf ?_ ?_)
      · show _ ≤ ⨆ i, a.dom i ⊓ beq x (a.elt i)
        exact le_iSup_of_le i (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      · have h2 : a.dom i ⊓ (beq x (a.elt i) ⊓ beq z (g (a.elt i))) ≤
            beq (g (a.elt i)) (g x) :=
          (le_inf ((inf_le_right.trans inf_le_left).trans (beq_symm_le _ _))
            (inf_le_left.trans (dom_le_bmem a i))).trans (hgext _ _)
        exact (le_inf (inf_le_right.trans inf_le_right) h2).trans (beq_trans _ _ _)
    · show (⨆ i, a.dom i ⊓ beq x (a.elt i)) ⊓ beq z (g x) ≤
        ⨆ i, a.dom i ⊓ beq (opair x z) (opair (a.elt i) (g (a.elt i)))
      rw [iSup_inf_eq]
      refine iSup_le fun i => le_iSup_of_le i ?_
      refine le_inf (inf_le_left.trans inf_le_left) ?_
      refine le_trans ?_ (opair_congr_le x z _ _)
      refine le_inf (inf_le_left.trans inf_le_right) ?_
      have h3 : a.dom i ⊓ beq x (a.elt i) ⊓ beq z (g x) ≤ beq (g x) (g (a.elt i)) :=
        (le_inf (inf_le_left.trans inf_le_right)
          (inf_le_left.trans (le_iSup (fun i => a.dom i ⊓ beq x (a.elt i)) i))).trans
          (hgext _ _)
      exact (le_inf inf_le_right h3).trans (beq_trans _ _ _)
  · intro p
    show (⨆ i, a.dom i ⊓ beq p (opair (a.elt i) (g (a.elt i)))) ≤ _
    exact iSup_le fun i => le_iSup_of_le (a.elt i) (inf_le_inf_right _ (dom_le_bmem a i))

theorem q_choice : ∀ a : (bvs B).Q U, (∀ x, qmem U x a → ∃ y, qmem U y x) →
    ∃ u f, UnionOf' (qmem U) u a ∧ FunctionFrom' (qmem U) f a u ∧
      ∀ x y, Relates' (qmem U) f x y → qmem U y x := by
  intro qa hprem
  obtain ⟨a, rfl⟩ := qcls_surj U qa
  obtain ⟨g, F, hgext, hgmem, hF, hFle⟩ := choice_names a
  have hgU : ∀ x, bmem x a ∈ U.carrier → bmem (g x) x ∈ U.carrier := by
    intro x hx
    obtain ⟨qy, hy⟩ := hprem (qcls U x) hx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    have hy' : bmem y x ∈ U.carrier := hy
    exact U.up (U.inf_mem hx (U.up hy' (le_iSup (fun z => bmem z x) y))) (hgmem x)
  have hrel : ∀ x z, Relates' (qmem U) (qcls U F) (qcls U x) (qcls U z) ↔
      (bmem x a ∈ U.carrier ∧ beq z (g x) ∈ U.carrier) := by
    intro x z
    rw [← BVS.Ult.inf_mem_iff, ← hF]
    constructor
    · rintro ⟨qp, hp, hop⟩
      obtain ⟨p, rfl⟩ := qcls_surj U qp
      have h1 := (q_opair_iff U p x z).1 hop
      have hp' : bmem p F ∈ U.carrier := hp
      exact U.up (U.inf_mem h1 hp') (bmem_left p _ F)
    · intro h
      exact ⟨qcls U (opair x z), h, q_opair U x z⟩
  have hunion : UnionOf' (qmem U) (qcls U (sUnion a)) (qcls U a) := by
    intro qz
    obtain ⟨z, rfl⟩ := qcls_surj U qz
    show bmem z (sUnion a) ∈ U.carrier ↔ _
    rw [bmem_sUnion]
    constructor
    · intro h
      obtain ⟨x₀, hx₀⟩ := (bvs B).max_principle bvs_mixing (fun x => bmem x a ⊓ bmem z x)
        (fun x x' => le_inf
          ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (bmem_left x x' a))
          ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (bmem_right z x x')))
      have h2 := U.up h hx₀
      exact ⟨qcls U x₀, U.up h2 inf_le_left, U.up h2 inf_le_right⟩
    · rintro ⟨qx, hx, hz⟩
      obtain ⟨x, rfl⟩ := qcls_surj U qx
      have hx' : bmem x a ∈ U.carrier := hx
      have hz' : bmem z x ∈ U.carrier := hz
      exact U.up (U.inf_mem hx' hz') (le_iSup (fun x => bmem x a ⊓ bmem z x) x)
  have hgu : ∀ x, bmem x a ∈ U.carrier → qmem U (qcls U (g x)) (qcls U (sUnion a)) :=
    fun x hx => (hunion _).2 ⟨qcls U x, hx, hgU x hx⟩
  refine ⟨qcls U (sUnion a), qcls U F, hunion, ⟨?_, ?_⟩, ?_⟩
  · intro qp hp
    obtain ⟨p, rfl⟩ := qcls_surj U qp
    have hp' : bmem p F ∈ U.carrier := hp
    obtain ⟨x₀, hx₀⟩ := (bvs B).max_principle bvs_mixing
      (fun x => bmem x a ⊓ beq p (opair x (g x)))
      (fun x x' => le_inf
        ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (bmem_left x x' a))
        ((le_inf (inf_le_right.trans inf_le_right)
          ((le_inf inf_le_left ((inf_le_inf_left _ inf_le_left).trans (hgext x x'))).trans
            (opair_congr_le x (g x) x' (g x')))).trans (beq_trans _ _ _)))
    have h2 := U.up hp' ((hFle p).trans hx₀)
    have hx : bmem x₀ a ∈ U.carrier := U.up h2 inf_le_left
    exact ⟨qcls U x₀, qcls U (g x₀), hx, hgu x₀ hx,
      (q_opair_iff U p _ _).2 (U.up h2 inf_le_right)⟩
  · intro qx hx
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    have hx' : bmem x a ∈ U.carrier := hx
    refine ⟨qcls U (g x), ⟨hgu x hx', (hrel x (g x)).2 ⟨hx', by rw [beq_refl]; exact U.top_mem⟩⟩,
      ?_⟩
    rintro qz ⟨-, hz⟩
    obtain ⟨z, rfl⟩ := qcls_surj U qz
    exact (qcls_eq U _ _).2 ((hrel x z).1 hz).2
  · intro qx qz hxz
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨z, rfl⟩ := qcls_surj U qz
    obtain ⟨hx, hz⟩ := (hrel x z).1 hxz
    exact U.up (U.inf_mem (U.up hz (beq_symm_le _ _)) (hgU x hx)) (bmem_left (g x) z x)

theorem names_model : ZFCAxioms ((bvs B).memQ U) := names_axioms U (q_choice U)

theorem main_of_value (h : ∀ v xs, (bvs B).val chiS v xs ∈ U.carrier) :
    type_of% @OMA.S_mo_271154.main := by
  have hax := names_model U
  haveI := infinite_of_axioms _ hax
  exact landing ((bvs B).memQ U) hax
    ((chiS_iff _).1 (((bvs B).los_sentence U bvs_minPrinciple chiS (fun e => e.elim)
      Fin.elim0).2 (h _ _)))

end BSet

section SemI

variable {N : Type u} (mem : N → N → Prop)

def InjFun' (f a b : N) : Prop :=
  FunctionFrom' mem f a b ∧ ∀ x y z, Relates' mem f x z → Relates' mem f y z → x = y

end SemI

def injfP : L.Formula (Fin 3) :=
  inst funP ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ⊓
    ∀' ∀' ∀' ((inst relP ![Sum.inl 0, Sum.inr 0, Sum.inr 2]).imp
      ((inst relP ![Sum.inl 0, Sum.inr 1, Sum.inr 2]).imp (eqF (bv 0) (bv 1))))

theorem realize_injfP {N : Type u} (mem : N → N → Prop) (v : Fin 3 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 injfP v xs ↔
      InjFun' mem (v 0) (v 1) (v 2) := by
  simp [injfP, InjFun', Language.Formula.Realize, Fin.snoc, realize_inst]

def CCC (B : Type v) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (ι : Type v) (a : ι → B), (∀ i, a i ≠ ⊥) → (∀ i j, i ≠ j → Disjoint (a i) (a j)) →
    Countable ι

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

theorem bmem_self (x : BSet B) : bmem x x = ⊥ := by
  induction x with
  | mk ι A d ih =>
    rw [eq_bot_iff]
    show (⨆ k, d k ⊓ beq (mk ι A d) (A k)) ≤ ⊥
    refine iSup_le fun k => ?_
    have h1 : beq (mk ι A d) (A k) ⊓ d k ≤ bmem (A k) (A k) := beq_le_left (mk ι A d) (A k) k
    rw [ih k] at h1
    exact (le_of_eq (inf_comm _ _)).trans h1

theorem beq_eq_bot_of_bmem (x y : BSet B) (h : bmem y x = ⊤) : beq x y = ⊥ := by
  have h1 := bmem_right y x y
  rw [h, inf_top_eq, bmem_self] at h1
  exact eq_bot_iff.2 h1

def std {ι : Type v} (e : ι → BSet B) : BSet B := mk ι e (fun _ => ⊤)

theorem bmem_std {ι : Type v} (e : ι → BSet B) (x : BSet B) :
    bmem x (std e) = ⨆ i, beq x (e i) := by
  show (⨆ i, ⊤ ⊓ beq x (e i)) = _
  simp only [top_inf_eq]

theorem elt_bmem_std {ι : Type v} (e : ι → BSet B) (i : ι) : bmem (e i) (std e) = ⊤ := by
  rw [bmem_std, eq_top_iff]
  exact le_iSup_of_le i (le_of_eq (beq_refl _).symm)

theorem q_empty (U : Ult B) (z : (bvs B).Q U) : ¬ qmem U z (qcls U empty) := by
  obtain ⟨z, rfl⟩ := qcls_surj U z
  show ¬ bmem z empty ∈ U.carrier
  rw [bmem_empty]
  exact BVS.Ult.bot_notMem U

theorem q_succ (U : Ult B) (x : BSet B) (z : (bvs B).Q U) :
    qmem U z (qcls U (succ x)) ↔ qmem U z (qcls U x) ∨ z = qcls U x := by
  obtain ⟨z, rfl⟩ := qcls_surj U z
  show bmem z (succ x) ∈ U.carrier ↔ bmem z x ∈ U.carrier ∨ _
  rw [bmem_succ, BVS.Ult.sup_mem_iff, qcls_eq]

theorem succ_congr_le (x y : BSet B) : beq x y ≤ beq (succ x) (succ y) :=
  BVS.le_of_forall_ult fun U h => by
    have e : qcls U x = qcls U y := (qcls_eq U _ _).2 h
    refine (qcls_eq U _ _).1 (q_ext U _ _ fun z => ?_)
    rw [q_succ, q_succ, e]

theorem q_ind_ofNat (U : Ult B) {a : (bvs B).Q U} (h : InductiveSet' (qmem U) a) (n : ℕ) :
    qmem U (qcls U (ofNat n)) a := by
  induction n with
  | zero =>
    obtain ⟨e, he, hemp⟩ := h.1
    have h0 : e = qcls U (ofNat 0) :=
      q_ext U _ _ (fun x => ⟨fun hx => (hemp x hx).elim, fun hx => (q_empty U x hx).elim⟩)
    rw [← h0]
    exact he
  | succ n ih =>
    obtain ⟨s, hs, hsucc⟩ := h.2 _ ih
    have h0 : s = qcls U (ofNat (n + 1)) :=
      q_ext U _ _ (fun y => (hsucc y).trans (q_succ U (ofNat n) y).symm)
    rw [← h0]
    exact hs

def bind (a : BSet B) : B := (bvs B).val indP (fun _ => a) Fin.elim0

theorem bind_mem_iff (U : Ult B) (a : BSet B) :
    bind a ∈ U.carrier ↔ InductiveSet' (qmem U) (qcls U a) := by
  have h := (bvs B).los U bvs_minPrinciple indP (fun _ => a) Fin.elim0
  rw [realize_indP] at h
  exact h.symm

theorem bind_le (a : BSet B) (n : ℕ) : bind a ≤ bmem (ofNat n) a :=
  BVS.le_of_forall_ult fun U h => q_ind_ofNat U ((bind_mem_iff U a).1 h) n

theorem q_omega (U : Ult B) : IsOmega' (qmem U) (qcls U omega) := by
  refine ⟨⟨⟨qcls U (ofNat 0), ?_, q_empty U⟩, ?_⟩, ?_⟩
  · show bmem (ofNat 0) omega ∈ U.carrier
    rw [ofNat_bmem_omega]
    exact U.top_mem
  · intro qx hx
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    refine ⟨qcls U (succ x), ?_, q_succ U x⟩
    have hx' : bmem x omega ∈ U.carrier := hx
    refine U.up hx' ((bmem_omega_le x).trans (iSup_le fun n => ?_))
    have h1 : beq x (ofNat n) ≤ beq (succ x) (ofNat (n + 1)) := succ_congr_le x (ofNat n)
    have h2 := bmem_left (ofNat (n + 1)) (succ x) (omega : BSet B)
    rw [ofNat_bmem_omega, inf_top_eq] at h2
    exact (h1.trans (beq_symm_le _ _)).trans h2
  · intro qa ha qx hx
    obtain ⟨a, rfl⟩ := qcls_surj U qa
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    have hb := (bind_mem_iff U a).2 ha
    have hx' : bmem x omega ∈ U.carrier := hx
    refine U.up (U.inf_mem hb hx') ?_
    refine (inf_le_inf_left _ (bmem_omega_le x)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun n => ?_
    exact (le_inf (inf_le_right.trans (beq_symm_le _ _)) (inf_le_left.trans (bind_le a n))).trans
      (bmem_left (ofNat n) x a)

theorem ofNat_bmem_ofNat {m n : ℕ} (h : m < n) : bmem (ofNat m) (ofNat n : BSet B) = ⊤ := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    show bmem (ofNat m) (succ (ofNat n)) = ⊤
    rw [bmem_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
    · rw [ih h1, top_sup_eq]
    · rw [h1, beq_refl, sup_top_eq]

theorem ofNat_discrete (m n : ℕ) (h : m ≠ n) : beq (ofNat m) (ofNat n : BSet B) = ⊥ := by
  rcases lt_trichotomy m n with h1 | h1 | h1
  · rw [beq_symm]
    exact beq_eq_bot_of_bmem _ _ (ofNat_bmem_ofNat h1)
  · exact absurd h1 h
  · exact beq_eq_bot_of_bmem _ _ (ofNat_bmem_ofNat h1)

def brel (f x y : BSet B) : B := (bvs B).val relP ![f, x, y] Fin.elim0

theorem brel_mem_iff (U : Ult B) (f x y : BSet B) :
    brel f x y ∈ U.carrier ↔ Relates' (qmem U) (qcls U f) (qcls U x) (qcls U y) := by
  have h := (bvs B).los U bvs_minPrinciple relP ![f, x, y] Fin.elim0
  rw [realize_relP] at h
  exact h.symm

theorem brel_congr_right (f x y y' : BSet B) : beq y y' ⊓ brel f x y ≤ brel f x y' :=
  BVS.le_of_forall_ult fun U h => by
    have e : qcls U y = qcls U y' := (qcls_eq U _ _).2 (U.up h inf_le_left)
    have h1 := (brel_mem_iff U f x y).1 (U.up h inf_le_right)
    rw [e] at h1
    exact (brel_mem_iff U f x y').2 h1

def binjf (f a b : BSet B) : B := (bvs B).val injfP ![f, a, b] Fin.elim0

theorem binjf_mem_iff (U : Ult B) (f a b : BSet B) :
    binjf f a b ∈ U.carrier ↔ InjFun' (qmem U) (qcls U f) (qcls U a) (qcls U b) := by
  have h := (bvs B).los U bvs_minPrinciple injfP ![f, a, b] Fin.elim0
  rw [realize_injfP] at h
  exact h.symm

def binj (a b : BSet B) : B := (bvs B).val injP ![a, b] Fin.elim0

theorem binj_mem_iff (U : Ult B) (a b : BSet B) :
    binj a b ∈ U.carrier ↔ Injects' (qmem U) (qcls U a) (qcls U b) := by
  have h := (bvs B).los U bvs_minPrinciple injP ![a, b] Fin.elim0
  rw [realize_injP] at h
  exact h.symm

theorem binj_congr_left (x x' b : BSet B) : beq x x' ⊓ binj x' b ≤ binj x b :=
  BVS.le_of_forall_ult fun U h => by
    have e : qcls U x = qcls U x' := (qcls_eq U _ _).2 (U.up h inf_le_left)
    have h1 := (binj_mem_iff U x' b).1 (U.up h inf_le_right)
    rw [← e] at h1
    exact (binj_mem_iff U x b).2 h1

theorem no_injection_of_ccc (hccc : CCC B) {ι κ : Type v} (e : ι → BSet B) (a : BSet B)
    (ha : ∀ i, bmem (e i) a = ⊤) (hdisc : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (e' : κ → BSet B) (hfib : ∀ g : ι → κ, ∃ k, ¬ (g ⁻¹' {k}).Countable) (U : Ult B) :
    ¬ Injects' (qmem U) (qcls U a) (qcls U (std e')) := by
  rintro ⟨qf, hqf⟩
  obtain ⟨f, rfl⟩ := qcls_surj U qf
  have hc : binjf f a (std e') ∈ U.carrier := (binjf_mem_iff U f a (std e')).2 hqf
  have hcne : binjf f a (std e') ≠ ⊥ := by
    intro h0
    rw [h0] at hc
    exact BVS.Ult.bot_notMem U hc
  have hcov : ∀ i, binjf f a (std e') ≤ ⨆ k, brel f (e i) (e' k) := by
    intro i
    refine BVS.le_of_forall_ult fun U' h' => ?_
    obtain ⟨hfun, -⟩ := (binjf_mem_iff U' f a (std e')).1 h'
    have hi : qmem U' (qcls U' (e i)) (qcls U' a) := by
      show bmem (e i) a ∈ U'.carrier
      rw [ha i]
      exact U'.top_mem
    obtain ⟨qy, ⟨hy, hrel⟩, -⟩ := hfun.2 _ hi
    obtain ⟨y, rfl⟩ := qcls_surj U' qy
    have hy' : bmem y (std e') ∈ U'.carrier := hy
    have hr := (brel_mem_iff U' f (e i) y).2 hrel
    refine U'.up (U'.inf_mem hy' hr) ?_
    rw [bmem_std, iSup_inf_eq]
    exact iSup_le fun k => le_iSup_of_le k (brel_congr_right f (e i) y (e' k))
  have hex : ∀ i, ∃ k, binjf f a (std e') ⊓ brel f (e i) (e' k) ≠ ⊥ := by
    intro i
    by_contra hcon
    push_neg at hcon
    apply hcne
    rw [eq_bot_iff]
    have h1 : binjf f a (std e') ≤ binjf f a (std e') ⊓ ⨆ k, brel f (e i) (e' k) :=
      le_inf le_rfl (hcov i)
    rw [inf_iSup_eq] at h1
    exact h1.trans (iSup_le fun k => le_of_eq (hcon k))
  choose g hg using hex
  obtain ⟨k, hk⟩ := hfib g
  apply hk
  have hcount : Countable ↥(g ⁻¹' {k}) := by
    refine hccc ↥(g ⁻¹' {k}) (fun i => binjf f a (std e') ⊓ brel f (e i.1) (e' k)) ?_ ?_
    · intro i
      have h1 := hg i.1
      have h2 : g i.1 = k := i.2
      rw [h2] at h1
      exact h1
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      refine disjoint_iff_inf_le.2 (le_trans ?_ (le_of_eq (hdisc i.1 j.1 hne)))
      show (binjf f a (std e') ⊓ brel f (e i.1) (e' k)) ⊓
        (binjf f a (std e') ⊓ brel f (e j.1) (e' k)) ≤ beq (e i.1) (e j.1)
      refine BVS.le_of_forall_ult fun U' h' => ?_
      have h1 := U'.up h' inf_le_left
      have h2 := U'.up h' inf_le_right
      obtain ⟨-, hinj⟩ := (binjf_mem_iff U' f a (std e')).1 (U'.up h1 inf_le_left)
      exact (qcls_eq U' _ _).1 (hinj _ _ _ ((brel_mem_iff U' _ _ _).1 (U'.up h1 inf_le_right))
        ((brel_mem_iff U' _ _ _).1 (U'.up h2 inf_le_right)))
  exact Set.countable_coe_iff.1 hcount

section StdFun

variable {ι κ : Type v} (e : ι → BSet B) (e' : κ → BSet B) (h : ι → κ)

def stdFun : BSet B := std (fun i => opair (e i) (e' (h i)))

def stdRel (x y : BSet B) : B := ⨆ i, beq x (e i) ⊓ beq y (e' (h i))

theorem stdRel_iff (U : Ult B) (x y : BSet B) :
    Relates' (qmem U) (qcls U (stdFun e e' h)) (qcls U x) (qcls U y) ↔
      stdRel e e' h x y ∈ U.carrier := by
  constructor
  · rintro ⟨qp, hp, hop⟩
    obtain ⟨p, rfl⟩ := qcls_surj U qp
    have h1 := (q_opair_iff U p x y).1 hop
    have hp' : bmem p (std (fun i => opair (e i) (e' (h i)))) ∈ U.carrier := hp
    rw [bmem_std] at hp'
    refine U.up (U.inf_mem hp' h1) ?_
    show (⨆ i, beq p (opair (e i) (e' (h i)))) ⊓ beq p (opair x y) ≤
      ⨆ i, beq x (e i) ⊓ beq y (e' (h i))
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_iSup_of_le i ?_
    exact ((le_inf (inf_le_right.trans (beq_symm_le _ _)) inf_le_left).trans
      (beq_trans (opair x y) p _)).trans (opair_inj_le x y (e i) (e' (h i)))
  · intro hR
    refine ⟨qcls U (opair x y), ?_, q_opair U x y⟩
    show bmem (opair x y) (std (fun i => opair (e i) (e' (h i)))) ∈ U.carrier
    rw [bmem_std]
    have hle : stdRel e e' h x y ≤ ⨆ i, beq (opair x y) (opair (e i) (e' (h i))) :=
      iSup_mono fun i => opair_congr_le x y (e i) (e' (h i))
    exact U.up hR hle

theorem stdRel_fun (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (x y y' : BSet B) :
    stdRel e e' h x y ⊓ stdRel e e' h x y' ≤ beq y y' := by
  classical
  show (⨆ i, beq x (e i) ⊓ beq y (e' (h i))) ⊓ (⨆ j, beq x (e j) ⊓ beq y' (e' (h j))) ≤ _
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases hij : i = j
  · subst hij
    exact (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans (inf_le_right.trans (beq_symm_le _ _)))).trans (beq_trans y _ y')
  · refine le_trans ?_ (le_trans (le_of_eq (hd i j hij)) bot_le)
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (beq_symm_le _ _)))
      (inf_le_right.trans inf_le_left)).trans (beq_trans (e i) x (e j))

theorem stdRel_inj (hd' : ∀ i j, i ≠ j → beq (e' i) (e' j) = ⊥) (hinj : Function.Injective h)
    (x y z : BSet B) : stdRel e e' h x z ⊓ stdRel e e' h y z ≤ beq x y := by
  classical
  show (⨆ i, beq x (e i) ⊓ beq z (e' (h i))) ⊓ (⨆ j, beq y (e j) ⊓ beq z (e' (h j))) ≤ _
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases hij : i = j
  · subst hij
    exact (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans (inf_le_left.trans (beq_symm_le _ _)))).trans (beq_trans x _ y)
  · refine le_trans ?_
      (le_trans (le_of_eq (hd' (h i) (h j) (fun hh => hij (hinj hh)))) bot_le)
    exact (le_inf (inf_le_left.trans (inf_le_right.trans (beq_symm_le _ _)))
      (inf_le_right.trans inf_le_right)).trans (beq_trans (e' (h i)) z (e' (h j)))

theorem stdRel_witness (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (x : BSet B) :
    ∃ y, ∀ i, beq x (e i) ≤ beq y (e' (h i)) :=
  bvs_mixing ι (fun i => beq x (e i)) (fun i => e' (h i)) (fun i j hij =>
    disjoint_iff_inf_le.2 (le_trans
      ((le_inf (inf_le_left.trans (beq_symm_le _ _)) inf_le_right).trans
        (beq_trans (e i) x (e j)))
      (le_of_eq (hd i j hij))))

theorem q_std_injects (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (hd' : ∀ i j, i ≠ j → beq (e' i) (e' j) = ⊥) (hinj : Function.Injective h) (U : Ult B) :
    Injects' (qmem U) (qcls U (std e)) (qcls U (std e')) := by
  refine ⟨qcls U (stdFun e e' h), ⟨?_, ?_⟩, ?_⟩
  · intro qp hp
    obtain ⟨p, rfl⟩ := qcls_surj U qp
    have hp' : bmem p (std (fun i => opair (e i) (e' (h i)))) ∈ U.carrier := hp
    rw [bmem_std] at hp'
    have hdis : ∀ i j, i ≠ j → Disjoint (beq p (opair (e i) (e' (h i))))
        (beq p (opair (e j) (e' (h j)))) := by
      intro i j hij
      refine disjoint_iff_inf_le.2 (le_trans ?_ (le_of_eq (hd i j hij)))
      exact (((le_inf (inf_le_left.trans (beq_symm_le _ _)) inf_le_right).trans
        (beq_trans _ p _)).trans (opair_inj_le _ _ _ _)).trans inf_le_left
    obtain ⟨x₀, hx₀⟩ := bvs_mixing ι (fun i => beq p (opair (e i) (e' (h i)))) e hdis
    obtain ⟨y₀, hy₀⟩ := bvs_mixing ι (fun i => beq p (opair (e i) (e' (h i))))
      (fun i => e' (h i)) hdis
    have hx₀' : ∀ i, beq p (opair (e i) (e' (h i))) ≤ beq x₀ (e i) := hx₀
    have hy₀' : ∀ i, beq p (opair (e i) (e' (h i))) ≤ beq y₀ (e' (h i)) := hy₀
    refine ⟨qcls U x₀, qcls U y₀, ?_, ?_, ?_⟩
    · show bmem x₀ (std e) ∈ U.carrier
      rw [bmem_std]
      exact U.up hp' (iSup_mono fun i => hx₀' i)
    · show bmem y₀ (std e') ∈ U.carrier
      rw [bmem_std]
      exact U.up hp' (iSup_le fun i => le_iSup_of_le (h i) (hy₀' i))
    · refine (q_opair_iff U p x₀ y₀).2 (U.up hp' (iSup_le fun i => ?_))
      have h1 : beq p (opair (e i) (e' (h i))) ≤
          beq (opair (e i) (e' (h i))) (opair x₀ y₀) :=
        (le_inf ((hx₀' i).trans (beq_symm_le _ _)) ((hy₀' i).trans (beq_symm_le _ _))).trans
          (opair_congr_le _ _ _ _)
      exact (le_inf le_rfl h1).trans (beq_trans p _ _)
  · intro qx hx
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    have hx' : bmem x (std e) ∈ U.carrier := hx
    rw [bmem_std] at hx'
    obtain ⟨y₀, hy₀⟩ := stdRel_witness e e' h hd x
    have hR : stdRel e e' h x y₀ ∈ U.carrier :=
      U.up hx' (iSup_mono fun i => le_inf le_rfl (hy₀ i))
    refine ⟨qcls U y₀, ⟨?_, (stdRel_iff e e' h U x y₀).2 hR⟩, ?_⟩
    · show bmem y₀ (std e') ∈ U.carrier
      rw [bmem_std]
      exact U.up hx' (iSup_le fun i => le_iSup_of_le (h i) (hy₀ i))
    · rintro qy ⟨-, hy⟩
      obtain ⟨y, rfl⟩ := qcls_surj U qy
      have hR' := (stdRel_iff e e' h U x y).1 hy
      exact (qcls_eq U _ _).2 (U.up (U.inf_mem hR' hR) (stdRel_fun e e' h hd x y y₀))
  · intro qx qy qz hxz hyz
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    obtain ⟨z, rfl⟩ := qcls_surj U qz
    exact (qcls_eq U _ _).2 (U.up (U.inf_mem ((stdRel_iff e e' h U x z).1 hxz)
      ((stdRel_iff e e' h U y z).1 hyz)) (stdRel_inj e e' h hd' hinj x y z))

end StdFun

section OrdNames

variable {ι : Type v} [LinearOrder ι] [WellFoundedLT ι]

noncomputable def seg : ι → BSet B :=
  WellFounded.fix (wellFounded_lt (α := ι))
    (fun i rec => mk {j // j < i} (fun j => rec j.1 j.2) (fun _ => ⊤))

theorem seg_eq (i : ι) : (seg i : BSet B) = std (fun j : {j // j < i} => seg j.1) := by
  show WellFounded.fix _ _ i = _
  exact WellFounded.fix_eq _ _ _

variable (ι) in

noncomputable def ordn : BSet B := std (seg : ι → BSet B)

theorem bmem_seg (y : BSet B) (i : ι) :
    bmem y (seg i) = ⨆ j : {j // j < i}, beq y (seg j.1) := by
  rw [seg_eq, bmem_std]

theorem bmem_ordn (y : BSet B) : bmem y (ordn ι) = ⨆ i : ι, beq y (seg i) := bmem_std _ _

theorem seg_bmem_seg {i j : ι} (h : j < i) : bmem (seg j) (seg i : BSet B) = ⊤ := by
  rw [bmem_seg, eq_top_iff]
  exact le_iSup_of_le ⟨j, h⟩ (le_of_eq (beq_refl _).symm)

theorem seg_discrete (i j : ι) (h : i ≠ j) : beq (seg i) (seg j : BSet B) = ⊥ := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [beq_symm]
    exact beq_eq_bot_of_bmem _ _ (seg_bmem_seg h1)
  · exact absurd h1 h
  · exact beq_eq_bot_of_bmem _ _ (seg_bmem_seg h1)

theorem seg_trans (i : ι) (y z : BSet B) : bmem y (seg i) ⊓ bmem z y ≤ bmem z (seg i) := by
  rw [bmem_seg y i, iSup_inf_eq]
  refine iSup_le fun j => ?_
  refine (bmem_right z y (seg j.1)).trans ?_
  rw [bmem_seg z j.1, bmem_seg z i]
  exact iSup_le fun k => le_iSup_of_le ⟨k.1, k.2.trans j.2⟩ le_rfl

theorem seg_le_ordn (i : ι) (z : BSet B) : bmem z (seg i) ≤ bmem z (ordn ι) := by
  rw [bmem_seg z i, bmem_ordn]
  exact iSup_le fun k => le_iSup_of_le k.1 le_rfl

theorem q_ordn (U : Ult B) : IsOrdinal' (qmem U) (qcls U (ordn ι)) := by
  constructor
  · intro qx hx qy hy
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    have hx' : bmem x (ordn ι) ∈ U.carrier := hx
    have hy' : bmem y x ∈ U.carrier := hy
    rw [bmem_ordn] at hx'
    refine U.up (U.inf_mem hx' hy') ?_
    rw [iSup_inf_eq]
    exact iSup_le fun i => (bmem_right y x (seg i)).trans (seg_le_ordn i y)
  · intro qx hx qy hy qz hz
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    obtain ⟨z, rfl⟩ := qcls_surj U qz
    have hx' : bmem x (ordn ι) ∈ U.carrier := hx
    have hy' : bmem y x ∈ U.carrier := hy
    have hz' : bmem z y ∈ U.carrier := hz
    rw [bmem_ordn] at hx'
    refine U.up (U.inf_mem hx' (U.inf_mem hy' hz')) ?_
    rw [iSup_inf_eq]
    refine iSup_le fun i => ?_
    have h1 : beq x (seg i) ⊓ (bmem y x ⊓ bmem z y) ≤ bmem y (seg i) ⊓ bmem z y :=
      le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
        (bmem_right y x (seg i))) (inf_le_right.trans inf_le_right)
    have h2 := h1.trans (seg_trans i y z)
    exact (le_inf (inf_le_left.trans (beq_symm_le _ _)) h2).trans (bmem_right z (seg i) x)

end OrdNames

theorem q_next (hccc : CCC B) {ι κ : Type v} [LinearOrder κ] [WellFoundedLT κ]
    (e : ι → BSet B) (he : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (hfib : ∀ g : κ → ι, ∃ k, ¬ (g ⁻¹' {k}).Countable)
    (hseg : ∀ k : κ, ∃ h : {j // j < k} → ι, Function.Injective h) (U : Ult B) :
    NextCardinal' (qmem U) (qcls U (std e)) (qcls U (ordn κ)) := by
  refine ⟨q_ordn U, ?_, ?_⟩
  · exact no_injection_of_ccc hccc (seg : κ → BSet B) (ordn κ) (elt_bmem_std _) seg_discrete e
      hfib U
  · intro qc hc
    obtain ⟨x, rfl⟩ := qcls_surj U qc
    have hx : bmem x (ordn κ) ∈ U.carrier := hc
    rw [bmem_ordn] at hx
    refine (binj_mem_iff U x (std e)).1 (U.up hx (iSup_le fun k => ?_))
    have h1 : binj (seg k) (std e) = ⊤ := by
      rw [eq_top_iff]
      refine BVS.le_of_forall_ult fun U' _ => (binj_mem_iff U' _ _).2 ?_
      obtain ⟨h, hh⟩ := hseg k
      rw [seg_eq k]
      exact q_std_injects (fun j : {j // j < k} => seg j.1) e h
        (fun i j hij => seg_discrete _ _ (fun hij' => hij (Subtype.ext hij'))) he hh U'
    have h2 := binj_congr_left x (seg k) (std e)
    rw [h1, inf_top_eq] at h2
    exact h2

theorem q_pow (U : Ult B) (a : BSet B) : PowerSetOf' (qmem U) (qcls U (pow a)) (qcls U a) := by
  intro qx
  obtain ⟨x, rfl⟩ := qcls_surj U qx
  show bmem x (pow a) ∈ U.carrier ↔ _
  rw [bmem_pow]
  constructor
  · intro h qy hy
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    have hy' : bmem y x ∈ U.carrier := hy
    exact U.up (U.inf_mem (U.up h (iInf_le _ y)) hy') himp_inf_le
  · intro h
    obtain ⟨y₀, hy₀⟩ := (bvs B).max_principle bvs_mixing
      (fun y => (bmem y x ⇨ bmem y a)ᶜ) (fun y y' => by
        show beq y y' ⊓ (bmem y x ⇨ bmem y a)ᶜ ≤ (bmem y' x ⇨ bmem y' a)ᶜ
        refine BVS.le_of_forall_ult fun U' h' => ?_
        have e : qcls U' y = qcls U' y' := (qcls_eq U' _ _).2 (U'.up h' inf_le_left)
        have h1 := (U'.compl_mem_iff _).1 (U'.up h' inf_le_right)
        refine (U'.compl_mem_iff _).2 fun h2 => h1 ?_
        rw [BVS.Ult.imp_mem] at h2 ⊢
        intro h3
        have h3' : qmem U' (qcls U' y) (qcls U' x) := h3
        rw [e] at h3'
        have h4 : qmem U' (qcls U' y') (qcls U' a) := h2 h3'
        rw [← e] at h4
        exact h4)
    by_contra hcon
    have h1 : (⨅ y, bmem y x ⇨ bmem y a)ᶜ ∈ U.carrier := (U.compl_mem_iff _).2 hcon
    rw [compl_iInf] at h1
    have h2 := (U.compl_mem_iff _).1 (U.up h1 hy₀)
    apply h2
    rw [BVS.Ult.imp_mem]
    intro h3
    exact h (qcls U y₀) h3

def realName (χ : ℕ → B) : BSet B := sub omega (fun n : ULift.{v} ℕ => χ n.down)

theorem realName_bmem_pow (χ : ℕ → B) : bmem (realName χ) (pow omega) = ⊤ :=
  elt_bmem_std (fun χ' : ULift.{v} ℕ → B => sub omega χ') (fun n => χ n.down)

theorem bmem_ofNat_realName (χ : ℕ → B) (n : ℕ) : bmem (ofNat n) (realName χ) ≤ χ n := by
  show (⨆ m : ULift.{v} ℕ, (⊤ ⊓ χ m.down) ⊓ beq (ofNat n) (ofNat m.down)) ≤ χ n
  refine iSup_le fun m => ?_
  by_cases h : n = m.down
  · subst h
    exact inf_le_left.trans inf_le_right
  · rw [ofNat_discrete n m.down h, inf_bot_eq]
    exact bot_le

theorem beq_realName_le (χ χ' : ℕ → B) (n : ℕ) :
    beq (realName χ) (realName χ') ≤ χ n ⇨ χ' n := by
  rw [le_himp_iff]
  have h1 : beq (realName χ) (realName χ') ⊓ (⊤ ⊓ χ n) ≤ bmem (ofNat n) (realName χ') :=
    beq_le_left (realName χ) (realName χ') (⟨n⟩ : ULift.{v} ℕ)
  rw [top_inf_eq] at h1
  exact h1.trans (bmem_ofNat_realName χ' n)

theorem q_not_injects_pow (hccc : CCC B) {ι κ : Type v} (b : κ → ℕ → B)
    (hb : ∀ i j, i ≠ j → (⨅ n, (b i n ⇨ b j n) ⊓ (b j n ⇨ b i n)) = ⊥)
    (e' : ι → BSet B) (hfib : ∀ g : κ → ι, ∃ k, ¬ (g ⁻¹' {k}).Countable) (U : Ult B) :
    ¬ Injects' (qmem U) (qcls U (pow omega)) (qcls U (std e')) := by
  refine no_injection_of_ccc hccc (fun i => realName (b i)) (pow omega)
    (fun i => realName_bmem_pow (b i)) (fun i j hij => ?_) e' hfib U
  rw [eq_bot_iff]
  refine le_trans (le_iInf fun n => le_inf (beq_realName_le (b i) (b j) n) ?_)
    (le_of_eq (hb i j hij))
  rw [beq_symm]
  exact beq_realName_le (b j) (b i) n

end BSet

section Ground

theorem fibre_of_countable {X Y : Type} [Countable Y] (hX : ¬ Countable X) (g : X → Y) :
    ∃ k, ¬ (g ⁻¹' {k}).Countable := by
  by_contra hcon
  push_neg at hcon
  apply hX
  have h1 : (⋃ k, g ⁻¹' {k}).Countable := Set.countable_iUnion hcon
  have h2 : (⋃ k, g ⁻¹' {k}) = Set.univ := by
    ext x
    simp
  rw [h2] at h1
  exact Set.countable_univ_iff.1 h1

abbrev T1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

abbrev T2 : Type := (Cardinal.aleph.{0} 2).ord.ToType

theorem T1_not_countable : ¬ Countable T1 := by
  intro h
  have h1 : Cardinal.mk T1 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 h
  rw [Cardinal.mk_ord_toType] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_aleph_one)

theorem T1_seg (k : T1) : ∃ h : {j // j < k} → ULift.{0} ℕ, Function.Injective h := by
  have h1 : Cardinal.mk {j // j < k} < Cardinal.aleph 1 := Cardinal.mk_Iio_toType_ord_lt k
  have h1' : Cardinal.mk {j // j < k} ≤ Cardinal.aleph0 :=
    Order.lt_succ_iff.1 (lt_of_lt_of_eq h1 Cardinal.succ_aleph0.symm)
  haveI : Countable {j // j < k} := Cardinal.mk_le_aleph0_iff.1 h1'
  obtain ⟨f, hf⟩ := exists_injective_nat {j // j < k}
  exact ⟨fun j => ⟨f j⟩, fun a b hab => hf (ULift.up_injective hab)⟩

theorem T2_fibre (g : T2 → T1) : ∃ k, ¬ (g ⁻¹' {k}).Countable := by
  by_contra hcon
  push_neg at hcon
  have h1 : Cardinal.mk T2 ≤ Cardinal.mk T1 * Cardinal.aleph0 :=
    Cardinal.mk_le_mk_mul_of_mk_preimage_le g
      (fun b => Cardinal.mk_le_aleph0_iff.2 (Set.countable_coe_iff.2 (hcon b)))
  rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType, Cardinal.aleph_mul_aleph0] at h1
  exact absurd h1 (not_le.2 (Cardinal.aleph_lt_aleph.2 (by first | exact one_lt_two | norm_num)))

theorem T2_seg (k : T2) : ∃ h : {j // j < k} → T1, Function.Injective h := by
  have h1 : Cardinal.mk {j // j < k} < Cardinal.aleph 2 := Cardinal.mk_Iio_toType_ord_lt k
  have e : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph 1) := by
    rw [← Cardinal.aleph_succ, Ordinal.succ_one]
  have h1' : Cardinal.mk {j // j < k} ≤ Cardinal.aleph 1 :=
    Order.lt_succ_iff.1 (lt_of_lt_of_eq h1 e)
  have h2 : Cardinal.mk {j // j < k} ≤ Cardinal.mk T1 := by
    rw [Cardinal.mk_ord_toType]
    exact h1'
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 h2
  exact ⟨f, f.injective⟩

end Ground

namespace BSet

variable {B : Type} [CompleteBooleanAlgebra B]

theorem q_cardinals (hccc : CCC B) (U : Ult B) :
    IsOmega' (qmem U) (qcls U omega) ∧
    NextCardinal' (qmem U) (qcls U omega) (qcls U (ordn T1)) ∧
    NextCardinal' (qmem U) (qcls U (ordn T1)) (qcls U (ordn T2)) ∧
    PowerSetOf' (qmem U) (qcls U (pow omega)) (qcls U omega) :=
  ⟨q_omega U,
    q_next hccc (fun n : ULift.{0} ℕ => ofNat n.down)
      (fun i j hij => ofNat_discrete _ _ (fun h => hij (ULift.ext _ _ h)))
      (fibre_of_countable T1_not_countable) T1_seg U,
    q_next hccc (seg : T1 → BSet B) seg_discrete T2_fibre T2_seg U,
    q_pow U omega⟩

theorem q_not_ch (hccc : CCC B) (b : T2 → ℕ → B)
    (hb : ∀ i j, i ≠ j → (⨅ n, (b i n ⇨ b j n) ⊓ (b j n ⇨ b i n)) = ⊥) (U : Ult B) :
    ZFCAxioms (qmem U) ∧ ∃ w w₁ reals, IsOmega' (qmem U) w ∧ NextCardinal' (qmem U) w w₁ ∧
      PowerSetOf' (qmem U) reals w ∧ ¬ Injects' (qmem U) reals w₁ := by
  obtain ⟨h1, h2, -, h4⟩ := q_cardinals hccc U
  exact ⟨names_model U, qcls U omega, qcls U (ordn T1), qcls U (pow omega), h1, h2, h4,
    q_not_injects_pow hccc b hb (seg : T1 → BSet B) T2_fibre U⟩

theorem main_of_ccc (hccc : CCC B) (b : T2 → ℕ → B)
    (hb : ∀ i j, i ≠ j → (⨅ n, (b i n ⇨ b j n) ⊓ (b j n ⇨ b i n)) = ⊥) (U : Ult B)
    (hp : ∃ p, RelationOn' (qmem U) p (qcls U (ordn T2)) (qcls U (ordn T2)) ∧
      IsPO' (qmem U) (qcls U (ordn T2)) p ∧
      (∀ a, qmem U a (qcls U (ordn T2)) → HasSep' (qmem U) (qcls U omega) p a) ∧
      ¬ HasSep' (qmem U) (qcls U omega) p (qcls U (ordn T2))) :
    type_of% @OMA.S_mo_271154.main := by
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨h1, h2, h3, h4⟩ := q_cardinals hccc U
  have hax := names_model U
  haveI := infinite_of_axioms _ hax
  exact landing ((bvs B).memQ U) hax ⟨qcls U omega, qcls U (ordn T1), qcls U (ordn T2),
    qcls U (pow omega), p, h1, h2, h3, h4,
    q_not_injects_pow hccc b hb (seg : T1 → BSet B) T2_fibre U, hp1, hp2, hp3, hp4⟩

end BSet

noncomputable instance regCBA {α : Type v} [Order.Frame α] :
    CompleteBooleanAlgebra (Heyting.Regular α) :=
  { (inferInstance : BooleanAlgebra (Heyting.Regular α)),
    (Heyting.Regular.gi.liftCompleteLattice : CompleteLattice (Heyting.Regular α)) with }

section RO

variable {P : Type v} [Preorder P]

abbrev RO (P : Type v) [Preorder P] : Type v := Heyting.Regular (LowerSet P)

theorem ls_le {s t : LowerSet P} : s ≤ t ↔ ∀ ⦃x⦄, x ∈ s → x ∈ t := Iff.rfl

theorem lowerSet_mem_compl (s : LowerSet P) (p : P) : p ∈ sᶜ ↔ ∀ q, q ≤ p → q ∉ s := by
  constructor
  · intro h q hq hqs
    have h1 : LowerSet.Iic q ≤ s := ls_le.2 fun r hr => s.lower hr hqs
    have h2 : LowerSet.Iic q ≤ sᶜ := ls_le.2 fun r hr => sᶜ.lower (le_trans hr hq) h
    have h3 : LowerSet.Iic q ≤ ⊥ := (disjoint_compl_right (a := s)) h1 h2
    have h4 : q ∈ (⊥ : LowerSet P) := ls_le.1 h3 (le_refl q : q ∈ LowerSet.Iic q)
    simp at h4
  · intro h
    have h1 : LowerSet.Iic p ≤ sᶜ := by
      rw [le_compl_iff_disjoint_right]
      intro x hx1 hx2
      refine ls_le.2 fun q hq => ?_
      exact (h q (ls_le.1 hx1 hq) (ls_le.1 hx2 hq)).elim
    exact ls_le.1 h1 (le_refl p : p ∈ LowerSet.Iic p)

noncomputable def roOf (p : P) : RO P := Heyting.Regular.toRegular (LowerSet.Iic p)

theorem mem_roOf (p : P) : p ∈ ((roOf p : RO P) : LowerSet P) := by
  have h1 : LowerSet.Iic p ≤ ((roOf p : RO P) : LowerSet P) := by
    rw [roOf, Heyting.Regular.coe_toRegular]
    exact le_compl_compl
  exact ls_le.1 h1 (le_refl p : p ∈ LowerSet.Iic p)

theorem roOf_le (W : RO P) (p : P) (h : p ∈ (W : LowerSet P)) : roOf p ≤ W :=
  (Heyting.Regular.gi.gc _ _).2 (ls_le.2 fun r hr => (W : LowerSet P).lower hr h)

theorem roOf_mono {p q : P} (h : q ≤ p) : roOf q ≤ roOf p :=
  roOf_le _ q (((roOf p : RO P) : LowerSet P).lower h (mem_roOf p))

theorem exists_mem_of_ne_bot (W : RO P) (h : W ≠ ⊥) : ∃ p, p ∈ (W : LowerSet P) := by
  by_contra hcon
  push_neg at hcon
  apply h
  apply Heyting.Regular.coe_injective
  rw [Heyting.Regular.coe_bot, eq_bot_iff]
  exact ls_le.2 fun p hp => (hcon p hp).elim

theorem mem_roOf_imp (p q : P) (h : q ∈ ((roOf p : RO P) : LowerSet P)) :
    ∃ r, r ≤ q ∧ r ≤ p := by
  rw [roOf, Heyting.Regular.coe_toRegular, lowerSet_mem_compl] at h
  have h1 := h q (le_refl q)
  rw [lowerSet_mem_compl] at h1
  push_neg at h1
  obtain ⟨r, hr, hrp⟩ := h1
  exact ⟨r, hr, hrp⟩

theorem ccc_RO
    (hP : ∀ (ι : Type v) (p : ι → P), (∀ i j, i ≠ j → ¬ ∃ r, r ≤ p i ∧ r ≤ p j) → Countable ι) :
    CCC (RO P) := by
  intro ι a hne hdis
  have hex : ∀ i, ∃ p : P, p ∈ ((a i : RO P) : LowerSet P) := fun i =>
    exists_mem_of_ne_bot (a i) (hne i)
  choose p hp using hex
  refine hP ι p (fun i j hij hr => ?_)
  obtain ⟨r, hri, hrj⟩ := hr
  have h1 : roOf r ≤ a i := roOf_le _ r ((a i : LowerSet P).lower hri (hp i))
  have h2 : roOf r ≤ a j := roOf_le _ r ((a j : LowerSet P).lower hrj (hp j))
  have h3 : roOf r ≤ ⊥ := (hdis i j hij) h1 h2
  have h4 := mem_roOf r
  rw [le_bot_iff.1 h3, Heyting.Regular.coe_bot] at h4
  simp at h4

end RO

theorem compat_aux {X : Type} (c : X → X) : ∀ n : ℕ, ∀ (ι : Type) (s : ι → Finset X),
    ¬ Countable ι → (∀ i, ∀ a ∈ s i, c a ∉ s i) → (∀ i, (s i).card ≤ n) →
    ∃ i j, i ≠ j ∧ ∀ a ∈ s i, c a ∉ s j := by
  classical
  intro n
  induction n with
  | zero =>
    intro ι s hι _ hcard
    have hne : ∃ i j : ι, i ≠ j := by
      by_contra h
      push_neg at h
      haveI : Subsingleton ι := ⟨h⟩
      exact hι inferInstance
    obtain ⟨i, j, hij⟩ := hne
    refine ⟨i, j, hij, fun a ha => ?_⟩
    have h0 : s i = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hcard i))
    rw [h0] at ha
    simp at ha
  | succ n ih =>
    intro ι s hι hcons hcard
    by_cases hA : ∃ x, ¬ Countable {i // x ∈ s i}
    · obtain ⟨x, hx⟩ := hA
      obtain ⟨i, j, hij, h⟩ := ih {i // x ∈ s i} (fun i => (s i.1).erase x) hx
        (fun i a ha hca => hcons i.1 a (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hca))
        (fun i => by
          show ((s i.1).erase x).card ≤ n
          have h1 := Finset.card_erase_of_mem i.2
          have h2 := hcard i.1
          omega)
      refine ⟨i.1, j.1, fun h' => hij (Subtype.ext h'), fun a ha hca => ?_⟩
      by_cases hax : a = x
      · subst hax
        exact hcons j.1 a j.2 hca
      · by_cases hcx : c a = x
        · exact hcons i.1 a ha (hcx ▸ i.2)
        · exact h a (Finset.mem_erase.2 ⟨hax, ha⟩) (Finset.mem_erase.2 ⟨hcx, hca⟩)
    · push_neg at hA
      have hι' : Nonempty ι := by
        by_contra h
        haveI := not_nonempty_iff.1 h
        exact hι inferInstance
      obtain ⟨i₀⟩ := hι'
      have hex : ∃ j, j ≠ i₀ ∧ ∀ a ∈ s i₀, c a ∉ s j := by
        by_contra hcon
        push_neg at hcon
        apply hι
        have hcov : (Set.univ : Set ι) ⊆ {i₀} ∪ ⋃ a ∈ (s i₀ : Set X), {j | c a ∈ s j} := by
          intro j _
          by_cases hj : j = i₀
          · exact Or.inl hj
          · obtain ⟨a, ha, hca⟩ := hcon j hj
            exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ha) hca)
        exact Set.countable_univ_iff.1 (((Set.countable_singleton i₀).union
          (Set.Countable.biUnion (Finset.countable_toSet (s i₀))
            (fun a _ => Set.countable_coe_iff.1 (hA (c a))))).mono hcov)
      obtain ⟨j, hj, h⟩ := hex
      exact ⟨i₀, j, fun h' => hj h'.symm, h⟩

theorem compat_exists {X : Type} (c : X → X) (ι : Type) (s : ι → Finset X) (hι : ¬ Countable ι)
    (hcons : ∀ i, ∀ a ∈ s i, c a ∉ s i) : ∃ i j, i ≠ j ∧ ∀ a ∈ s i, c a ∉ s j := by
  have hn : ∃ n, ¬ Countable {i // (s i).card = n} := by
    by_contra hcon
    push_neg at hcon
    apply hι
    have hcov : (Set.univ : Set ι) ⊆ ⋃ n, {i | (s i).card = n} :=
      fun i _ => Set.mem_iUnion.2 ⟨_, rfl⟩
    exact Set.countable_univ_iff.1
      ((Set.countable_iUnion fun n => Set.countable_coe_iff.1 (hcon n)).mono hcov)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨i, j, hij, h⟩ := compat_aux c n {i // (s i).card = n} (fun i => s i.1) hn
    (fun i => hcons i.1) (fun i => le_of_eq i.2)
  exact ⟨i.1, j.1, fun h' => hij (Subtype.ext h'), h⟩

def Cond (J : Type) : Type := {s : Finset (J × Bool) // ∀ a ∈ s, (a.1, !a.2) ∉ s}

instance (J : Type) : Preorder (Cond J) where
  le p q := q.1 ⊆ p.1
  le_refl p := Finset.Subset.refl _
  le_trans p q r h1 h2 := Finset.Subset.trans h2 h1

theorem Cond.ccc (J : Type) (ι : Type) (p : ι → Cond J)
    (h : ∀ i j, i ≠ j → ¬ ∃ r, r ≤ p i ∧ r ≤ p j) : Countable ι := by
  classical
  by_contra hι
  obtain ⟨i, j, hij, hc⟩ := compat_exists (fun a : J × Bool => (a.1, !a.2)) ι (fun i => (p i).1) hι
    (fun i => (p i).2)
  refine h i j hij ⟨⟨(p i).1 ∪ (p j).1, ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩
  intro a ha hca
  rw [Finset.mem_union] at ha hca
  rcases ha with ha | ha
  · rcases hca with hca | hca
    · exact (p i).2 a ha hca
    · exact hc a ha hca
  · rcases hca with hca | hca
    · have h1 := hc _ hca
      have h2 : ((a.1, !a.2).1, !(a.1, !a.2).2) = a := by
        cases a
        simp
      rw [h2] at h1
      exact h1 ha
    · exact (p j).2 a ha hca

def bit {J : Type} (x : J) (v : Bool) : Cond J :=
  ⟨{(x, v)}, by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst ha
    simp⟩

abbrev CohenAlg : Type := RO (Cond (T2 × ℕ))

theorem cohen_ccc : CCC CohenAlg := ccc_RO (Cond.ccc (T2 × ℕ))

noncomputable def cohenBit (i : T2) (n : ℕ) : CohenAlg := roOf (bit (i, n) true)

theorem cohen_reals_differ (i j : T2) (hij : i ≠ j) :
    (⨅ n, (cohenBit i n ⇨ cohenBit j n) ⊓ (cohenBit j n ⇨ cohenBit i n)) = ⊥ := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := exists_mem_of_ne_bot _ hne

  have hfresh : ∃ n : ℕ, ∀ a ∈ p.1, a.1.2 ≠ n := by
    refine ⟨(p.1.image (fun a : (T2 × ℕ) × Bool => a.1.2)).sup id + 1, fun a ha heq => ?_⟩
    have h1 : id a.1.2 ≤ (p.1.image (fun a : (T2 × ℕ) × Bool => a.1.2)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ha)
    simp only [id] at h1
    omega
  obtain ⟨n, hn⟩ := hfresh
  have hq : ∀ a ∈ p.1 ∪ {((i, n), true), ((j, n), false)},
      (a.1, !a.2) ∉ p.1 ∪ {((i, n), true), ((j, n), false)} := by
    intro a ha hca
    rw [Finset.mem_union] at ha hca
    rcases ha with ha | ha
    · rcases hca with hca | hca
      · exact p.2 a ha hca
      · have h3 : a.1.2 = n := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hca
          rcases hca with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
        exact hn a ha h3
    · have ha' : a = ((i, n), true) ∨ a = ((j, n), false) := by simpa using ha
      rcases ha' with rfl | rfl
      · rcases hca with hca | hca
        · exact hn _ hca rfl
        · simp at hca <;> first | exact hij hca | exact hij hca.symm
      · rcases hca with hca | hca
        · exact hn _ hca rfl
        · simp at hca <;> first | exact hij hca | exact hij hca.symm
  let q : Cond (T2 × ℕ) := ⟨p.1 ∪ {((i, n), true), ((j, n), false)}, hq⟩
  have hqp : q ≤ p := Finset.subset_union_left
  have hqi : q ≤ bit (i, n) true :=
    Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (by simp))
  have hqj : ((j, n), false) ∈ q.1 := Finset.mem_union_right _ (by simp)
  have hW : roOf q ≤ ⨅ n, (cohenBit i n ⇨ cohenBit j n) ⊓ (cohenBit j n ⇨ cohenBit i n) :=
    roOf_le _ q (LowerSet.lower _ hqp hp)
  have h1 : roOf q ≤ cohenBit i n ⇨ cohenBit j n := (hW.trans (iInf_le _ n)).trans inf_le_left
  have h2 : roOf q ≤ cohenBit j n :=
    (le_inf le_rfl (roOf_mono hqi)).trans (le_himp_iff.1 h1)
  have h3 : q ∈ ((cohenBit j n : CohenAlg) : LowerSet (Cond (T2 × ℕ))) :=
    ls_le.1 (Heyting.Regular.coe_le_coe.2 h2) (mem_roOf q)
  obtain ⟨r, hrq, hrj⟩ := mem_roOf_imp _ _ h3
  have h4 : ((j, n), false) ∈ r.1 := hrq hqj
  have h5 : ((j, n), true) ∈ r.1 := hrj (Finset.mem_singleton_self _)
  exact r.2 _ h5 h4

theorem roOf_ne_bot {P : Type v} [Preorder P] (p : P) : (roOf p : RO P) ≠ ⊥ := by
  intro h
  have h4 := mem_roOf p
  rw [h, Heyting.Regular.coe_bot] at h4
  simp at h4

theorem cohen_model : ∃ (N : Type 1) (mem : N → N → Prop), ZFCAxioms mem ∧
    ∃ w w₁ reals, IsOmega' mem w ∧ NextCardinal' mem w w₁ ∧ PowerSetOf' mem reals w ∧
      ¬ Injects' mem reals w₁ := by
  obtain ⟨U, -⟩ := BVS.exists_ult
    (roOf (⟨∅, fun a ha => by simp at ha⟩ : Cond (T2 × ℕ)) : CohenAlg) (roOf_ne_bot _)
  exact ⟨_, BSet.qmem U, BSet.q_not_ch cohen_ccc cohenBit cohen_reals_differ U⟩

def gateS : L.Sentence :=
  ∃' ∃' ∃' (inst omegaP ![Sum.inr 0] ⊓ (inst nextP ![Sum.inr 0, Sum.inr 1] ⊓
    (inst powP ![Sum.inr 2, Sum.inr 0] ⊓ ∼(inst injP ![Sum.inr 2, Sum.inr 1]))))

theorem gateS_iff {N : Type u} (mem : N → N → Prop) :
    @Language.Sentence.Realize L N (strOf mem) gateS ↔
      ∃ w w₁ reals, IsOmega' mem w ∧ (NextCardinal' mem w w₁ ∧
        (PowerSetOf' mem reals w ∧ ¬ Injects' mem reals w₁)) := by
  simp [gateS, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc, realize_inst]

theorem cohen : ∃ (M : Type) (E : M → M → Prop), ModelsZFC E ∧
    ∃ w w₁ reals : M, IsOmega E w ∧ NextCardinal E w w₁ ∧ PowerSetOf E reals w ∧
      ¬ Injects E reals w₁ := by
  obtain ⟨N, mem, hax, hg⟩ := cohen_model
  haveI := infinite_of_axioms mem hax
  obtain ⟨E, hE, hT⟩ := descend mem hax
  obtain ⟨w, w₁, r, h1, h2, h3, h4⟩ := (gateS_iff E).1 (hT gateS ((gateS_iff mem).2 hg))
  exact ⟨ℕ, E, hE, w, w₁, r, h1, h2, h3, h4⟩

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

theorem disc_inf {ι : Type v} (e : ι → BSet B) (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (x : BSet B) {i j : ι} (h : i ≠ j) : beq x (e i) ⊓ beq x (e j) ≤ ⊥ :=
  ((le_inf (inf_le_left.trans (beq_symm_le _ _)) inf_le_right).trans
    (beq_trans (e i) x (e j))).trans (le_of_eq (hd i j h))

theorem std_cases₂ {ι κ : Type v} (e : ι → BSet B) (e' : κ → BSet B) (x y : BSet B) (c d : B)
    (h : ∀ i j, c ⊓ (beq x (e i) ⊓ beq y (e' j)) ≤ d) :
    c ⊓ (bmem x (std e) ⊓ bmem y (std e')) ≤ d := by
  simp only [bmem_std, inf_iSup_eq, iSup_inf_eq]
  exact iSup_le fun _ => iSup_le fun _ => h _ _

theorem std_cases₃ {ι : Type v} (e : ι → BSet B) (x y z : BSet B) (c d : B)
    (h : ∀ i j k, c ⊓ (beq x (e i) ⊓ (beq y (e j) ⊓ beq z (e k))) ≤ d) :
    c ⊓ (bmem x (std e) ⊓ (bmem y (std e) ⊓ bmem z (std e))) ≤ d := by
  simp only [bmem_std, inf_iSup_eq, iSup_inf_eq]
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => h _ _ _

theorem exists_of_iSup_std {K : Type v} (g : K → BSet B) (Φ : BSet B → B)
    (hΦ : ∀ z z', beq z z' ⊓ Φ z ≤ Φ z') (U : Ult B) (h : (⨆ k, Φ (g k)) ∈ U.carrier) :
    ∃ z, bmem z (std g) ∈ U.carrier ∧ Φ z ∈ U.carrier := by
  obtain ⟨z₀, hz₀⟩ := (bvs B).max_principle bvs_mixing (fun z => bmem z (std g) ⊓ Φ z)
    (fun z z' => by
      show beq z z' ⊓ (bmem z (std g) ⊓ Φ z) ≤ bmem z' (std g) ⊓ Φ z'
      exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (bmem_left z z' _))
        ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hΦ z z')))
  have h1 : (⨆ k, Φ (g k)) ≤ bmem z₀ (std g) ⊓ Φ z₀ := by
    refine le_trans (iSup_le fun k => ?_) hz₀
    refine le_iSup_of_le (g k) ?_
    show Φ (g k) ≤ bmem (g k) (std g) ⊓ Φ (g k)
    rw [elt_bmem_std, top_inf_eq]
  have h2 := U.up h h1
  exact ⟨z₀, U.up h2 inf_le_left, U.up h2 inf_le_right⟩

section RelNames

variable {ι : Type v} (e : ι → BSet B) (ρ : ι → ι → B)

def relName : BSet B :=
  mk (ι × ι) (fun ij => opair (e ij.1) (e ij.2)) (fun ij => ρ ij.1 ij.2)

def relVal (x y : BSet B) : B := ⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))

theorem relVal_ge (x y : BSet B) (i j : ι) :
    ρ i j ⊓ (beq x (e i) ⊓ beq y (e j)) ≤ relVal e ρ x y := by
  show _ ≤ ⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))
  exact le_iSup_of_le i (le_iSup_of_le j le_rfl)

theorem relName_iff (U : Ult B) (x y : BSet B) :
    Relates' (qmem U) (qcls U (relName e ρ)) (qcls U x) (qcls U y) ↔
      relVal e ρ x y ∈ U.carrier := by
  constructor
  · rintro ⟨qp, hp, hop⟩
    obtain ⟨p, rfl⟩ := qcls_surj U qp
    have h1 := (q_opair_iff U p x y).1 hop
    have hp' : (⨆ ij : ι × ι, ρ ij.1 ij.2 ⊓ beq p (opair (e ij.1) (e ij.2))) ∈ U.carrier := hp
    refine U.up (U.inf_mem hp' h1) ?_
    rw [iSup_inf_eq]
    refine iSup_le fun ij => le_trans ?_ (relVal_ge e ρ x y ij.1 ij.2)
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    exact ((le_inf (inf_le_right.trans (beq_symm_le _ _)) (inf_le_left.trans inf_le_right)).trans
      (beq_trans (opair x y) p _)).trans (opair_inj_le x y (e ij.1) (e ij.2))
  · intro hR
    refine ⟨qcls U (opair x y), ?_, q_opair U x y⟩
    show (⨆ ij : ι × ι, ρ ij.1 ij.2 ⊓ beq (opair x y) (opair (e ij.1) (e ij.2))) ∈ U.carrier
    have hle : relVal e ρ x y ≤
        ⨆ ij : ι × ι, ρ ij.1 ij.2 ⊓ beq (opair x y) (opair (e ij.1) (e ij.2)) := by
      show (⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))) ≤ _
      exact iSup_le fun i => iSup_le fun j => le_iSup_of_le (i, j)
        (le_inf inf_le_left (inf_le_right.trans (opair_congr_le x y (e i) (e j))))
    exact U.up hR hle

theorem relVal_le (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (x y : BSet B) (i j : ι) :
    relVal e ρ x y ⊓ (beq x (e i) ⊓ beq y (e j)) ≤ ρ i j := by
  classical
  show (⨆ i', ⨆ j', ρ i' j' ⊓ (beq x (e i') ⊓ beq y (e j'))) ⊓ (beq x (e i) ⊓ beq y (e j)) ≤ ρ i j
  rw [iSup_inf_eq]
  refine iSup_le fun i' => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun j' => ?_
  by_cases hi : i' = i
  · by_cases hj : j' = j
    · subst hi
      subst hj
      exact inf_le_left.trans inf_le_left
    · exact ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (inf_le_right.trans inf_le_right)).trans (disc_inf e hd y hj)).trans bot_le
  · exact ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_left)).trans (disc_inf e hd x hi)).trans bot_le

theorem relVal_trans (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (htrans : ∀ i j k, ρ i j ⊓ ρ j k ≤ ρ i k) (x y z : BSet B) :
    relVal e ρ x y ⊓ relVal e ρ y z ≤ relVal e ρ x z := by
  classical
  show (⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))) ⊓
    (⨆ j', ⨆ k, ρ j' k ⊓ (beq y (e j') ⊓ beq z (e k))) ≤ _
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun j => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j' => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun k => ?_
  by_cases hj : j = j'
  · subst hj
    refine le_trans ?_ (relVal_ge e ρ x z i k)
    exact le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
      (htrans i j k)) (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · exact ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (disc_inf e hd y hj)).trans bot_le

theorem relVal_antisymm (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (hanti : ∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥) (x y : BSet B) :
    relVal e ρ x y ⊓ relVal e ρ y x ≤ beq x y := by
  classical
  show (⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))) ⊓
    (⨆ j', ⨆ i', ρ j' i' ⊓ (beq y (e j') ⊓ beq x (e i'))) ≤ _
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun j => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j' => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun i' => ?_
  by_cases hi : i = i'
  · by_cases hj : j = j'
    · subst hi
      subst hj
      by_cases hij : i = j
      · subst hij
        exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
          (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (beq_symm_le _ _))))).trans
          (beq_trans x (e i) y)
      · exact ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
          (le_of_eq (hanti i j hij))).trans bot_le
    · exact ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (disc_inf e hd y hj)).trans
        bot_le
  · exact ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (disc_inf e hd x hi)).trans
      bot_le

theorem relVal_refl (hrefl : ∀ i, ρ i i = ⊤) (x : BSet B) :
    bmem x (std e) ≤ relVal e ρ x x := by
  rw [bmem_std]
  refine iSup_le fun i => le_trans ?_ (relVal_ge e ρ x x i i)
  rw [hrefl, top_inf_eq]
  exact le_inf le_rfl le_rfl

theorem relVal_total (htot : ∀ i j, ρ i j ⊔ ρ j i = ⊤) (x y : BSet B) :
    bmem x (std e) ⊓ bmem y (std e) ≤ relVal e ρ x y ⊔ relVal e ρ y x := by
  have key : (⊤ : B) ⊓ (bmem x (std e) ⊓ bmem y (std e)) ≤ relVal e ρ x y ⊔ relVal e ρ y x := by
    refine std_cases₂ e e x y _ _ fun i j => ?_
    have h1 : ⊤ ⊓ (beq x (e i) ⊓ beq y (e j)) ≤
        (ρ i j ⊔ ρ j i) ⊓ (beq x (e i) ⊓ beq y (e j)) := by
      rw [htot]
    rw [inf_sup_right] at h1
    refine h1.trans (sup_le_sup (relVal_ge e ρ x y i j) ?_)
    exact (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right)
      (inf_le_right.trans inf_le_left))).trans (relVal_ge e ρ y x j i)
  rwa [top_inf_eq] at key

theorem q_relName_on (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (U : Ult B) :
    RelationOn' (qmem U) (qcls U (relName e ρ)) (qcls U (std e)) (qcls U (std e)) := by
  classical
  intro qp hp
  obtain ⟨p, rfl⟩ := qcls_surj U qp
  have hp' : (⨆ ij : ι × ι, ρ ij.1 ij.2 ⊓ beq p (opair (e ij.1) (e ij.2))) ∈ U.carrier := hp
  have hp'' : (⨆ ij : ι × ι, beq p (opair (e ij.1) (e ij.2))) ∈ U.carrier :=
    U.up hp' (iSup_mono fun ij => inf_le_right)
  have hdis : ∀ a b : ι × ι, a ≠ b → Disjoint (beq p (opair (e a.1) (e a.2)))
      (beq p (opair (e b.1) (e b.2))) := by
    intro a b hab
    have h1 : beq p (opair (e a.1) (e a.2)) ⊓ beq p (opair (e b.1) (e b.2)) ≤
        beq (e a.1) (e b.1) ⊓ beq (e a.2) (e b.2) :=
      ((le_inf (inf_le_left.trans (beq_symm_le _ _)) inf_le_right).trans
        (beq_trans _ p _)).trans (opair_inj_le _ _ _ _)
    refine disjoint_iff_inf_le.2 (h1.trans ?_)
    by_cases h : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h' => hab (Prod.ext h h')
      exact inf_le_right.trans (le_of_eq (hd _ _ h2))
    · exact inf_le_left.trans (le_of_eq (hd _ _ h))
  obtain ⟨x₀, hx₀⟩ := bvs_mixing (ι × ι) (fun ij => beq p (opair (e ij.1) (e ij.2)))
    (fun ij => e ij.1) hdis
  obtain ⟨y₀, hy₀⟩ := bvs_mixing (ι × ι) (fun ij => beq p (opair (e ij.1) (e ij.2)))
    (fun ij => e ij.2) hdis
  have hx₀' : ∀ ij : ι × ι, beq p (opair (e ij.1) (e ij.2)) ≤ beq x₀ (e ij.1) := hx₀
  have hy₀' : ∀ ij : ι × ι, beq p (opair (e ij.1) (e ij.2)) ≤ beq y₀ (e ij.2) := hy₀
  refine ⟨qcls U x₀, qcls U y₀, ?_, ?_, ?_⟩
  · show bmem x₀ (std e) ∈ U.carrier
    rw [bmem_std]
    exact U.up hp'' (iSup_le fun ij => le_iSup_of_le ij.1 (hx₀' ij))
  · show bmem y₀ (std e) ∈ U.carrier
    rw [bmem_std]
    exact U.up hp'' (iSup_le fun ij => le_iSup_of_le ij.2 (hy₀' ij))
  · refine (q_opair_iff U p x₀ y₀).2 (U.up hp'' (iSup_le fun ij => ?_))
    have h1 : beq p (opair (e ij.1) (e ij.2)) ≤
        beq (opair (e ij.1) (e ij.2)) (opair x₀ y₀) :=
      (le_inf ((hx₀' ij).trans (beq_symm_le _ _)) ((hy₀' ij).trans (beq_symm_le _ _))).trans
        (opair_congr_le _ _ _ _)
    exact (le_inf le_rfl h1).trans (beq_trans p _ _)

theorem q_relName_po (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (hrefl : ∀ i, ρ i i = ⊤)
    (htrans : ∀ i j k, ρ i j ⊓ ρ j k ≤ ρ i k) (hanti : ∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥)
    (U : Ult B) : IsPO' (qmem U) (qcls U (std e)) (qcls U (relName e ρ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro qx hx
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    have hx' : bmem x (std e) ∈ U.carrier := hx
    exact (relName_iff e ρ U x x).2 (U.up hx' (relVal_refl e ρ hrefl x))
  · intro qx qy qz _ _ _ hxy hyz
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    obtain ⟨z, rfl⟩ := qcls_surj U qz
    exact (relName_iff e ρ U x z).2 (U.up (U.inf_mem ((relName_iff e ρ U x y).1 hxy)
      ((relName_iff e ρ U y z).1 hyz)) (relVal_trans e ρ hd htrans x y z))
  · intro qx qy _ _ hxy hyx
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    exact (qcls_eq U _ _).2 (U.up (U.inf_mem ((relName_iff e ρ U x y).1 hxy)
      ((relName_iff e ρ U y x).1 hyx)) (relVal_antisymm e ρ hd hanti x y))

end RelNames

end BSet

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

def bsep (w p a : BSet B) : B := (bvs B).val sepP ![w, p, a] Fin.elim0

theorem bsep_mem_iff (U : Ult B) (w p a : BSet B) :
    bsep w p a ∈ U.carrier ↔ HasSep' (qmem U) (qcls U w) (qcls U p) (qcls U a) := by
  have h := (bvs B).los U bvs_minPrinciple sepP ![w, p, a] Fin.elim0
  rw [realize_sepP] at h
  exact h.symm

theorem bsep_congr (w p a a' : BSet B) : beq a a' ⊓ bsep w p a' ≤ bsep w p a :=
  BVS.le_of_forall_ult fun U h => by
    have e : qcls U a = qcls U a' := (qcls_eq U _ _).2 (U.up h inf_le_left)
    have h1 := (bsep_mem_iff U w p a').1 (U.up h inf_le_right)
    rw [← e] at h1
    exact (bsep_mem_iff U w p a).2 h1

theorem q_sep_of_std {ι : Type v} (e : ι → BSet B) (w p : BSet B)
    (h : ∀ (U' : Ult B) (i : ι), HasSep' (qmem U') (qcls U' w) (qcls U' p) (qcls U' (e i)))
    (U : Ult B) (qa : (bvs B).Q U) (ha : qmem U qa (qcls U (std e))) :
    HasSep' (qmem U) (qcls U w) (qcls U p) qa := by
  obtain ⟨a, rfl⟩ := qcls_surj U qa
  have hx : bmem a (std e) ∈ U.carrier := ha
  rw [bmem_std] at hx
  refine (bsep_mem_iff U w p a).1 (U.up hx (iSup_le fun i => ?_))
  have h1 : bsep w p (e i) = ⊤ := by
    rw [eq_top_iff]
    exact BVS.le_of_forall_ult fun U' _ => (bsep_mem_iff U' _ _ _).2 (h U' i)
  have h2 := bsep_congr w p a (e i)
  rw [h1, inf_top_eq] at h2
  exact h2

section RelMore

variable {ι : Type v} (e : ι → BSet B) (ρ : ι → ι → B)

theorem relVal_elim (x y : BSet B) (c d : B)
    (h : ∀ i j, c ⊓ (ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))) ≤ d) : c ⊓ relVal e ρ x y ≤ d := by
  show c ⊓ (⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))) ≤ d
  rw [inf_iSup_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun j => h i j

theorem relVal_elim' (x y : BSet B) (d : B)
    (h : ∀ i j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j)) ≤ d) : relVal e ρ x y ≤ d := by
  show (⨆ i, ⨆ j, ρ i j ⊓ (beq x (e i) ⊓ beq y (e j))) ≤ d
  exact iSup_le fun i => iSup_le fun j => h i j

theorem relVal_ge_left (x : BSet B) (i j : ι) : ρ i j ⊓ beq x (e i) ≤ relVal e ρ x (e j) := by
  have h := relVal_ge e ρ x (e j) i j
  rwa [beq_refl, inf_top_eq] at h

theorem relVal_ge_right (y : BSet B) (i j : ι) : ρ i j ⊓ beq y (e j) ≤ relVal e ρ (e i) y := by
  have h := relVal_ge e ρ (e i) y i j
  rwa [beq_refl, top_inf_eq] at h

theorem relVal_congr_right (x z z' : BSet B) :
    beq z z' ⊓ relVal e ρ x z ≤ relVal e ρ x z' := by
  refine relVal_elim e ρ x z _ _ fun i j => le_trans ?_ (relVal_ge e ρ x z' i j)
  refine le_inf (inf_le_right.trans inf_le_left)
    (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left)) ?_)
  exact (le_inf (inf_le_left.trans (beq_symm_le _ _))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans (beq_trans z' z (e j))

theorem relVal_congr_left (x x' z : BSet B) :
    beq x x' ⊓ relVal e ρ x z ≤ relVal e ρ x' z := by
  refine relVal_elim e ρ x z _ _ fun i j => le_trans ?_ (relVal_ge e ρ x' z i j)
  refine le_inf (inf_le_right.trans inf_le_left)
    (le_inf ?_ (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  exact (le_inf (inf_le_left.trans (beq_symm_le _ _))
    (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (beq_trans x' x (e i))

theorem relVal_mono (ρ' : ι → ι → B) (h : ∀ i j, ρ i j ≤ ρ' i j) (x y : BSet B) :
    relVal e ρ x y ≤ relVal e ρ' x y :=
  relVal_elim' e ρ x y _ fun i j =>
    (le_inf (inf_le_left.trans (h i j)) inf_le_right).trans (relVal_ge e ρ' x y i j)

def strictOf (lam : ι → ι → B) (i j : ι) : B := lam i j ⊓ (lam j i)ᶜ

theorem strictOf_le (i j : ι) : strictOf ρ i j ≤ ρ i j := inf_le_left

theorem strictOf_self (i : ι) : strictOf ρ i i = ⊥ := by
  unfold strictOf
  exact inf_compl_eq_bot

theorem le_strictOf (hanti : ∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥) {i j : ι} (h : i ≠ j) :
    ρ i j ≤ strictOf ρ i j := by
  unfold strictOf
  exact le_inf le_rfl (le_compl_iff_disjoint_right.2 (disjoint_iff.2 (hanti i j h)))

theorem relVal_strict_le (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (x y : BSet B) :
    beq x y ⊓ relVal e (strictOf ρ) x y ≤ ⊥ := by
  classical
  refine relVal_elim e (strictOf ρ) x y _ _ fun i j => ?_
  by_cases h : i = j
  · subst h
    rw [strictOf_self]
    exact (inf_le_right.trans inf_le_left)
  · exact ((le_inf ((le_inf (inf_le_right.trans (inf_le_right.trans
      (inf_le_left.trans (beq_symm_le _ _)))) inf_le_left).trans (beq_trans (e i) x y))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans
      (beq_trans (e i) y (e j))).trans (le_of_eq (hd i j h))

theorem relVal_strict_ge (hanti : ∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥) (x y : BSet B) :
    (beq x y)ᶜ ⊓ relVal e ρ x y ≤ relVal e (strictOf ρ) x y := by
  classical
  refine relVal_elim e ρ x y _ _ fun i j => ?_
  by_cases h : i = j
  · subst h
    have h1 : beq x (e i) ⊓ beq y (e i) ≤ beq x y :=
      (le_inf inf_le_left (inf_le_right.trans (beq_symm_le _ _))).trans (beq_trans x (e i) y)
    exact ((le_inf inf_le_left ((inf_le_right.trans inf_le_right).trans h1)).trans
      (le_of_eq compl_inf_eq_bot)).trans bot_le
  · exact le_trans (le_inf ((inf_le_right.trans inf_le_left).trans (le_strictOf ρ hanti h))
      (inf_le_right.trans inf_le_right)) (relVal_ge e (strictOf ρ) x y i j)

theorem q_strict_iff (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (hanti : ∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥) (U : Ult B) (x y : BSet B) :
    (Relates' (qmem U) (qcls U (relName e ρ)) (qcls U x) (qcls U y) ∧ ¬ qcls U x = qcls U y) ↔
      relVal e (strictOf ρ) x y ∈ U.carrier := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (beq x y)ᶜ ∈ U.carrier :=
      (U.compl_mem_iff _).2 (fun h => h2 ((qcls_eq U x y).2 h))
    exact U.up (U.inf_mem h3 ((relName_iff e ρ U x y).1 h1)) (relVal_strict_ge e ρ hanti x y)
  · intro h
    refine ⟨(relName_iff e ρ U x y).2 (U.up h (relVal_mono e _ ρ (strictOf_le ρ) x y)), ?_⟩
    intro heq
    exact BVS.Ult.bot_notMem U
      (U.up (U.inf_mem ((qcls_eq U x y).1 heq) h) (relVal_strict_le e ρ hd x y))

end RelMore

theorem q_sepLO {κ C : Type v} [Countable C] (ek : κ → BSet B)
    (hdk : ∀ i j, i ≠ j → beq (ek i) (ek j) = ⊥) (lam : κ → κ → B)
    (hrefl : ∀ i, lam i i = ⊤) (htrans : ∀ i j k, lam i j ⊓ lam j k ≤ lam i k)
    (hanti : ∀ i j, i ≠ j → lam i j ⊓ lam j i = ⊥) (htot : ∀ i j, lam i j ⊔ lam j i = ⊤)
    (cc : C → κ) (hcc : Function.Injective cc) (h0 : κ → Nonempty C)
    (hL : ∀ l x, strictOf lam l x ≤ ⨆ c, strictOf lam l (cc c))
    (hH : ∀ x h, strictOf lam x h ≤ ⨆ c, strictOf lam (cc c) h)
    (hLH : ∀ l x h, strictOf lam l x ⊓ strictOf lam x h ≤
      ⨆ c, strictOf lam l (cc c) ⊓ strictOf lam (cc c) h)
    (U : Ult B) :
    RelationOn' (qmem U) (qcls U (relName ek lam)) (qcls U (std ek)) (qcls U (std ek)) ∧
    IsLO' (qmem U) (qcls U (std ek)) (qcls U (relName ek lam)) ∧
    Injects' (qmem U) (qcls U (std (fun c => ek (cc c)))) (qcls U omega) ∧
    Dense' (qmem U) (qcls U (std ek)) (qcls U (relName ek lam))
      (qcls U (std (fun c => ek (cc c)))) := by
  classical
  have hsub : ∀ z, bmem z (std (fun c => ek (cc c))) ≤ bmem z (std ek) := fun z => by
    rw [bmem_std, bmem_std]
    exact iSup_le fun c => le_iSup_of_le (cc c) le_rfl
  refine ⟨q_relName_on ek lam hdk U, ⟨q_relName_po ek lam hdk hrefl htrans hanti U, ?_⟩, ?_, ?_⟩
  · intro qx qy hx hy
    obtain ⟨x, rfl⟩ := qcls_surj U qx
    obtain ⟨y, rfl⟩ := qcls_surj U qy
    have hx' : bmem x (std ek) ∈ U.carrier := hx
    have hy' : bmem y (std ek) ∈ U.carrier := hy
    have h1 := U.up (U.inf_mem hx' hy') (relVal_total ek lam htot x y)
    rcases (BVS.Ult.sup_mem_iff U _ _).1 h1 with h | h
    · exact Or.inl ((relName_iff ek lam U x y).2 h)
    · exact Or.inr ((relName_iff ek lam U y x).2 h)
  · obtain ⟨g, hg⟩ := exists_injective_nat C
    exact q_std_injects (fun c => ek (cc c)) (fun n : ULift.{v} ℕ => ofNat n.down)
      (fun c => ULift.up (g c))
      (fun i j hij => hdk _ _ (fun h => hij (hcc h)))
      (fun m n hmn => ofNat_discrete _ _ (fun h => hmn (ULift.ext _ _ h)))
      (fun c c' h => hg (ULift.up_injective h)) U
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro qz hz
      obtain ⟨z, rfl⟩ := qcls_surj U qz
      have hz' : bmem z (std (fun c => ek (cc c))) ∈ U.carrier := hz
      exact U.up hz' (hsub z)
    · rintro ⟨qx, hx⟩
      obtain ⟨x, rfl⟩ := qcls_surj U qx
      have hx' : bmem x (std ek) ∈ U.carrier := hx
      have hne : Nonempty κ := by
        by_contra hne
        have hem : IsEmpty κ := not_nonempty_iff.1 hne
        rw [bmem_std, iSup_of_empty] at hx'
        exact BVS.Ult.bot_notMem U hx'
      obtain ⟨j⟩ := hne
      obtain ⟨c⟩ := h0 j
      refine ⟨qcls U (ek (cc c)), ?_, ?_⟩
      · show bmem (ek (cc c)) (std ek) ∈ U.carrier
        rw [elt_bmem_std]
        exact U.top_mem
      · have h1 := elt_bmem_std (fun c => ek (cc c)) c
        show bmem ((fun c => ek (cc c)) c) (std (fun c => ek (cc c))) ∈ U.carrier
        rw [h1]
        exact U.top_mem
    · rintro ql _ ⟨qx, _, hlx⟩
      obtain ⟨l, rfl⟩ := qcls_surj U ql
      obtain ⟨x, rfl⟩ := qcls_surj U qx
      have h1 := (q_strict_iff ek lam hdk hanti U l x).1 hlx
      have h2 : relVal ek (strictOf lam) l x ≤
          ⨆ c, relVal ek (strictOf lam) l (ek (cc c)) := by
        refine relVal_elim' ek (strictOf lam) l x _ fun i j => ?_
        refine le_trans (le_inf (inf_le_left.trans (hL i j)) (inf_le_right.trans inf_le_left)) ?_
        rw [iSup_inf_eq]
        exact iSup_le fun c => le_iSup_of_le c (relVal_ge_left ek (strictOf lam) l i (cc c))
      obtain ⟨z, hz1, hz2⟩ := exists_of_iSup_std (fun c => ek (cc c))
        (fun z => relVal ek (strictOf lam) l z)
        (fun z z' => relVal_congr_right ek (strictOf lam) l z z') U (U.up h1 h2)
      exact ⟨qcls U z, U.up hz1 (hsub z), hz1, (q_strict_iff ek lam hdk hanti U l z).2 hz2⟩
    · rintro qh _ ⟨qx, _, hxh⟩
      obtain ⟨h, rfl⟩ := qcls_surj U qh
      obtain ⟨x, rfl⟩ := qcls_surj U qx
      have h1 := (q_strict_iff ek lam hdk hanti U x h).1 hxh
      have h2 : relVal ek (strictOf lam) x h ≤
          ⨆ c, relVal ek (strictOf lam) (ek (cc c)) h := by
        refine relVal_elim' ek (strictOf lam) x h _ fun i j => ?_
        refine le_trans (le_inf (inf_le_left.trans (hH i j)) (inf_le_right.trans inf_le_right)) ?_
        rw [iSup_inf_eq]
        exact iSup_le fun c => le_iSup_of_le c (relVal_ge_right ek (strictOf lam) h (cc c) j)
      obtain ⟨z, hz1, hz2⟩ := exists_of_iSup_std (fun c => ek (cc c))
        (fun z => relVal ek (strictOf lam) z h)
        (fun z z' => relVal_congr_left ek (strictOf lam) z z' h) U (U.up h1 h2)
      exact ⟨qcls U z, U.up hz1 (hsub z), hz1, (q_strict_iff ek lam hdk hanti U z h).2 hz2⟩
    · rintro ql qh _ _ ⟨qx, _, hlx, hxh⟩
      obtain ⟨l, rfl⟩ := qcls_surj U ql
      obtain ⟨h, rfl⟩ := qcls_surj U qh
      obtain ⟨x, rfl⟩ := qcls_surj U qx
      have h1 := (q_strict_iff ek lam hdk hanti U l x).1 hlx
      have h1' := (q_strict_iff ek lam hdk hanti U x h).1 hxh
      have h2 : relVal ek (strictOf lam) l x ⊓ relVal ek (strictOf lam) x h ≤
          ⨆ c, relVal ek (strictOf lam) l (ek (cc c)) ⊓
            relVal ek (strictOf lam) (ek (cc c)) h := by
        refine relVal_elim ek (strictOf lam) x h _ _ fun i' j' => ?_
        rw [inf_comm]
        refine relVal_elim ek (strictOf lam) l x _ _ fun i j => ?_
        by_cases hj : j = i'
        · subst hj
          refine le_trans (le_inf ((le_inf (inf_le_right.trans inf_le_left)
            (inf_le_left.trans inf_le_left)).trans (hLH i j j'))
            (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
              (inf_le_left.trans (inf_le_right.trans inf_le_right)))) ?_
          rw [iSup_inf_eq]
          refine iSup_le fun c => le_iSup_of_le c (le_inf ?_ ?_)
          · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
              (relVal_ge_left ek (strictOf lam) l i (cc c))
          · exact (le_inf (inf_le_left.trans inf_le_right)
              (inf_le_right.trans inf_le_right)).trans
              (relVal_ge_right ek (strictOf lam) h (cc c) j')
        · exact ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
            (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans
            (disc_inf ek hdk x (Ne.symm hj))).trans bot_le
      obtain ⟨z, hz1, hz2⟩ := exists_of_iSup_std (fun c => ek (cc c))
        (fun z => relVal ek (strictOf lam) l z ⊓ relVal ek (strictOf lam) z h)
        (fun z z' => le_inf
          ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
            (relVal_congr_right ek (strictOf lam) l z z'))
          ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
            (relVal_congr_left ek (strictOf lam) z z' h))) U (U.up (U.inf_mem h1 h1') h2)
      exact ⟨qcls U z, U.up hz1 (hsub z), hz1,
        (q_strict_iff ek lam hdk hanti U l z).2 (U.up hz2 inf_le_left),
        (q_strict_iff ek lam hdk hanti U z h).2 (U.up hz2 inf_le_right)⟩

theorem q_hasSep_std {ι κ C : Type v} [Countable C] (e : ι → BSet B)
    (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥) (ρ : ι → ι → B)
    (s : κ → ι) (hs : Function.Injective s) (lam : κ → κ → B)
    (hrefl : ∀ i, lam i i = ⊤) (htrans : ∀ i j k, lam i j ⊓ lam j k ≤ lam i k)
    (hanti : ∀ i j, i ≠ j → lam i j ⊓ lam j i = ⊥) (htot : ∀ i j, lam i j ⊔ lam j i = ⊤)
    (hext : ∀ i j, ρ (s i) (s j) ≤ lam i j)
    (cc : C → κ) (hcc : Function.Injective cc) (h0 : κ → Nonempty C)
    (hL : ∀ l x, strictOf lam l x ≤ ⨆ c, strictOf lam l (cc c))
    (hH : ∀ x h, strictOf lam x h ≤ ⨆ c, strictOf lam (cc c) h)
    (hLH : ∀ l x h, strictOf lam l x ⊓ strictOf lam x h ≤
      ⨆ c, strictOf lam l (cc c) ⊓ strictOf lam (cc c) h)
    (U : Ult B) :
    HasSep' (qmem U) (qcls U omega) (qcls U (relName e ρ))
      (qcls U (std (fun j => e (s j)))) := by
  have hdk : ∀ i j : κ, i ≠ j → beq (e (s i)) (e (s j)) = ⊥ :=
    fun i j hij => hd _ _ (fun h => hij (hs h))
  obtain ⟨h1, h2, h3, h4⟩ := q_sepLO (fun j => e (s j)) hdk lam hrefl htrans hanti htot cc hcc h0
    hL hH hLH U
  refine ⟨_, _, h1, h2, ?_, h3, h4⟩
  intro qx qy hx hy hxy
  obtain ⟨x, rfl⟩ := qcls_surj U qx
  obtain ⟨y, rfl⟩ := qcls_surj U qy
  have hx' : bmem x (std (fun j => e (s j))) ∈ U.carrier := hx
  have hy' : bmem y (std (fun j => e (s j))) ∈ U.carrier := hy
  have h5 := (relName_iff e ρ U x y).1 hxy
  refine (relName_iff (fun j => e (s j)) lam U x y).2 (U.up (U.inf_mem h5 (U.inf_mem hx' hy')) ?_)
  refine std_cases₂ (fun j => e (s j)) (fun j => e (s j)) x y _ _ fun i j => ?_
  refine le_trans (le_inf ((relVal_le e ρ hd x y (s i) (s j)).trans (hext i j)) inf_le_right)
    (relVal_ge (fun j => e (s j)) lam x y i j)

end BSet

section SemO

variable {N : Type u} (mem : N → N → Prop)

def SepBody' (w p a r d f : N) : Prop :=
  IsLO' mem a r ∧ ((∀ x y, mem x a → mem y a → Relates' mem p x y → Relates' mem r x y) ∧
    (InjFun' mem f d w ∧ Dense' mem a r d))

end SemO

def bodyP : L.Formula (Fin 6) :=
  inst loP ![Sum.inl 2, Sum.inl 3] ⊓
    ((∀' ∀' ((mF (bv 0) (fv 2)).imp ((mF (bv 1) (fv 2)).imp
      ((inst relP ![Sum.inl 1, Sum.inr 0, Sum.inr 1]).imp
        (inst relP ![Sum.inl 3, Sum.inr 0, Sum.inr 1]))))) ⊓
    (inst injfP ![Sum.inl 5, Sum.inl 4, Sum.inl 0] ⊓
      inst denseP ![Sum.inl 2, Sum.inl 3, Sum.inl 4]))

theorem realize_bodyP {N : Type u} (mem : N → N → Prop) (v : Fin 6 → N) (xs : Fin 0 → N) :
    @Language.BoundedFormula.Realize L N (strOf mem) _ 0 bodyP v xs ↔
      SepBody' mem (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp [bodyP, SepBody', Language.Formula.Realize, Fin.snoc, realize_inst, realize_injfP]

namespace BSet

variable {B : Type v} [CompleteBooleanAlgebra B]

def bbody (w p a r d f : BSet B) : B := (bvs B).val bodyP ![w, p, a, r, d, f] Fin.elim0

theorem bbody_mem_iff (U : Ult B) (w p a r d f : BSet B) :
    bbody w p a r d f ∈ U.carrier ↔ SepBody' (qmem U) (qcls U w) (qcls U p) (qcls U a)
      (qcls U r) (qcls U d) (qcls U f) := by
  have h := (bvs B).los U bvs_minPrinciple bodyP ![w, p, a, r, d, f] Fin.elim0
  rw [realize_bodyP] at h
  exact h.symm

theorem brel_congr_left (f x x' y : BSet B) : beq x x' ⊓ brel f x y ≤ brel f x' y :=
  BVS.le_of_forall_ult fun U h => by
    have e : qcls U x = qcls U x' := (qcls_eq U _ _).2 (U.up h inf_le_left)
    have h1 := (brel_mem_iff U f x y).1 (U.up h inf_le_right)
    rw [e] at h1
    exact (brel_mem_iff U f x' y).2 h1

theorem aux_between (X c bd R1 R2 bq S1 S2 Dm : B) (F : ℕ → B)
    (hc : X ≤ c) (hd : X ≤ bd) (hR1 : X ≤ R1) (hR2 : X ≤ R2)
    (h1 : bq ⊓ R1 ≤ S1) (h2 : bq ⊓ R2 ≤ S2) (h3 : bq ⊓ bd ≤ Dm) (h4 : c ⊓ Dm ≤ ⨆ n, F n) :
    X ⊓ bq ≤ ⨆ n, (Dm ⊓ F n) ⊓ (S1 ⊓ S2) := by
  have t1 : X ⊓ bq ≤ S1 := (le_inf inf_le_right (inf_le_left.trans hR1)).trans h1
  have t2 : X ⊓ bq ≤ S2 := (le_inf inf_le_right (inf_le_left.trans hR2)).trans h2
  have t3 : X ⊓ bq ≤ Dm := (le_inf inf_le_right (inf_le_left.trans hd)).trans h3
  have t6 : X ⊓ bq ≤ (⨆ n, F n) ⊓ (Dm ⊓ (S1 ⊓ S2)) :=
    le_inf ((le_inf (inf_le_left.trans hc) t3).trans h4) (le_inf t3 (le_inf t1 t2))
  rw [iSup_inf_eq] at t6
  exact t6.trans (iSup_le fun n => le_iSup_of_le n
    (le_inf (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      (inf_le_right.trans inf_le_right)))

theorem relVal_at {ι : Type v} (e : ι → BSet B) (ρ : ι → ι → B) (i j : ι) :
    ρ i j ≤ relVal e ρ (e i) (e j) := by
  have h := relVal_ge_left e ρ (e i) i j
  rwa [beq_refl, inf_top_eq] at h

theorem q_not_hasSep {ι : Type v} (e : ι → BSet B) (hd : ∀ i j, i ≠ j → beq (e i) (e j) = ⊥)
    (ρ : ι → ι → B)
    (hNE : ∀ (c : B) (σ : ι → ι → B) (φ : ι → ℕ → B),
      (∀ i j, i ≠ j → c ⊓ (σ i j ⊓ σ j i) ≤ ⊥) →
      (∀ i j k, c ⊓ (σ i j ⊓ σ j k) ≤ σ i k) →
      (∀ i j, c ⊓ ρ i j ≤ σ i j) →
      (∀ i j n, i ≠ j → c ⊓ (φ i n ⊓ φ j n) ≤ ⊥) →
      (∀ i j k, i ≠ j → j ≠ k → c ⊓ (σ i j ⊓ σ j k) ≤
        ⨆ m : {m // m ≠ i ∧ m ≠ k}, ⨆ n : ℕ, φ m.1 n ⊓ (σ i m.1 ⊓ σ m.1 k)) → c = ⊥)
    (U : Ult B) :
    ¬ HasSep' (qmem U) (qcls U omega) (qcls U (relName e ρ)) (qcls U (std e)) := by
  classical
  rintro ⟨qr, qd, _, hlo, hext, ⟨qf, hf, hinj⟩, hdense⟩
  obtain ⟨r, rfl⟩ := qcls_surj U qr
  obtain ⟨d, rfl⟩ := qcls_surj U qd
  obtain ⟨f, rfl⟩ := qcls_surj U qf
  have hc : bbody omega (relName e ρ) (std e) r d f ∈ U.carrier :=
    (bbody_mem_iff U _ _ _ _ _ _).2 ⟨hlo, hext, ⟨hf, hinj⟩, hdense⟩
  suffices key : bbody omega (relName e ρ) (std e) r d f = ⊥ by
    rw [key] at hc
    exact BVS.Ult.bot_notMem U hc
  have hcb : ∀ U' : Ult B, bbody omega (relName e ρ) (std e) r d f ∈ U'.carrier →
      SepBody' (qmem U') (qcls U' omega) (qcls U' (relName e ρ)) (qcls U' (std e))
        (qcls U' r) (qcls U' d) (qcls U' f) := fun U' h => (bbody_mem_iff U' _ _ _ _ _ _).1 h
  generalize bbody omega (relName e ρ) (std e) r d f = c at hcb ⊢
  have hmem : ∀ (U' : Ult B) (i : ι), qmem U' (qcls U' (e i)) (qcls U' (std e)) := fun U' i => by
    show bmem (e i) (std e) ∈ U'.carrier
    rw [elt_bmem_std]
    exact U'.top_mem
  have hne : ∀ (U' : Ult B) (i j : ι), i ≠ j → ¬ qcls U' (e i) = qcls U' (e j) :=
    fun U' i j hij h => by
      have h1 := (qcls_eq U' _ _).1 h
      rw [hd i j hij] at h1
      exact BVS.Ult.bot_notMem U' h1
  have s3 : ∀ m, c ⊓ bmem (e m) d ≤ ⨆ n : ℕ, brel f (e m) (ofNat n) := by
    intro m
    have a1 : c ⊓ bmem (e m) d ≤ ⨆ y, bmem y omega ⊓ brel f (e m) y :=
      BVS.le_of_forall_ult fun U' h => by
        have hc' := hcb U' (U'.up h inf_le_left)
        have hm : qmem U' (qcls U' (e m)) (qcls U' d) := U'.up h inf_le_right
        obtain ⟨qy, ⟨hy1, hy2⟩, _⟩ := hc'.2.2.1.1.2 _ hm
        obtain ⟨y, rfl⟩ := qcls_surj U' qy
        have hy1' : bmem y omega ∈ U'.carrier := hy1
        exact U'.up (U'.inf_mem hy1' ((brel_mem_iff U' f _ _).2 hy2))
          (le_iSup (fun y => bmem y omega ⊓ brel f (e m) y) y)
    refine a1.trans (iSup_le fun y => ?_)
    have a2 : bmem y omega ⊓ brel f (e m) y ≤ (⨆ n : ℕ, beq y (ofNat n)) ⊓ brel f (e m) y :=
      le_inf (inf_le_left.trans (bmem_omega_le y)) inf_le_right
    rw [iSup_inf_eq] at a2
    exact a2.trans (iSup_le fun n => le_iSup_of_le n (brel_congr_right f (e m) y (ofNat n)))
  refine hNE c (fun i j => brel r (e i) (e j))
    (fun i n => bmem (e i) d ⊓ brel f (e i) (ofNat n)) ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    refine BVS.le_of_forall_ult fun U' h => ?_
    have hc' := hcb U' (U'.up h inf_le_left)
    have h1 := (brel_mem_iff U' r (e i) (e j)).1 (U'.up h (inf_le_right.trans inf_le_left))
    have h2 := (brel_mem_iff U' r (e j) (e i)).1 (U'.up h (inf_le_right.trans inf_le_right))
    exact (hne U' i j hij (hc'.1.1.2.2 _ _ (hmem U' i) (hmem U' j) h1 h2)).elim
  · intro i j k
    refine BVS.le_of_forall_ult fun U' h => ?_
    have hc' := hcb U' (U'.up h inf_le_left)
    have h1 := (brel_mem_iff U' r (e i) (e j)).1 (U'.up h (inf_le_right.trans inf_le_left))
    have h2 := (brel_mem_iff U' r (e j) (e k)).1 (U'.up h (inf_le_right.trans inf_le_right))
    exact (brel_mem_iff U' r (e i) (e k)).2
      (hc'.1.1.2.1 _ _ _ (hmem U' i) (hmem U' j) (hmem U' k) h1 h2)
  · intro i j
    refine BVS.le_of_forall_ult fun U' h => ?_
    have hc' := hcb U' (U'.up h inf_le_left)
    have hρ : ρ i j ∈ U'.carrier := U'.up h inf_le_right
    have h1 : Relates' (qmem U') (qcls U' (relName e ρ)) (qcls U' (e i)) (qcls U' (e j)) :=
      (relName_iff e ρ U' _ _).2 (U'.up hρ (relVal_at e ρ i j))
    exact (brel_mem_iff U' r (e i) (e j)).2 (hc'.2.1 _ _ (hmem U' i) (hmem U' j) h1)
  · intro i j n hij
    refine BVS.le_of_forall_ult fun U' h => ?_
    have hc' := hcb U' (U'.up h inf_le_left)
    have h1 := (brel_mem_iff U' f (e i) (ofNat n)).1
      (U'.up h (inf_le_right.trans (inf_le_left.trans inf_le_right)))
    have h2 := (brel_mem_iff U' f (e j) (ofNat n)).1
      (U'.up h (inf_le_right.trans (inf_le_right.trans inf_le_right)))
    exact (hne U' i j hij (hc'.2.2.1.2 _ _ _ h1 h2)).elim
  · intro i j k hij hjk
    show c ⊓ (brel r (e i) (e j) ⊓ brel r (e j) (e k)) ≤
      ⨆ m : {m // m ≠ i ∧ m ≠ k}, ⨆ n : ℕ, (bmem (e m.1) d ⊓ brel f (e m.1) (ofNat n)) ⊓
        (brel r (e i) (e m.1) ⊓ brel r (e m.1) (e k))
    have s1 : c ⊓ (brel r (e i) (e j) ⊓ brel r (e j) (e k)) ≤
        ⨆ z, (c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
          ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ)) :=
      BVS.le_of_forall_ult fun U' h => by
        have hcU := U'.up h inf_le_left
        have hc' := hcb U' hcU
        have h1 := (brel_mem_iff U' r (e i) (e j)).1 (U'.up h (inf_le_right.trans inf_le_left))
        have h2 := (brel_mem_iff U' r (e j) (e k)).1 (U'.up h (inf_le_right.trans inf_le_right))
        obtain ⟨qz, hz1, hz2, ⟨hz3, hz4⟩, hz5, hz6⟩ := hc'.2.2.2.2.2.2.2 _ _ (hmem U' i)
          (hmem U' k) ⟨_, hmem U' j, ⟨h1, hne U' i j hij⟩, h2, hne U' j k hjk⟩
        obtain ⟨z, rfl⟩ := qcls_surj U' qz
        have hz1' : bmem z (std e) ∈ U'.carrier := hz1
        have hz2' : bmem z d ∈ U'.carrier := hz2
        have hz4' : (beq (e i) z)ᶜ ∈ U'.carrier :=
          (U'.compl_mem_iff _).2 (fun hh => hz4 ((qcls_eq U' _ _).2 hh))
        have hz6' : (beq z (e k))ᶜ ∈ U'.carrier :=
          (U'.compl_mem_iff _).2 (fun hh => hz6 ((qcls_eq U' _ _).2 hh))
        exact U'.up (U'.inf_mem (U'.inf_mem hcU (U'.inf_mem hz1' hz2'))
          (U'.inf_mem (U'.inf_mem ((brel_mem_iff U' r _ _).2 hz3) hz4')
            (U'.inf_mem ((brel_mem_iff U' r _ _).2 hz5) hz6')))
          (le_iSup (fun z => (c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
            ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ))) z)
    refine s1.trans (iSup_le fun z => ?_)
    have hw : (c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
          ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ)) ≤
        ⨆ m, ((c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
          ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ))) ⊓
            beq z (e m) := by
      have h0 : (c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
          ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ)) ≤
          ((c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
          ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ))) ⊓
            (⨆ m, beq z (e m)) := by
        exact le_inf le_rfl (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans
          (le_of_eq (bmem_std e z)))))
      rw [inf_iSup_eq] at h0
      exact h0
    refine hw.trans (iSup_le fun m => ?_)
    by_cases hmi : m = i
    · have hb : beq z (e m) ≤ beq z (e i) := by rw [hmi]
      exact ((le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
        (inf_le_right.trans (hb.trans (beq_symm_le _ _)))).trans
        (le_of_eq compl_inf_eq_bot)).trans bot_le
    · by_cases hmk : m = k
      · have hb : beq z (e m) ≤ beq z (e k) := by rw [hmk]
        exact ((le_inf (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
          (inf_le_right.trans hb)).trans (le_of_eq compl_inf_eq_bot)).trans bot_le
      · refine le_trans ?_ (le_iSup (fun m : {m // m ≠ i ∧ m ≠ k} => ⨆ n : ℕ,
          (bmem (e m.1) d ⊓ brel f (e m.1) (ofNat n)) ⊓
            (brel r (e i) (e m.1) ⊓ brel r (e m.1) (e k))) ⟨m, hmi, hmk⟩)
        show ((c ⊓ (bmem z (std e) ⊓ bmem z d)) ⊓
          ((brel r (e i) z ⊓ (beq (e i) z)ᶜ) ⊓ (brel r z (e k) ⊓ (beq z (e k))ᶜ))) ⊓
            beq z (e m) ≤ ⨆ n : ℕ, (bmem (e m) d ⊓ brel f (e m) (ofNat n)) ⊓
              (brel r (e i) (e m) ⊓ brel r (e m) (e k))
        exact aux_between _ c (bmem z d) (brel r (e i) z) (brel r z (e k)) (beq z (e m))
          (brel r (e i) (e m)) (brel r (e m) (e k)) (bmem (e m) d)
          (fun n => brel f (e m) (ofNat n))
          (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_right.trans inf_le_right))
          (inf_le_right.trans (inf_le_left.trans inf_le_left))
          (inf_le_right.trans (inf_le_right.trans inf_le_left))
          (brel_congr_right r (e i) z (e m)) (brel_congr_left r z (e m) (e k))
          (bmem_left z (e m) d) (s3 m)

end BSet

section Forcing

variable {P : Type v} [Preorder P]

theorem mem_regular_iff (W : RO P) (p : P) :
    p ∈ (W : LowerSet P) ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ r ∈ (W : LowerSet P) := by
  have h : ((W : LowerSet P))ᶜᶜ = (W : LowerSet P) := W.2
  constructor
  · intro hp q hq
    exact ⟨q, le_rfl, (W : LowerSet P).lower hq hp⟩
  · intro hd
    rw [← h, lowerSet_mem_compl]
    intro q hq hqc
    obtain ⟨r, hr, hrW⟩ := hd q hq
    exact (lowerSet_mem_compl _ q).1 hqc r hr hrW

theorem roOf_le_iff (W : RO P) (p : P) : roOf p ≤ W ↔ p ∈ (W : LowerSet P) :=
  ⟨fun h => ls_le.1 (Heyting.Regular.coe_le_coe.2 h) (mem_roOf p), roOf_le W p⟩

theorem ro_le_iff (a b : RO P) :
    a ≤ b ↔ ∀ p, p ∈ (a : LowerSet P) → p ∈ (b : LowerSet P) :=
  ⟨fun h p hp => ls_le.1 (Heyting.Regular.coe_le_coe.2 h) hp,
   fun h => Heyting.Regular.coe_le_coe.1 (ls_le.2 fun p hp => h p hp)⟩

theorem mem_ro_compl (a : RO P) (p : P) :
    p ∈ ((aᶜ : RO P) : LowerSet P) ↔ ∀ q, q ≤ p → q ∉ (a : LowerSet P) := by
  rw [Heyting.Regular.coe_compl, lowerSet_mem_compl]

theorem mem_ro_inf (a b : RO P) (p : P) :
    p ∈ ((a ⊓ b : RO P) : LowerSet P) ↔ p ∈ (a : LowerSet P) ∧ p ∈ (b : LowerSet P) := by
  rw [Heyting.Regular.coe_inf, LowerSet.mem_inf_iff]

theorem mem_roOf_iff (p q : P) :
    q ∈ ((roOf p : RO P) : LowerSet P) ↔ ∀ r, r ≤ q → ∃ r', r' ≤ r ∧ r' ≤ p := by
  constructor
  · intro h r hr
    exact mem_roOf_imp p r (((roOf p : RO P) : LowerSet P).lower hr h)
  · intro h
    rw [mem_regular_iff]
    intro r hr
    obtain ⟨r', h1, h2⟩ := h r hr
    exact ⟨r', h1, (roOf_le_iff _ _).1 (roOf_mono h2)⟩

theorem mem_ro_iSup.{w} {ι : Sort w} (a : ι → RO P) (p : P) :
    p ∈ ((⨆ i, a i : RO P) : LowerSet P) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, r ∈ (a i : LowerSet P) := by
  constructor
  · intro hp q hq
    by_contra hcon
    have hcon' : ∀ r, r ≤ q → ∀ i, r ∉ (a i : LowerSet P) :=
      fun r hr i hi => hcon ⟨r, hr, i, hi⟩
    have h1 : (⨆ i, a i) ≤ (roOf q)ᶜ := iSup_le fun i => by
      rw [ro_le_iff]
      intro x hx
      rw [mem_ro_compl]
      intro y hy hyq
      obtain ⟨r, hr1, hr2⟩ := mem_roOf_imp q y hyq
      exact hcon' r hr2 i ((a i : LowerSet P).lower (le_trans hr1 hy) hx)
    have h2 : q ∈ (((roOf q)ᶜ : RO P) : LowerSet P) :=
      (ro_le_iff _ _).1 h1 q (((⨆ i, a i : RO P) : LowerSet P).lower hq hp)
    exact (mem_ro_compl _ _).1 h2 q le_rfl (mem_roOf q)
  · intro hd
    rw [mem_regular_iff]
    intro q hq
    obtain ⟨r, hr, i, hi⟩ := hd q hq
    exact ⟨r, hr, (ro_le_iff _ _).1 (le_iSup a i) r hi⟩

theorem ro_decide.{w} {ι : Sort w} (a : ι → RO P) (p : P) (h : roOf p ≤ ⨆ i, a i) :
    ∃ q, q ≤ p ∧ ∃ i, roOf q ≤ a i := by
  obtain ⟨r, hr, i, hi⟩ := (mem_ro_iSup a p).1 ((roOf_le_iff _ _).1 h) p le_rfl
  exact ⟨r, hr, i, roOf_le _ r hi⟩

theorem roOf_le_of_dense (a : RO P) (p : P)
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ roOf r ≤ a) : roOf p ≤ a := by
  refine roOf_le a p ((mem_regular_iff a p).2 fun q hq => ?_)
  obtain ⟨r, hr, hra⟩ := h q hq
  exact ⟨r, hr, (roOf_le_iff a r).1 hra⟩

theorem ro_le_of_forall (a b : RO P) (h : ∀ p, roOf p ≤ a → roOf p ≤ b) : a ≤ b :=
  (ro_le_iff a b).2 fun p hp => (roOf_le_iff b p).1 (h p (roOf_le a p hp))

theorem roOf_inf_le (a : RO P) (p q : P) (h : ∀ r, r ≤ p → r ≤ q → roOf r ≤ a) :
    roOf p ⊓ roOf q ≤ a := by
  rw [ro_le_iff]
  intro x hx
  rw [mem_ro_inf] at hx
  rw [mem_regular_iff]
  intro y hy
  obtain ⟨r1, h1, h2⟩ := mem_roOf_imp p y (((roOf p : RO P) : LowerSet P).lower hy hx.1)
  obtain ⟨r2, h3, h4⟩ := mem_roOf_imp q r1
    (((roOf q : RO P) : LowerSet P).lower (le_trans h1 hy) hx.2)
  exact ⟨r2, le_trans h3 h1, (roOf_le_iff a r2).1 (h r2 (le_trans h3 h2) h4)⟩

theorem ro_ne_bot_iff (a : RO P) : a ≠ ⊥ ↔ ∃ p, roOf p ≤ a := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_mem_of_ne_bot a h
    exact ⟨p, roOf_le a p hp⟩
  · rintro ⟨p, hp⟩ h
    rw [h] at hp
    exact roOf_ne_bot p (le_bot_iff.1 hp)

noncomputable def bval (R : P → Prop) : RO P := ⨆ p : {p // R p}, roOf p.1

theorem roOf_le_bval (R : P → Prop) {p : P} (h : R p) : roOf p ≤ bval R :=
  le_iSup (fun p : {p // R p} => roOf p.1) ⟨p, h⟩

theorem roOf_le_bval_iff (R : P → Prop) (hR : ∀ p q, q ≤ p → R p → R q) (p : P) :
    roOf p ≤ bval R ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ R r := by
  rw [roOf_le_iff]
  unfold bval
  rw [mem_ro_iSup]
  constructor
  · intro h q hq
    obtain ⟨r, hr, ⟨s, hs⟩, hrs⟩ := h q hq
    obtain ⟨r', h1, h2⟩ := mem_roOf_imp s r hrs
    exact ⟨r', le_trans h1 hr, hR s r' h2 hs⟩
  · intro h q hq
    obtain ⟨r, hr, hRr⟩ := h q hq
    exact ⟨r, hr, ⟨r, hRr⟩, mem_roOf r⟩

theorem bval_le (R : P → Prop) (a : RO P) (h : ∀ p, R p → roOf p ≤ a) : bval R ≤ a :=
  iSup_le fun p => h p.1 p.2

theorem bval_inf_le (R S : P → Prop) (hR : ∀ p q, q ≤ p → R p → R q)
    (hS : ∀ p q, q ≤ p → S p → S q) (a : RO P) (h : ∀ p, R p → S p → roOf p ≤ a) :
    bval R ⊓ bval S ≤ a := by
  refine ro_le_of_forall _ _ fun p hp => roOf_le_of_dense a p fun q hq => ?_
  have hqR : roOf q ≤ bval R := (roOf_mono hq).trans (hp.trans inf_le_left)
  have hqS : roOf q ≤ bval S := (roOf_mono hq).trans (hp.trans inf_le_right)
  obtain ⟨r1, h1, hR1⟩ := (roOf_le_bval_iff R hR q).1 hqR q le_rfl
  obtain ⟨r2, h2, hS2⟩ := (roOf_le_bval_iff S hS r1).1 ((roOf_mono h1).trans hqS) r1 le_rfl
  exact ⟨r2, le_trans h2 h1, h r2 (hR r1 r2 h2 hR1) hS2⟩

theorem bval_eq_top (R : P → Prop) (h : ∀ p, ∃ q, q ≤ p ∧ R q) : bval R = ⊤ := by
  rw [eq_top_iff]
  refine ro_le_of_forall _ _ fun p _ => roOf_le_of_dense _ p fun q _ => ?_
  obtain ⟨r, hr, hRr⟩ := h q
  exact ⟨r, hr, roOf_le_bval R hRr⟩

end Forcing

def BooleanHole : Prop :=
  ∃ (B : Type) (_ : CompleteBooleanAlgebra B), (⊤ : B) ≠ ⊥ ∧ CCC B ∧
    (∃ b : T2 → ℕ → B, ∀ i j, i ≠ j → (⨅ n, (b i n ⇨ b j n) ⊓ (b j n ⇨ b i n)) = ⊥) ∧
    ∃ ρ : T2 → T2 → B, (∀ i, ρ i i = ⊤) ∧ (∀ i j k, ρ i j ⊓ ρ j k ≤ ρ i k) ∧
      (∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥) ∧
      (∀ k : T2, ∃ (lam : {j // j < k} → {j // j < k} → B) (S : Set {j // j < k}),
        S.Countable ∧ (∀ i, lam i i = ⊤) ∧ (∀ i j l, lam i j ⊓ lam j l ≤ lam i l) ∧
        (∀ i j, i ≠ j → lam i j ⊓ lam j i = ⊥) ∧ (∀ i j, lam i j ⊔ lam j i = ⊤) ∧
        (∀ i j, ρ i.1 j.1 ≤ lam i j) ∧ ({j // j < k} → Nonempty S) ∧
        (∀ l x, BSet.strictOf lam l x ≤ ⨆ c : S, BSet.strictOf lam l c.1) ∧
        (∀ x h, BSet.strictOf lam x h ≤ ⨆ c : S, BSet.strictOf lam c.1 h) ∧
        (∀ l x h, BSet.strictOf lam l x ⊓ BSet.strictOf lam x h ≤
          ⨆ c : S, BSet.strictOf lam l c.1 ⊓ BSet.strictOf lam c.1 h)) ∧
      ∀ (c : B) (σ : T2 → T2 → B) (φ : T2 → ℕ → B),
        (∀ i j, i ≠ j → c ⊓ (σ i j ⊓ σ j i) ≤ ⊥) →
        (∀ i j k, c ⊓ (σ i j ⊓ σ j k) ≤ σ i k) →
        (∀ i j, c ⊓ ρ i j ≤ σ i j) →
        (∀ i j n, i ≠ j → c ⊓ (φ i n ⊓ φ j n) ≤ ⊥) →
        (∀ i j k, i ≠ j → j ≠ k → c ⊓ (σ i j ⊓ σ j k) ≤
          ⨆ m : {m // m ≠ i ∧ m ≠ k}, ⨆ n : ℕ, φ m.1 n ⊓ (σ i m.1 ⊓ σ m.1 k)) → c = ⊥

structure Forcing (P : Type) [Preorder P] where
  bit : P → T2 → ℕ → Bool → Prop
  rel : P → T2 → T2 → Prop
  lin : (k : T2) → P → {j // j < k} → {j // j < k} → Prop
  dns : (k : T2) → Set {j // j < k}
  nonempty : Nonempty P
  ccc : ∀ (ι : Type) (p : ι → P), (∀ i j, i ≠ j → ¬ ∃ r, r ≤ p i ∧ r ≤ p j) → Countable ι
  bit_mono : ∀ p q i n v, q ≤ p → bit p i n v → bit q i n v
  bit_cons : ∀ p i n, bit p i n true → bit p i n false → False
  bit_diff : ∀ p i j, i ≠ j → ∃ q, q ≤ p ∧ ∃ n,
    (bit q i n true ∧ bit q j n false) ∨ (bit q i n false ∧ bit q j n true)
  rel_mono : ∀ p q i j, q ≤ p → rel p i j → rel q i j
  rel_refl : ∀ p i, ∃ q, q ≤ p ∧ rel q i i
  rel_trans : ∀ p i j k, rel p i j → rel p j k → rel p i k
  rel_antisymm : ∀ p i j, rel p i j → rel p j i → i = j
  lin_mono : ∀ k p q i j, q ≤ p → lin k p i j → lin k q i j
  lin_refl : ∀ k p i, ∃ q, q ≤ p ∧ lin k q i i
  lin_trans : ∀ k p i j l, lin k p i j → lin k p j l → lin k p i l
  lin_antisymm : ∀ k p i j, lin k p i j → lin k p j i → i = j
  lin_total : ∀ k p i j, ∃ q, q ≤ p ∧ (lin k q i j ∨ lin k q j i)
  lin_ext : ∀ k p (i j : {j // j < k}), rel p i.1 j.1 → ∃ q, q ≤ p ∧ lin k q i j
  dns_countable : ∀ k, (dns k).Countable
  dns_nonempty : ∀ k, {j // j < k} → Nonempty (dns k)
  dns_right : ∀ k p l x, l ≠ x → lin k p l x → ∃ q, q ≤ p ∧ ∃ c ∈ dns k, c ≠ l ∧ lin k q l c
  dns_left : ∀ k p x u, x ≠ u → lin k p x u → ∃ q, q ≤ p ∧ ∃ c ∈ dns k, c ≠ u ∧ lin k q c u
  dns_mid : ∀ k p l x u, l ≠ x → x ≠ u → lin k p l x → lin k p x u →
    ∃ q, q ≤ p ∧ ∃ c ∈ dns k, c ≠ l ∧ c ≠ u ∧ lin k q l c ∧ lin k q c u
  no_ext : ∀ (p₀ : P) (sg : P → T2 → T2 → Prop) (ph : P → T2 → ℕ → Prop),
    (∀ p q i j, q ≤ p → sg p i j → sg q i j) → (∀ p q i n, q ≤ p → ph p i n → ph q i n) →
    (∀ p, p ≤ p₀ → ∀ i j, i ≠ j → sg p i j → sg p j i → False) →
    (∀ p, p ≤ p₀ → ∀ i j k, sg p i j → sg p j k → sg p i k) →
    (∀ p, p ≤ p₀ → ∀ i j, rel p i j → sg p i j) →
    (∀ p, p ≤ p₀ → ∀ i j n, i ≠ j → ph p i n → ph p j n → False) →
    (∀ p, p ≤ p₀ → ∀ i j k, i ≠ j → j ≠ k → sg p i j → sg p j k →
      ∃ q, q ≤ p ∧ ∃ m n, m ≠ i ∧ m ≠ k ∧ ph q m n ∧ sg q i m ∧ sg q m k) → False

theorem boolean_of_forcing {P : Type} [Preorder P] (F : Forcing P) : BooleanHole := by
  classical
  have hrm : ∀ i j, ∀ p q : P, q ≤ p → F.rel p i j → F.rel q i j :=
    fun i j p q hq h => F.rel_mono p q i j hq h
  have hlm : ∀ k i j, ∀ p q : P, q ≤ p → F.lin k p i j → F.lin k q i j :=
    fun k i j p q hq h => F.lin_mono k p q i j hq h
  have hlanti : ∀ k (i j : {j // j < k}), i ≠ j →
      bval (fun p => F.lin k p i j) ⊓ bval (fun p => F.lin k p j i) = ⊥ := fun k i j hij =>
    le_bot_iff.1 (bval_inf_le _ _ (hlm k i j) (hlm k j i) ⊥
      (fun p h1 h2 => (hij (F.lin_antisymm k p i j h1 h2)).elim))
  refine ⟨RO P, inferInstance, ?_, ccc_RO F.ccc,
    ⟨fun i n => bval (fun p => F.bit p i n true), ?_⟩,
    fun i j => bval (fun p => F.rel p i j), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p⟩ := F.nonempty
    intro h
    have h1 : roOf p ≤ (⊤ : RO P) := le_top
    rw [h] at h1
    exact roOf_ne_bot p (le_bot_iff.1 h1)
  · intro i j hij
    by_contra hne
    obtain ⟨p, hp⟩ := (ro_ne_bot_iff _).1 hne
    obtain ⟨q, hq, n, hcase⟩ := F.bit_diff p i j hij
    have hW := (roOf_mono hq).trans hp
    have h1 : roOf q ≤ (bval (fun p => F.bit p i n true) ⇨ bval (fun p => F.bit p j n true)) :=
      (hW.trans (iInf_le _ n)).trans inf_le_left
    have h2 : roOf q ≤ (bval (fun p => F.bit p j n true) ⇨ bval (fun p => F.bit p i n true)) :=
      (hW.trans (iInf_le _ n)).trans inf_le_right
    rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have h3 : roOf q ≤ bval (fun p => F.bit p j n true) :=
        (le_inf le_rfl (roOf_le_bval (fun p => F.bit p i n true) hi)).trans (le_himp_iff.1 h1)
      obtain ⟨r, hr, hrj⟩ := (roOf_le_bval_iff (fun p => F.bit p j n true)
        (fun p q hqp h => F.bit_mono p q j n true hqp h) q).1 h3 q le_rfl
      exact F.bit_cons r j n hrj (F.bit_mono q r j n false hr hj)
    · have h3 : roOf q ≤ bval (fun p => F.bit p i n true) :=
        (le_inf le_rfl (roOf_le_bval (fun p => F.bit p j n true) hj)).trans (le_himp_iff.1 h2)
      obtain ⟨r, hr, hri⟩ := (roOf_le_bval_iff (fun p => F.bit p i n true)
        (fun p q hqp h => F.bit_mono p q i n true hqp h) q).1 h3 q le_rfl
      exact F.bit_cons r i n hri (F.bit_mono q r i n false hr hi)
  · intro i
    exact bval_eq_top (fun p => F.rel p i i) (fun p => F.rel_refl p i)
  · intro i j k
    exact bval_inf_le _ _ (hrm i j) (hrm j k) _
      (fun p h1 h2 => roOf_le_bval (fun p => F.rel p i k) (F.rel_trans p i j k h1 h2))
  · intro i j hij
    exact le_bot_iff.1 (bval_inf_le _ _ (hrm i j) (hrm j i) ⊥
      (fun p h1 h2 => (hij (F.rel_antisymm p i j h1 h2)).elim))
  · intro k
    refine ⟨fun i j => bval (fun p => F.lin k p i j), F.dns k, F.dns_countable k, ?_, ?_,
      hlanti k, ?_, ?_, F.dns_nonempty k, ?_, ?_, ?_⟩
    · intro i
      exact bval_eq_top (fun p => F.lin k p i i) (fun p => F.lin_refl k p i)
    · intro i j l
      exact bval_inf_le _ _ (hlm k i j) (hlm k j l) _
        (fun p h1 h2 => roOf_le_bval (fun p => F.lin k p i l) (F.lin_trans k p i j l h1 h2))
    · intro i j
      rw [eq_top_iff]
      refine ro_le_of_forall _ _ fun p _ => roOf_le_of_dense _ p fun q _ => ?_
      obtain ⟨r, hr, h | h⟩ := F.lin_total k q i j
      · exact ⟨r, hr, (roOf_le_bval (fun p => F.lin k p i j) h).trans le_sup_left⟩
      · exact ⟨r, hr, (roOf_le_bval (fun p => F.lin k p j i) h).trans le_sup_right⟩
    · intro i j
      refine bval_le _ _ fun p h => roOf_le_of_dense _ p fun q hq => ?_
      obtain ⟨r, hr, hl⟩ := F.lin_ext k q i j (F.rel_mono p q i.1 j.1 hq h)
      exact ⟨r, hr, roOf_le_bval (fun p => F.lin k p i j) hl⟩
    · intro l x
      by_cases hlx : l = x
      · subst hlx
        exact (le_of_eq (BSet.strictOf_self _ l)).trans bot_le
      · refine (BSet.strictOf_le _ l x).trans (bval_le _ _ fun p hp =>
          roOf_le_of_dense _ p fun q hq => ?_)
        obtain ⟨r, hr, c, hc, hcl, hlc⟩ := F.dns_right k q l x hlx (hlm k l x p q hq hp)
        exact ⟨r, hr, ((roOf_le_bval (fun p => F.lin k p l c) hlc).trans
          (BSet.le_strictOf (fun i j => bval (fun p => F.lin k p i j)) (hlanti k)
            (Ne.symm hcl))).trans
          (le_iSup (fun c : F.dns k =>
            BSet.strictOf (fun i j => bval (fun p => F.lin k p i j)) l c.1) ⟨c, hc⟩)⟩
    · intro x u
      by_cases hxu : x = u
      · subst hxu
        exact (le_of_eq (BSet.strictOf_self _ x)).trans bot_le
      · refine (BSet.strictOf_le _ x u).trans (bval_le _ _ fun p hp =>
          roOf_le_of_dense _ p fun q hq => ?_)
        obtain ⟨r, hr, c, hc, hcu, hl⟩ := F.dns_left k q x u hxu (hlm k x u p q hq hp)
        exact ⟨r, hr, ((roOf_le_bval (fun p => F.lin k p c u) hl).trans
          (BSet.le_strictOf (fun i j => bval (fun p => F.lin k p i j)) (hlanti k) hcu)).trans
          (le_iSup (fun c : F.dns k =>
            BSet.strictOf (fun i j => bval (fun p => F.lin k p i j)) c.1 u) ⟨c, hc⟩)⟩
    · intro l x u
      by_cases hlx : l = x
      · subst hlx
        exact (inf_le_left.trans (le_of_eq (BSet.strictOf_self _ l))).trans bot_le
      · by_cases hxu : x = u
        · subst hxu
          exact (inf_le_right.trans (le_of_eq (BSet.strictOf_self _ x))).trans bot_le
        · refine (inf_le_inf (BSet.strictOf_le _ l x) (BSet.strictOf_le _ x u)).trans
            (bval_inf_le _ _ (hlm k l x) (hlm k x u) _ fun p h1 h2 =>
              roOf_le_of_dense _ p fun q hq => ?_)
          obtain ⟨r, hr, c, hc, hcl, hcu, h3, h4⟩ := F.dns_mid k q l x u hlx hxu
            (hlm k l x p q hq h1) (hlm k x u p q hq h2)
          exact ⟨r, hr, (le_inf
            ((roOf_le_bval (fun p => F.lin k p l c) h3).trans
              (BSet.le_strictOf (fun i j => bval (fun p => F.lin k p i j)) (hlanti k)
                (Ne.symm hcl)))
            ((roOf_le_bval (fun p => F.lin k p c u) h4).trans
              (BSet.le_strictOf (fun i j => bval (fun p => F.lin k p i j)) (hlanti k)
                hcu))).trans
            (le_iSup (fun c : F.dns k =>
              BSet.strictOf (fun i j => bval (fun p => F.lin k p i j)) l c.1 ⊓
                BSet.strictOf (fun i j => bval (fun p => F.lin k p i j)) c.1 u) ⟨c, hc⟩)⟩
  · intro c σ φ A1 A2 A3 A4 A5
    by_contra hc
    obtain ⟨p₀, hp₀⟩ := (ro_ne_bot_iff c).1 hc
    refine F.no_ext p₀ (fun p i j => roOf p ≤ σ i j) (fun p i n => roOf p ≤ φ i n)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p q i j hq h
      exact (roOf_mono hq).trans h
    · intro p q i n hq h
      exact (roOf_mono hq).trans h
    · intro p hp i j hij h1 h2
      exact roOf_ne_bot p (le_bot_iff.1
        ((le_inf ((roOf_mono hp).trans hp₀) (le_inf h1 h2)).trans (A1 i j hij)))
    · intro p hp i j k h1 h2
      exact (le_inf ((roOf_mono hp).trans hp₀) (le_inf h1 h2)).trans (A2 i j k)
    · intro p hp i j h
      exact (le_inf ((roOf_mono hp).trans hp₀)
        (roOf_le_bval (fun p => F.rel p i j) h)).trans (A3 i j)
    · intro p hp i j n hij h1 h2
      exact roOf_ne_bot p (le_bot_iff.1
        ((le_inf ((roOf_mono hp).trans hp₀) (le_inf h1 h2)).trans (A4 i j n hij)))
    · intro p hp i j k hij hjk h1 h2
      have h3 := (le_inf ((roOf_mono hp).trans hp₀) (le_inf h1 h2)).trans (A5 i j k hij hjk)
      obtain ⟨q, hq, m, hm⟩ := ro_decide _ p h3
      obtain ⟨q', hq', n, hn⟩ := ro_decide _ q hm
      exact ⟨q', le_trans hq' hq, m.1, n, m.2.1, m.2.2, hn.trans inf_le_left,
        hn.trans (inf_le_right.trans inf_le_left), hn.trans (inf_le_right.trans inf_le_right)⟩

section Delta

theorem disjoint_subfamily {X : Type} [DecidableEq X] (ι : Type) (s : ι → Finset X)
    (hι : ¬ Countable ι) (hpt : ∀ x, {i | x ∈ s i}.Countable) :
    ∃ J : Set ι, ¬ J.Countable ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s i ∩ s j = ∅ := by
  have hz : ∀ c ⊆ {M : Set ι | ∀ i ∈ M, ∀ j ∈ M, i ≠ j → s i ∩ s j = ∅},
      IsChain (· ⊆ ·) c →
      ∃ ub ∈ {M : Set ι | ∀ i ∈ M, ∀ j ∈ M, i ≠ j → s i ∩ s j = ∅}, ∀ t ∈ c, t ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro i hi j hj hij
    obtain ⟨A, hA, hiA⟩ := hi
    obtain ⟨B, hB, hjB⟩ := hj
    rcases hchain.total hA hB with h | h
    · exact hc hB i (h hiA) j hjB hij
    · exact hc hA i hiA j (h hjB) hij
  obtain ⟨M, hM⟩ := zorn_subset _ hz
  have hMS : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → s i ∩ s j = ∅ := hM.prop
  refine ⟨M, ?_, hMS⟩
  intro hMc
  have hU : (⋃ i ∈ M, {j | ∃ x ∈ s i, x ∈ s j}).Countable :=
    Set.Countable.biUnion hMc (fun i _ =>
      (Set.Countable.biUnion (Finset.countable_toSet (s i)) (fun x _ => hpt x)).mono
        (fun j hj => by
          obtain ⟨x, hx, hxj⟩ := hj
          exact Set.mem_biUnion (Finset.mem_coe.2 hx) hxj))
  have hex : ∃ i₀, i₀ ∉ M ∧ ∀ i ∈ M, ∀ x ∈ s i, x ∉ s i₀ := by
    by_contra hcon
    apply hι
    have hcov : (Set.univ : Set ι) ⊆ M ∪ ⋃ i ∈ M, {j | ∃ x ∈ s i, x ∈ s j} := by
      intro j _
      by_cases hj : j ∈ M
      · exact Or.inl hj
      · right
        by_contra hj2
        exact hcon ⟨j, hj, fun i hi x hx hxj => hj2 (Set.mem_biUnion hi ⟨x, hx, hxj⟩)⟩
    exact Set.countable_univ_iff.1 ((hMc.union hU).mono hcov)
  obtain ⟨i₀, hi₀, hdisj⟩ := hex
  have key : ∀ j ∈ M, s i₀ ∩ s j = ∅ := by
    intro j hj
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact hdisj j hj x (Finset.mem_inter.1 hx).2 (Finset.mem_inter.1 hx).1
  have hins : insert i₀ M ∈ {M : Set ι | ∀ i ∈ M, ∀ j ∈ M, i ≠ j → s i ∩ s j = ∅} := by
    intro i hi j hj hij
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact (hij (hi.trans hj.symm)).elim
      · rw [hi]
        exact key j hj
    · rcases hj with hj | hj
      · rw [hj, Finset.inter_comm]
        exact key i hi
      · exact hMS i hi j hj hij
  have heq := hM.eq_of_subset hins (Set.subset_insert i₀ M)
  have h2 : i₀ ∈ insert i₀ M := Set.mem_insert i₀ M
  rw [← heq] at h2
  exact hi₀ h2

theorem delta_aux {X : Type} [DecidableEq X] : ∀ n : ℕ, ∀ (ι : Type) (s : ι → Finset X),
    ¬ Countable ι → (∀ i, (s i).card ≤ n) →
    ∃ (J : Set ι) (R : Finset X), ¬ J.Countable ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s i ∩ s j = R := by
  intro n
  induction n with
  | zero =>
    intro ι s hι hcard
    refine ⟨Set.univ, ∅, fun h => hι (Set.countable_univ_iff.1 h), fun i _ j _ _ => ?_⟩
    have h0 : s i = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hcard i))
    rw [h0, Finset.empty_inter]
  | succ n ih =>
    intro ι s hι hcard
    by_cases hA : ∃ x, ¬ Countable {i // x ∈ s i}
    · obtain ⟨x, hx⟩ := hA
      obtain ⟨J', R', hJ', hR'⟩ := ih {i // x ∈ s i} (fun i => (s i.1).erase x) hx (fun i => by
        show ((s i.1).erase x).card ≤ n
        have h1 := Finset.card_erase_of_mem i.2
        have h2 := hcard i.1
        omega)
      refine ⟨Subtype.val '' J', insert x R', fun h => hJ'
        (Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn h), ?_⟩
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
      have h3 : (s i.1).erase x ∩ (s j.1).erase x = R' :=
        hR' i hi j hj (fun h => hij (congrArg Subtype.val h))
      rw [← h3]
      ext a
      by_cases hax : a = x
      · rw [hax]
        simp [i.2, j.2]
      · simp [hax]
    · have hA' : ∀ x, {i | x ∈ s i}.Countable := fun x => by
        by_contra hx
        exact hA ⟨x, fun hc => hx (Set.countable_coe_iff.1 hc)⟩
      obtain ⟨J, hJ, hdis⟩ := disjoint_subfamily ι s hι hA'
      exact ⟨J, ∅, hJ, hdis⟩

theorem delta_system {X : Type} [DecidableEq X] (ι : Type) (s : ι → Finset X)
    (hι : ¬ Countable ι) :
    ∃ (J : Set ι) (R : Finset X), ¬ J.Countable ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → s i ∩ s j = R := by
  have hn : ∃ n, ¬ Countable {i // (s i).card = n} := by
    by_contra hcon
    apply hι
    have hcon' : ∀ n, Countable {i // (s i).card = n} := fun n => by
      by_contra h
      exact hcon ⟨n, h⟩
    have hcov : (Set.univ : Set ι) ⊆ ⋃ n, {i | (s i).card = n} :=
      fun i _ => Set.mem_iUnion.2 ⟨_, rfl⟩
    exact Set.countable_univ_iff.1
      ((Set.countable_iUnion fun n => Set.countable_coe_iff.1 (hcon' n)).mono hcov)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨J', R, hJ', hR⟩ := delta_aux n {i // (s i).card = n} (fun i => s i.1) hn
    (fun i => le_of_eq i.2)
  refine ⟨Subtype.val '' J', R, fun h => hJ'
    (Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn h), ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
  exact hR i hi j hj (fun h => hij (congrArg Subtype.val h))

theorem ccc_of_delta {P : Type} [Preorder P] {X : Type} [DecidableEq X] (supp : P → Finset X)
    (hcompat : ∀ (ι : Type) (p : ι → P) (J : Set ι) (R : Finset X), ¬ J.Countable →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → supp (p i) ∩ supp (p j) = R) →
      ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∃ r, r ≤ p i ∧ r ≤ p j)
    (ι : Type) (p : ι → P) (hanti : ∀ i j, i ≠ j → ¬ ∃ r, r ≤ p i ∧ r ≤ p j) : Countable ι := by
  by_contra h
  obtain ⟨J, R, hJ, hR⟩ := delta_system ι (fun i => supp (p i)) h
  obtain ⟨i, hi, j, hj, hij, hr⟩ := hcompat ι p J R hJ hR
  exact hanti i j hij hr

end Delta

section Amalgam

theorem linear_extension_of_partial {X : Type} (t : X → X → Prop) (S : Set X)
    (l : X → X → Prop) (trefl : ∀ a, t a a) (ttrans : ∀ a b c, t a b → t b c → t a c)
    (tanti : ∀ a b, t a b → t b a → a = b)
    (ltrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, l a b → l b c → l a c)
    (lanti : ∀ a ∈ S, ∀ b ∈ S, l a b → l b a → a = b)
    (hext : ∀ a ∈ S, ∀ b ∈ S, t a b → l a b) :
    ∃ s : X → X → Prop, (∀ a, s a a) ∧ (∀ a b c, s a b → s b c → s a c) ∧
      (∀ a b, s a b → s b a → a = b) ∧ (∀ a b, s a b ∨ s b a) ∧ (∀ a b, t a b → s a b) ∧
      (∀ a ∈ S, ∀ b ∈ S, l a b → s a b) := by
  let r : X → X → Prop := fun a b => t a b ∨ ∃ c ∈ S, ∃ d ∈ S, t a c ∧ l c d ∧ t d b
  have rrefl : ∀ a, r a a := fun a => Or.inl (trefl a)
  have rtrans : ∀ a b e, r a b → r b e → r a e := by
    intro a b e hab hbe
    rcases hab with hab | ⟨c, hc, d, hd, hac, hcd, hdb⟩
    · rcases hbe with hbe | ⟨c', hc', d', hd', hbc', hcd', hde⟩
      · exact Or.inl (ttrans a b e hab hbe)
      · exact Or.inr ⟨c', hc', d', hd', ttrans a b c' hab hbc', hcd', hde⟩
    · rcases hbe with hbe | ⟨c', hc', d', hd', hbc', hcd', hde⟩
      · exact Or.inr ⟨c, hc, d, hd, hac, hcd, ttrans d b e hdb hbe⟩
      · have h1 : l d c' := hext d hd c' hc' (ttrans d b c' hdb hbc')
        have h2 : l c c' := ltrans c hc d hd c' hc' hcd h1
        exact Or.inr ⟨c, hc, d', hd', hac, ltrans c hc c' hc' d' hd' h2 hcd', hde⟩
  have ranti : ∀ a b, r a b → r b a → a = b := by
    intro a b hab hba
    rcases hab with hab | ⟨c, hc, d, hd, hac, hcd, hdb⟩
    · rcases hba with hba | ⟨c', hc', d', hd', hbc', hcd', hda⟩
      · exact tanti a b hab hba
      · have h1 : l d' c' := hext d' hd' c' hc' (ttrans d' a c' hda (ttrans a b c' hab hbc'))
        have h2 : c' = d' := lanti c' hc' d' hd' hcd' h1
        rw [← h2] at hda
        exact tanti a b hab (ttrans b c' a hbc' hda)
    · rcases hba with hba | ⟨c', hc', d', hd', hbc', hcd', hda⟩
      · have h1 : l d c := hext d hd c hc (ttrans d b c hdb (ttrans b a c hba hac))
        have h2 : c = d := lanti c hc d hd hcd h1
        rw [← h2] at hdb
        exact tanti a b (ttrans a c b hac hdb) hba
      · have h1 : l d c' := hext d hd c' hc' (ttrans d b c' hdb hbc')
        have h2 : l d' c := hext d' hd' c hc (ttrans d' a c hda hac)
        have h3 : l c c' := ltrans c hc d hd c' hc' hcd h1
        have h4 : l c' c := ltrans c' hc' d' hd' c hc hcd' h2
        have e1 : c = c' := lanti c hc c' hc' h3 h4
        have h5 : l d c := by
          rw [e1]
          exact h1
        have e2 : c = d := lanti c hc d hd hcd h5
        have h6 : l d' c' := by
          rw [← e1]
          exact h2
        have e3 : c' = d' := lanti c' hc' d' hd' hcd' h6
        rw [← e2] at hdb
        rw [← e3, ← e1] at hda
        rw [← e1] at hbc'
        exact tanti a b (ttrans a c b hac hdb) (ttrans b c a hbc' hda)
  haveI : IsPartialOrder X r := { refl := rrefl, trans := rtrans, antisymm := ranti }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  haveI := hs
  refine ⟨s, fun a => refl_of s a, fun a b c h1 h2 => trans_of s h1 h2,
    fun a b h1 h2 => antisymm_of s h1 h2, fun a b => total_of s a b,
    fun a b h => hrs a b (Or.inl h),
    fun a ha b hb h => hrs a b (Or.inr ⟨a, ha, b, hb, trefl a, h, trefl b⟩)⟩

theorem amalgam_linear {X : Type} (S2 : Set X) (l1 l2 : X → X → Prop)
    (t1 : ∀ a b c, l1 a b → l1 b c → l1 a c) (a1 : ∀ a b, l1 a b → l1 b a → a = b)
    (d2 : ∀ a b, l2 a b → a ∈ S2 ∧ b ∈ S2) (r2 : ∀ a ∈ S2, l2 a a)
    (t2 : ∀ a b c, l2 a b → l2 b c → l2 a c) (a2 : ∀ a b, l2 a b → l2 b a → a = b)
    (agree : ∀ a ∈ S2, ∀ b ∈ S2, l1 a b → l2 a b) :
    ∃ s : X → X → Prop, (∀ a, s a a) ∧ (∀ a b c, s a b → s b c → s a c) ∧
      (∀ a b, s a b → s b a → a = b) ∧ (∀ a b, s a b ∨ s b a) ∧ (∀ a b, l1 a b → s a b) ∧
      (∀ a b, l2 a b → s a b) := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ :=
    linear_extension_of_partial (fun a b => a = b ∨ l1 a b) S2 l2
      (fun a => Or.inl rfl)
      (by
        intro a b c hab hbc
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (t1 a b c hab hbc))
      (by
        intro a b hab hba
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact a1 a b hab hba)
      (fun a _ b _ c _ => t2 a b c) (fun a _ b _ => a2 a b)
      (by
        intro a ha b hb hab
        rcases hab with rfl | hab
        · exact r2 a ha
        · exact agree a ha b hb hab)
  exact ⟨s, h1, h2, h3, h4, fun a b h => h5 a b (Or.inr h),
    fun a b h => h6 a (d2 a b h).1 b (d2 a b h).2 h⟩

theorem forest_union {X : Type} (S1 S2 : Set X) (t1 t2 : X → X → Prop)
    (d1 : ∀ a b, t1 a b → a ∈ S1 ∧ b ∈ S1) (d2 : ∀ a b, t2 a b → a ∈ S2 ∧ b ∈ S2)
    (agree : ∀ a b, a ∈ S1 → a ∈ S2 → b ∈ S1 → b ∈ S2 → (t1 a b ↔ t2 a b))
    (down1 : ∀ a b, t1 a b → b ∈ S2 → a ∈ S2) (down2 : ∀ a b, t2 a b → b ∈ S1 → a ∈ S1)
    (tr1 : ∀ a b c, t1 a b → t1 b c → t1 a c) (tr2 : ∀ a b c, t2 a b → t2 b c → t2 a c)
    (ir1 : ∀ a, ¬ t1 a a) (ir2 : ∀ a, ¬ t2 a a)
    (f1 : ∀ a b c, t1 a c → t1 b c → a = b ∨ t1 a b ∨ t1 b a)
    (f2 : ∀ a b c, t2 a c → t2 b c → a = b ∨ t2 a b ∨ t2 b a) :
    (∀ a b c, (t1 a b ∨ t2 a b) → (t1 b c ∨ t2 b c) → (t1 a c ∨ t2 a c)) ∧
    (∀ a, ¬ (t1 a a ∨ t2 a a)) ∧
    (∀ a b c, (t1 a c ∨ t2 a c) → (t1 b c ∨ t2 b c) →
      a = b ∨ (t1 a b ∨ t2 a b) ∨ (t1 b a ∨ t2 b a)) ∧
    (∀ a b, a ∈ S1 → b ∈ S1 → (t1 a b ∨ t2 a b) → t1 a b) ∧
    (∀ a b, a ∈ S2 → b ∈ S2 → (t1 a b ∨ t2 a b) → t2 a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc
    rcases hab with hab | hab
    · rcases hbc with hbc | hbc
      · exact Or.inl (tr1 a b c hab hbc)
      · have hb1 := (d1 a b hab).2
        have hb2 := (d2 b c hbc).1
        have ha2 := down1 a b hab hb2
        exact Or.inr (tr2 a b c ((agree a b (d1 a b hab).1 ha2 hb1 hb2).1 hab) hbc)
    · rcases hbc with hbc | hbc
      · have hb2 := (d2 a b hab).2
        have hb1 := (d1 b c hbc).1
        have ha1 := down2 a b hab hb1
        exact Or.inl (tr1 a b c ((agree a b ha1 (d2 a b hab).1 hb1 hb2).2 hab) hbc)
      · exact Or.inr (tr2 a b c hab hbc)
  · intro a h
    rcases h with h | h
    · exact ir1 a h
    · exact ir2 a h
  · intro a b c hac hbc
    rcases hac with hac | hac
    · rcases hbc with hbc | hbc
      · rcases f1 a b c hac hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
      · have hc1 := (d1 a c hac).2
        have hc2 := (d2 b c hbc).2
        have ha2 := down1 a c hac hc2
        have hac2 := (agree a c (d1 a c hac).1 ha2 hc1 hc2).1 hac
        rcases f2 a b c hac2 hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
    · rcases hbc with hbc | hbc
      · have hc2 := (d2 a c hac).2
        have hc1 := (d1 b c hbc).2
        have hb2 := down1 b c hbc hc2
        have hbc2 := (agree b c (d1 b c hbc).1 hb2 hc1 hc2).1 hbc
        rcases f2 a b c hac hbc2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases f2 a b c hac hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
  · intro a b ha hb h
    rcases h with h | h
    · exact h
    · exact (agree a b ha (d2 a b h).1 hb (d2 a b h).2).2 h
  · intro a b ha hb h
    rcases h with h | h
    · exact (agree a b (d1 a b h).1 ha (d1 a b h).2 hb).1 h
    · exact h

end Amalgam

structure GuessFamily where
  a : T2 → Set T2
  countable : ∀ y, (a y).Countable
  below : ∀ y, ∀ x ∈ a y, x < y
  coherent : ∀ y, ∀ x ∈ a y, a x ⊆ a y
  guess : ∀ g : Finset T2 → ℕ → Finset T2, ∃ y, ∀ F : Finset T2,
    (↑F : Set T2) ⊆ a y → ∀ n, (↑(g F n) : Set T2) ⊆ a y

section Bounded

theorem T1_bdd (f : ℕ → T1) : ∃ b, ∀ n, f n < b := by
  by_contra hcon
  push_neg at hcon
  apply T1_not_countable
  have hc : ∀ n, {j : T1 | j ≤ f n}.Countable := by
    intro n
    obtain ⟨h, hh⟩ := T1_seg (f n)
    have hcnt : Countable {j // j < f n} := hh.countable
    have h1 : {j : T1 | j < f n}.Countable :=
      Set.countable_coe_iff.1 (show Countable {j // j < f n} from hcnt)
    refine (h1.insert (f n)).mono (fun j hj => ?_)
    have hj' : j ≤ f n := hj
    rcases lt_or_eq_of_le hj' with h2 | h2
    · exact Set.mem_insert_of_mem _ h2
    · rw [h2]
      exact Set.mem_insert _ _
  have hcov : (Set.univ : Set T1) ⊆ ⋃ n, {j : T1 | j ≤ f n} := by
    intro b _
    obtain ⟨n, hn⟩ := hcon b
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  exact Set.countable_univ_iff.1 ((Set.countable_iUnion hc).mono hcov)

theorem T2_bdd (Z : Set T2) (hZ : Cardinal.mk Z ≤ Cardinal.aleph 1) : ∃ b, ∀ z ∈ Z, z < b := by
  by_contra hcon
  push_neg at hcon
  choose pick hpZ hple using hcon
  have hfib : ∀ z : Z,
      Cardinal.mk ((fun b => (⟨pick b, hpZ b⟩ : Z)) ⁻¹' {z}) ≤ Cardinal.aleph 1 := by
    intro z
    have hsub : ((fun b => (⟨pick b, hpZ b⟩ : Z)) ⁻¹' {z}) ⊆ insert z.1 (Set.Iio z.1) := by
      intro b hb
      have hb' : (⟨pick b, hpZ b⟩ : Z) = z := hb
      have h1 : b ≤ z.1 := by
        rw [← hb']
        exact hple b
      rcases lt_or_eq_of_le h1 with h2 | h2
      · exact Set.mem_insert_of_mem _ h2
      · rw [h2]
        exact Set.mem_insert _ _
    have h3 : Cardinal.mk (Set.Iio z.1) ≤ Cardinal.aleph 1 := by
      have h1 : Cardinal.mk (Set.Iio z.1) < Cardinal.aleph 2 := Cardinal.mk_Iio_toType_ord_lt z.1
      have e : Cardinal.aleph.{0} 2 = Order.succ (Cardinal.aleph 1) := by
        rw [← Cardinal.aleph_succ, Ordinal.succ_one]
      exact Order.lt_succ_iff.1 (lt_of_lt_of_eq h1 e)
    refine le_trans (Cardinal.mk_le_mk_of_subset hsub) ?_
    refine le_trans Cardinal.mk_insert_le ?_
    exact le_trans (add_le_add h3 le_rfl)
      (le_of_eq (Cardinal.add_one_eq (Cardinal.aleph0_le_aleph 1)))
  have h1 : Cardinal.mk T2 ≤ Cardinal.mk Z * Cardinal.aleph 1 :=
    Cardinal.mk_le_mk_mul_of_mk_preimage_le _ hfib
  have h2 : Cardinal.mk Z * Cardinal.aleph 1 ≤ Cardinal.aleph 1 * Cardinal.aleph 1 :=
    mul_le_mul' hZ le_rfl
  rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)] at h2
  have h3 := h1.trans h2
  rw [Cardinal.mk_ord_toType] at h3
  exact absurd h3 (not_le.2 (Cardinal.aleph_lt_aleph.2 (by first | exact one_lt_two | norm_num)))

theorem T2_bdd_fun (f : T1 → T2) : ∃ b, ∀ ξ, f ξ < b := by
  have h1 : Cardinal.mk (Set.range f) ≤ Cardinal.aleph 1 := by
    have h2 : Cardinal.mk (Set.range f) ≤ Cardinal.mk T1 := Cardinal.mk_range_le
    rw [Cardinal.mk_ord_toType] at h2
    exact h2
  obtain ⟨b, hb⟩ := T2_bdd (Set.range f) h1
  exact ⟨b, fun ξ => hb (f ξ) ⟨ξ, rfl⟩⟩

end Bounded

section Closure

theorem T1_infinite : Infinite T1 := by
  by_contra h
  haveI : Finite T1 := not_infinite_iff_finite.1 h
  exact T1_not_countable inferInstance

theorem T2_enum (γ : T2) : ∃ e : T1 → T2, ∀ x, x < γ → ∃ ξ, e ξ = x := by
  classical
  obtain ⟨h, hh⟩ := T2_seg γ
  refine ⟨fun ξ => if hx : ∃ j : {j // j < γ}, h j = ξ then (Classical.choose hx).1 else γ,
    fun x hx => ⟨h ⟨x, hx⟩, ?_⟩⟩
  have hex : ∃ j : {j // j < γ}, h j = h ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
  show (if hx' : ∃ j : {j // j < γ}, h j = h ⟨x, hx⟩ then (Classical.choose hx').1 else γ) = x
  rw [dif_pos hex]
  have h1 : Classical.choose hex = ⟨x, hx⟩ := hh (Classical.choose_spec hex)
  rw [h1]

theorem T2_bdd_finset (F : Finset T2) : ∃ b, ∀ z ∈ F, z < b := by
  have h1 : Cardinal.mk (↑F : Set T2) ≤ Cardinal.aleph 1 :=
    Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_aleph 1)
  obtain ⟨b, hb⟩ := T2_bdd (↑F : Set T2) h1
  exact ⟨b, fun z hz => hb z (Finset.mem_coe.2 hz)⟩

theorem T2_next (g : Finset T2 → ℕ → Finset T2) (γ : T2) : ∃ γ', γ < γ' ∧
    ∀ F : Finset T2, (∀ x ∈ F, x < γ) → ∀ n, ∀ z ∈ g F n, z < γ' := by
  classical
  haveI := T1_infinite
  obtain ⟨e, he⟩ := T2_enum γ
  choose β hβ using fun (q : List T1 × ℕ) =>
    T2_bdd_finset (insert γ (g (q.1.map e).toFinset q.2))
  have hcard : Cardinal.mk (Set.range β) ≤ Cardinal.aleph 1 := by
    refine le_trans Cardinal.mk_range_le ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_list_eq_mk T1,
      Cardinal.mk_ord_toType, Cardinal.mk_nat, Cardinal.aleph_mul_aleph0]
  obtain ⟨b, hb⟩ := T2_bdd (Set.range β) hcard
  refine ⟨b, ?_, ?_⟩
  · exact lt_trans (hβ ([], 0) γ (Finset.mem_insert_self _ _)) (hb _ ⟨([], 0), rfl⟩)
  · intro F hF n z hz
    obtain ⟨ξ0⟩ := (inferInstance : Nonempty T1)
    have hex : ∀ x : T2, ∃ ξ : T1, x < γ → e ξ = x := by
      intro x
      by_cases hx : x < γ
      · obtain ⟨ξ, hξ⟩ := he x hx
        exact ⟨ξ, fun _ => hξ⟩
      · exact ⟨ξ0, fun h => (hx h).elim⟩
    choose c hc using hex
    have h1 : (F.toList.map c).map e = F.toList := by
      rw [List.map_map]
      have h2 : List.map (e ∘ c) F.toList = List.map id F.toList :=
        List.map_congr_left (fun x hx => hc x (hF x (Finset.mem_toList.1 hx)))
      rw [h2, List.map_id]
    have hL : ((F.toList.map c).map e).toFinset = F := by
      rw [h1, Finset.toList_toFinset]
    have h3 := hβ (F.toList.map c, n) z (Finset.mem_insert_of_mem (by
      rw [hL]
      exact hz))
    exact lt_trans h3 (hb _ ⟨(F.toList.map c, n), rfl⟩)

theorem T2_closed (g : Finset T2 → ℕ → Finset T2) (b0 : T2) : ∃ γ, b0 < γ ∧
    ∀ F : Finset T2, (∀ x ∈ F, x < γ) → ∀ n, ∀ z ∈ g F n, z < γ := by
  classical
  choose nx hnx1 hnx2 using T2_next g
  obtain ⟨s, hs0, hsS⟩ : ∃ s : ℕ → T2, s 0 = b0 ∧ ∀ n, s (n + 1) = nx (s n) :=
    ⟨fun n => Nat.rec b0 (fun _ y => nx y) n, rfl, fun n => rfl⟩
  have hs : ∀ n, s n < s (n + 1) := fun n => by
    rw [hsS n]
    exact hnx1 (s n)
  have hmono : ∀ m n, m ≤ n → s m ≤ s n := by
    intro m n h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hs _))
  have hbd : {b : T2 | ∀ n, s n < b}.Nonempty := by
    have h1 : Cardinal.mk (Set.range s) ≤ Cardinal.aleph 1 :=
      (Cardinal.mk_range_le.trans (le_of_eq Cardinal.mk_nat)).trans (Cardinal.aleph0_le_aleph 1)
    obtain ⟨b, hb⟩ := T2_bdd (Set.range s) h1
    exact ⟨b, fun n => hb _ ⟨n, rfl⟩⟩
  have hwf : WellFounded (fun a b : T2 => a < b) := wellFounded_lt
  have hγ1 : ∀ n, s n < hwf.min {b : T2 | ∀ n, s n < b} hbd := hwf.min_mem _ hbd
  have hγ2 : ∀ x, x < hwf.min {b : T2 | ∀ n, s n < b} hbd → ∃ n, x < s n := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hx' : x ∈ {b : T2 | ∀ n, s n < b} := fun n => lt_of_lt_of_le (hs n) (hcon (n + 1))
    exact hwf.not_lt_min _ hx' hx
  have hfin : ∀ F : Finset T2, (∀ x ∈ F, x < hwf.min {b : T2 | ∀ n, s n < b} hbd) →
      ∃ N, ∀ x ∈ F, x < s N := by
    intro F
    refine Finset.induction_on F (fun _ => ⟨0, fun x hx => by simp at hx⟩) ?_
    intro a F' _ ih hF'
    obtain ⟨N, hN⟩ := ih (fun x hx => hF' x (Finset.mem_insert_of_mem hx))
    obtain ⟨M, hM⟩ := hγ2 a (hF' a (Finset.mem_insert_self a F'))
    refine ⟨max N M, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact lt_of_lt_of_le hM (hmono _ _ (le_max_right N M))
    · exact lt_of_lt_of_le (hN x hx) (hmono _ _ (le_max_left N M))
  refine ⟨hwf.min {b : T2 | ∀ n, s n < b} hbd, ?_, ?_⟩
  · rw [← hs0]
    exact hγ1 0
  · intro F hF n z hz
    obtain ⟨N, hN⟩ := hfin F hF
    have h1 : z < nx (s N) := hnx2 (s N) F hN n z hz
    rw [← hsS N] at h1
    exact lt_trans h1 (hγ1 (N + 1))

end Closure

section ClosureOne

theorem T1_bdd_set (Z : Set T1) (hZ : Z.Countable) : ∃ b, ∀ z ∈ Z, z < b := by
  by_contra hcon
  push_neg at hcon
  apply T1_not_countable
  have hc : ∀ z : T1, {j : T1 | j ≤ z}.Countable := by
    intro z
    obtain ⟨h, hh⟩ := T1_seg z
    have hcnt : Countable {j // j < z} := hh.countable
    have h1 : {j : T1 | j < z}.Countable :=
      Set.countable_coe_iff.1 (show Countable {j // j < z} from hcnt)
    refine (h1.insert z).mono (fun j hj => ?_)
    have hj' : j ≤ z := hj
    rcases lt_or_eq_of_le hj' with h2 | h2
    · exact Set.mem_insert_of_mem _ h2
    · rw [h2]
      exact Set.mem_insert _ _
  have hcov : (Set.univ : Set T1) ⊆ ⋃ z ∈ Z, {j : T1 | j ≤ z} := by
    intro b _
    obtain ⟨z, hz, hbz⟩ := hcon b
    exact Set.mem_biUnion hz hbz
  exact Set.countable_univ_iff.1 ((hZ.biUnion (fun z _ => hc z)).mono hcov)

theorem T1_enum (ξ : T1) : ∃ e : ℕ → T1, ∀ x, x < ξ → ∃ n, e n = x := by
  classical
  obtain ⟨h, hh⟩ := T1_seg ξ
  refine ⟨fun n => if hx : ∃ j : {j // j < ξ}, h j = ⟨n⟩ then (Classical.choose hx).1 else ξ,
    fun x hx => ⟨(h ⟨x, hx⟩).down, ?_⟩⟩
  have hex : ∃ j : {j // j < ξ}, h j = ⟨(h ⟨x, hx⟩).down⟩ := ⟨⟨x, hx⟩, rfl⟩
  show (if hx' : ∃ j : {j // j < ξ}, h j = ⟨(h ⟨x, hx⟩).down⟩ then (Classical.choose hx').1
    else ξ) = x
  rw [dif_pos hex]
  have h1 : Classical.choose hex = ⟨x, hx⟩ := hh (Classical.choose_spec hex)
  rw [h1]

theorem T1_next (G : Finset T1 → ℕ → Finset T1) (ξ : T1) : ∃ ξ', ξ < ξ' ∧
    ∀ Φ : Finset T1, (∀ x ∈ Φ, x < ξ) → ∀ n, ∀ z ∈ G Φ n, z < ξ' := by
  classical
  obtain ⟨e, he⟩ := T1_enum ξ
  have hZ : (insert ξ (⋃ q : List ℕ × ℕ, (↑(G (q.1.map e).toFinset q.2) : Set T1))).Countable :=
    (Set.countable_iUnion (fun q : List ℕ × ℕ =>
      Finset.countable_toSet (G (q.1.map e).toFinset q.2))).insert ξ
  obtain ⟨b, hb⟩ := T1_bdd_set _ hZ
  refine ⟨b, hb ξ (Set.mem_insert _ _), ?_⟩
  intro Φ hΦ n z hz
  have hex : ∀ x : T1, ∃ k : ℕ, x < ξ → e k = x := by
    intro x
    by_cases hx : x < ξ
    · obtain ⟨k, hk⟩ := he x hx
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose c hc using hex
  have h1 : (Φ.toList.map c).map e = Φ.toList := by
    rw [List.map_map]
    have h2 : List.map (e ∘ c) Φ.toList = List.map id Φ.toList :=
      List.map_congr_left (fun x hx => hc x (hΦ x (Finset.mem_toList.1 hx)))
    rw [h2, List.map_id]
  have hL : ((Φ.toList.map c).map e).toFinset = Φ := by
    rw [h1, Finset.toList_toFinset]
  refine hb z (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨(Φ.toList.map c, n), ?_⟩))
  show z ∈ (↑(G ((Φ.toList.map c).map e).toFinset n) : Set T1)
  rw [hL]
  exact Finset.mem_coe.2 hz

theorem T1_closed (G : Finset T1 → ℕ → Finset T1) (b0 : T1) : ∃ ξ, b0 < ξ ∧
    ∀ Φ : Finset T1, (∀ x ∈ Φ, x < ξ) → ∀ n, ∀ z ∈ G Φ n, z < ξ := by
  classical
  choose nx hnx1 hnx2 using T1_next G
  obtain ⟨s, hs0, hsS⟩ : ∃ s : ℕ → T1, s 0 = b0 ∧ ∀ n, s (n + 1) = nx (s n) :=
    ⟨fun n => Nat.rec b0 (fun _ y => nx y) n, rfl, fun n => rfl⟩
  have hs : ∀ n, s n < s (n + 1) := fun n => by
    rw [hsS n]
    exact hnx1 (s n)
  have hmono : ∀ m n, m ≤ n → s m ≤ s n := by
    intro m n h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hs _))
  have hbd : {b : T1 | ∀ n, s n < b}.Nonempty := T1_bdd s
  have hwf : WellFounded (fun a b : T1 => a < b) := wellFounded_lt
  have hγ1 : ∀ n, s n < hwf.min {b : T1 | ∀ n, s n < b} hbd := hwf.min_mem _ hbd
  have hγ2 : ∀ x, x < hwf.min {b : T1 | ∀ n, s n < b} hbd → ∃ n, x < s n := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hx' : x ∈ {b : T1 | ∀ n, s n < b} := fun n => lt_of_lt_of_le (hs n) (hcon (n + 1))
    exact hwf.not_lt_min _ hx' hx
  have hfin : ∀ Φ : Finset T1, (∀ x ∈ Φ, x < hwf.min {b : T1 | ∀ n, s n < b} hbd) →
      ∃ N, ∀ x ∈ Φ, x < s N := by
    intro Φ
    refine Finset.induction_on Φ (fun _ => ⟨0, fun x hx => by simp at hx⟩) ?_
    intro a Φ' _ ih hΦ'
    obtain ⟨N, hN⟩ := ih (fun x hx => hΦ' x (Finset.mem_insert_of_mem hx))
    obtain ⟨M, hM⟩ := hγ2 a (hΦ' a (Finset.mem_insert_self a Φ'))
    refine ⟨max N M, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact lt_of_lt_of_le hM (hmono _ _ (le_max_right N M))
    · exact lt_of_lt_of_le (hN x hx) (hmono _ _ (le_max_left N M))
  refine ⟨hwf.min {b : T1 | ∀ n, s n < b} hbd, ?_, ?_⟩
  · rw [← hs0]
    exact hγ1 0
  · intro Φ hΦ n z hz
    obtain ⟨N, hN⟩ := hfin Φ hΦ
    have h1 : z < nx (s N) := hnx2 (s N) Φ hN n z hz
    rw [← hsS N] at h1
    exact lt_trans h1 (hγ1 (N + 1))

theorem T2_code : ∃ c : T2 → T2 × T1, ∀ γ ξ, ∃ y, γ ≤ y ∧ c y = (γ, ξ) := by
  classical
  haveI := T1_infinite
  obtain ⟨ξ0⟩ := (inferInstance : Nonempty T1)
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk T2 := by
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_le_aleph 2
  have h12 : Cardinal.mk T1 ≤ Cardinal.mk T2 := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
    exact Cardinal.aleph_le_aleph.2 (by first | exact one_le_two | norm_num)
  have hle : Cardinal.mk (T2 × (T2 × T1)) ≤ Cardinal.mk T2 := by
    have h3 : Cardinal.mk (T2 × (T2 × T1)) =
        Cardinal.mk T2 * (Cardinal.mk T2 * Cardinal.mk T1) := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id]
    rw [h3]
    have h4 : Cardinal.mk T2 * (Cardinal.mk T2 * Cardinal.mk T1) ≤
        Cardinal.mk T2 * (Cardinal.mk T2 * Cardinal.mk T2) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl h12)
    rw [Cardinal.mul_eq_self hinf, Cardinal.mul_eq_self hinf] at h4
    exact h4
  obtain ⟨φ⟩ := (Cardinal.le_def _ _).1 hle
  refine ⟨fun y => if h : ∃ t : T2 × (T2 × T1), φ t = y then
    ((Classical.choose h).1, (Classical.choose h).2.2) else (y, ξ0), fun γ ξ => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hall : ∀ δ : T2, φ (γ, δ, ξ) < γ := by
    intro δ
    by_contra hge
    have hge' : γ ≤ φ (γ, δ, ξ) := not_lt.1 hge
    apply hcon (φ (γ, δ, ξ)) hge'
    have hex : ∃ t : T2 × (T2 × T1), φ t = φ (γ, δ, ξ) := ⟨_, rfl⟩
    show (if h : ∃ t : T2 × (T2 × T1), φ t = φ (γ, δ, ξ) then
      ((Classical.choose h).1, (Classical.choose h).2.2) else (φ (γ, δ, ξ), ξ0)) = (γ, ξ)
    rw [dif_pos hex]
    have h1 : Classical.choose hex = (γ, δ, ξ) := φ.injective (Classical.choose_spec hex)
    rw [h1]
  have hinj : Function.Injective (fun δ : T2 => φ (γ, δ, ξ)) := by
    intro δ δ' h
    have h1 : ((γ, δ, ξ) : T2 × (T2 × T1)) = (γ, δ', ξ) := φ.injective h
    exact (Prod.mk.inj (Prod.mk.inj h1).2).1
  have h5 : Cardinal.mk (Set.range (fun δ : T2 => φ (γ, δ, ξ))) = Cardinal.mk T2 :=
    Cardinal.mk_range_eq _ hinj
  have h6 : Cardinal.mk (Set.range (fun δ : T2 => φ (γ, δ, ξ))) ≤ Cardinal.mk (Set.Iio γ) :=
    Cardinal.mk_le_mk_of_subset (by
      rintro _ ⟨δ, rfl⟩
      exact hall δ)
  have h7 : Cardinal.mk (Set.Iio γ) < Cardinal.aleph 2 := Cardinal.mk_Iio_toType_ord_lt γ
  rw [h5, Cardinal.mk_ord_toType] at h6
  exact absurd h7 (not_lt.2 h6)

end ClosureOne

section Guess

theorem exists_guessFamily : Nonempty GuessFamily := by
  classical
  haveI : Infinite T2 := Cardinal.infinite_iff.2 (by
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_le_aleph 2)
  obtain ⟨y0⟩ := (inferInstance : Nonempty T2)
  haveI := T1_infinite
  obtain ⟨ξ00⟩ := (inferInstance : Nonempty T1)
  choose e he using T2_enum
  obtain ⟨c, hc⟩ := T2_code
  obtain ⟨B, hB⟩ : ∃ B : T2 → T1 → Set T2,
      ∀ γ ξ x, x ∈ B γ ξ ↔ (x < γ ∧ ∃ η, η < ξ ∧ e γ η = x) :=
    ⟨fun γ ξ => {x | x < γ ∧ ∃ η, η < ξ ∧ e γ η = x}, fun _ _ _ => Iff.rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : T2 → Set T2,
      ∀ y, b y = if (c y).1 ≤ y then B (c y).1 (c y).2 else ∅ := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : T2 → Set T2,
      ∀ y, a y = if (∀ x ∈ b y, b x ⊆ b y) then b y else ∅ := ⟨_, fun _ => rfl⟩
  have hBc : ∀ γ ξ, (B γ ξ).Countable := by
    intro γ ξ
    obtain ⟨h, hh⟩ := T1_seg ξ
    have hcnt : Countable {j // j < ξ} := hh.countable
    have h1 : {j : T1 | j < ξ}.Countable :=
      Set.countable_coe_iff.1 (show Countable {j // j < ξ} from hcnt)
    refine (h1.image (e γ)).mono ?_
    intro x hx
    obtain ⟨_, η, hη, hηx⟩ := (hB γ ξ x).1 hx
    exact ⟨η, hη, hηx⟩
  have hbc : ∀ y, (b y).Countable := by
    intro y
    by_cases h : (c y).1 ≤ y
    · have h1 : b y = B (c y).1 (c y).2 := by rw [hb y, if_pos h]
      rw [h1]
      exact hBc _ _
    · have h1 : b y = ∅ := by rw [hb y, if_neg h]
      rw [h1]
      exact Set.countable_empty
  have hbb : ∀ y, ∀ x ∈ b y, x < y := by
    intro y x hx
    by_cases h : (c y).1 ≤ y
    · have h1 : b y = B (c y).1 (c y).2 := by rw [hb y, if_pos h]
      rw [h1] at hx
      exact lt_of_lt_of_le ((hB _ _ x).1 hx).1 h
    · have h1 : b y = ∅ := by rw [hb y, if_neg h]
      rw [h1] at hx
      simp at hx
  have hab : ∀ y, a y ⊆ b y := by
    intro y
    by_cases h : ∀ x ∈ b y, b x ⊆ b y
    · have h1 : a y = b y := by rw [ha y, if_pos h]
      exact h1.subset
    · have h1 : a y = ∅ := by rw [ha y, if_neg h]
      rw [h1]
      exact Set.empty_subset _
  have hen : ∀ x : T2, ∃ f : ℕ → T2, b x ⊆ Set.range f :=
    fun x => Set.countable_iff_exists_subset_range.1 (hbc x)
  choose en hen' using hen
  refine ⟨⟨a, fun y => (hbc y).mono (hab y), fun y x hx => hbb y x (hab y hx), ?_, ?_⟩⟩
  · intro y x hx
    by_cases h : ∀ x ∈ b y, b x ⊆ b y
    · have hay : a y = b y := by rw [ha y, if_pos h]
      rw [hay] at hx
      rw [hay]
      exact (hab x).trans (h x hx)
    · have hay : a y = ∅ := by rw [ha y, if_neg h]
      rw [hay] at hx
      simp at hx
  · intro g
    obtain ⟨g', hg'⟩ : ∃ g' : Finset T2 → ℕ → Finset T2,
        ∀ F n, g' F n = g F n ∪ F.image (fun x => en x n) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨γ, _, hγ⟩ := T2_closed g' y0
    have hidx : ∀ z : T2, ∃ η : T1, z < γ → e γ η = z := by
      intro z
      by_cases hz : z < γ
      · obtain ⟨η, hη⟩ := he γ z hz
        exact ⟨η, fun _ => hη⟩
      · exact ⟨ξ00, fun h => (hz h).elim⟩
    choose idx hidx' using hidx
    obtain ⟨G, hG⟩ : ∃ G : Finset T1 → ℕ → Finset T1, ∀ Φ n,
        G Φ n = (g' ((Φ.image (e γ)).filter (fun x => x < γ)) n).image idx :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨ξ, _, hξ⟩ := T1_closed G ξ00
    obtain ⟨y, hy1, hy2⟩ := hc γ ξ
    have hby : b y = B γ ξ := by
      have h1 : (c y).1 ≤ y := by
        rw [hy2]
        exact hy1
      rw [hb y, if_pos h1, hy2]
    have hcl : ∀ F : Finset T2, (↑F : Set T2) ⊆ B γ ξ → ∀ n, ∀ z ∈ g' F n, z ∈ B γ ξ := by
      intro F hF n z hz
      have hFγ : ∀ x ∈ F, x < γ := fun x hx => ((hB γ ξ x).1 (hF (Finset.mem_coe.2 hx))).1
      have hzγ : z < γ := hγ F hFγ n z hz
      have hpick : ∀ x : T2, ∃ η : T1, x ∈ F → η < ξ ∧ e γ η = x := by
        intro x
        by_cases hx : x ∈ F
        · obtain ⟨_, η, hη1, hη2⟩ := (hB γ ξ x).1 (hF (Finset.mem_coe.2 hx))
          exact ⟨η, fun _ => ⟨hη1, hη2⟩⟩
        · exact ⟨ξ00, fun h => (hx h).elim⟩
      choose pk hpk using hpick
      have hΦ : ∀ η ∈ F.image pk, η < ξ := by
        intro η hη
        obtain ⟨x, hx, hxη⟩ := Finset.mem_image.1 hη
        rw [← hxη]
        exact (hpk x hx).1
      have hFeq : ((F.image pk).image (e γ)).filter (fun x => x < γ) = F := by
        ext x
        constructor
        · intro hx
          obtain ⟨hx1, _⟩ := Finset.mem_filter.1 hx
          obtain ⟨η, hη, hηx⟩ := Finset.mem_image.1 hx1
          obtain ⟨x', hx', hx'η⟩ := Finset.mem_image.1 hη
          rw [← hηx, ← hx'η, (hpk x' hx').2]
          exact hx'
        · intro hx
          exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨pk x,
            Finset.mem_image.2 ⟨x, hx, rfl⟩, (hpk x hx).2⟩, hFγ x hx⟩
      have hGz : idx z ∈ G (F.image pk) n := by
        rw [hG, hFeq]
        exact Finset.mem_image_of_mem idx hz
      have hlt : idx z < ξ := hξ (F.image pk) hΦ n (idx z) hGz
      exact (hB γ ξ z).2 ⟨hzγ, idx z, hlt, hidx' z hzγ⟩
    have hcoh : ∀ x ∈ b y, b x ⊆ b y := by
      intro x hx w hw
      rw [hby] at hx
      rw [hby]
      obtain ⟨n, hn⟩ := hen' x hw
      rw [← hn]
      have hF : (↑({x} : Finset T2) : Set T2) ⊆ B γ ξ := by
        intro v hv
        have hv' : v = x := by simpa using hv
        rw [hv']
        exact hx
      refine hcl {x} hF n (en x n) ?_
      rw [hg']
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨x, Finset.mem_singleton_self x, rfl⟩)
    have hay : a y = b y := by rw [ha y, if_pos hcoh]
    refine ⟨y, fun F hF n => ?_⟩
    rw [hay, hby] at hF
    rw [hay, hby]
    intro z hz
    refine hcl F hF n z ?_
    rw [hg']
    exact Finset.mem_union_left _ (Finset.mem_coe.1 hz)

end Guess

section Amalgam2

theorem forest_end_amalgam {X : Type} (Sp Sq : Set X) (tp tq : X → X → Prop)
    (dp : ∀ a b, tp a b → a ∈ Sp ∧ b ∈ Sp) (dq : ∀ a b, tq a b → a ∈ Sq ∧ b ∈ Sq)
    (agree : ∀ a b, a ∈ Sp → a ∈ Sq → b ∈ Sp → b ∈ Sq → (tp a b ↔ tq a b))
    (downp : ∀ a b, tp a b → b ∈ Sq → a ∈ Sq)
    (trp : ∀ a b c, tp a b → tp b c → tp a c) (trq : ∀ a b c, tq a b → tq b c → tq a c)
    (irq : ∀ a, ¬ tq a a) (irp : ∀ a, ¬ tp a a)
    (fp : ∀ a b c, tp a c → tp b c → a = b ∨ tp a b ∨ tp b a)
    (fq : ∀ a b c, tq a c → tq b c → a = b ∨ tq a b ∨ tq b a) :
    (∀ a b c, (tp a b ∨ tq a b ∨ ∃ w, tq a w ∧ tp w b) →
      (tp b c ∨ tq b c ∨ ∃ w, tq b w ∧ tp w c) → (tp a c ∨ tq a c ∨ ∃ w, tq a w ∧ tp w c)) ∧
    (∀ a, ¬ (tp a a ∨ tq a a ∨ ∃ w, tq a w ∧ tp w a)) ∧
    (∀ a b c, (tp a c ∨ tq a c ∨ ∃ w, tq a w ∧ tp w c) →
      (tp b c ∨ tq b c ∨ ∃ w, tq b w ∧ tp w c) →
      a = b ∨ (tp a b ∨ tq a b ∨ ∃ w, tq a w ∧ tp w b) ∨
        (tp b a ∨ tq b a ∨ ∃ w, tq b w ∧ tp w a)) ∧
    (∀ a b, a ∈ Sp → b ∈ Sp → (tp a b ∨ tq a b ∨ ∃ w, tq a w ∧ tp w b) → tp a b) ∧
    (∀ a b, a ∈ Sq → b ∈ Sq → (tp a b ∨ tq a b ∨ ∃ w, tq a w ∧ tp w b) → tq a b) := by
  have cq : ∀ a b, tp a b → a ∈ Sq → b ∈ Sq → tq a b := fun a b h ha hb =>
    (agree a b (dp a b h).1 ha (dp a b h).2 hb).1 h
  have cp : ∀ a b, tq a b → a ∈ Sp → b ∈ Sp → tp a b := fun a b h ha hb =>
    (agree a b ha (dq a b h).1 hb (dq a b h).2).2 h

  have half : ∀ a b c, tp a c → (tq b c ∨ ∃ w, tq b w ∧ tp w c) →
      a = b ∨ (tp a b ∨ tq a b ∨ ∃ w, tq a w ∧ tp w b) ∨
        (tp b a ∨ tq b a ∨ ∃ w, tq b w ∧ tp w a) := by
    intro a b c hac hbc
    rcases hbc with hbc | ⟨w, hbw, hwc⟩
    · have hc := (dq b c hbc).2
      have ha := downp a c hac hc
      rcases fq a b c (cq a c hac ha hc) hbc with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases fp a w c hac hwc with h | h | h
      · rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inl hbw)))
      · have hw := (dq b w hbw).2
        have ha := downp a w h hw
        rcases fq a b w (cq a w h ha hw) hbw with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (Or.inr (Or.inl h')))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hbw, h⟩)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc
    rcases hab with hab | hab | ⟨w, haw, hwb⟩
    · rcases hbc with hbc | hbc | ⟨w', hbw', hw'c⟩
      · exact Or.inl (trp a b c hab hbc)
      · have hb := (dq b c hbc).1
        have ha := downp a b hab hb
        exact Or.inr (Or.inl (trq a b c (cq a b hab ha hb) hbc))
      · have hb := (dq b w' hbw').1
        have ha := downp a b hab hb
        exact Or.inr (Or.inr ⟨w', trq a b w' (cq a b hab ha hb) hbw', hw'c⟩)
    · rcases hbc with hbc | hbc | ⟨w', hbw', hw'c⟩
      · exact Or.inr (Or.inr ⟨b, hab, hbc⟩)
      · exact Or.inr (Or.inl (trq a b c hab hbc))
      · exact Or.inr (Or.inr ⟨w', trq a b w' hab hbw', hw'c⟩)
    · rcases hbc with hbc | hbc | ⟨w', hbw', hw'c⟩
      · exact Or.inr (Or.inr ⟨w, haw, trp w b c hwb hbc⟩)
      · have hb := (dq b c hbc).1
        have hw := (dq a w haw).2
        exact Or.inr (Or.inl (trq a b c (trq a w b haw (cq w b hwb hw hb)) hbc))
      · have hb := (dq b w' hbw').1
        have hw := (dq a w haw).2
        exact Or.inr (Or.inr ⟨w', trq a b w' (trq a w b haw (cq w b hwb hw hb)) hbw', hw'c⟩)
  · intro a h
    rcases h with h | h | ⟨w, haw, hwa⟩
    · exact irp a h
    · exact irq a h
    · have ha := (dq a w haw).1
      have hw := (dq a w haw).2
      exact irq a (trq a w a haw (cq w a hwa hw ha))
  · intro a b c hac hbc
    rcases hac with hac | hac | ⟨w, haw, hwc⟩
    · rcases hbc with hbc | hbc
      · rcases fp a b c hac hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
      · exact half a b c hac hbc
    · rcases hbc with hbc | hbc | ⟨w', hbw', hw'c⟩
      · rcases half b a c hbc (Or.inl hac) with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · rcases fq a b c hac hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · have hc := (dq a c hac).2
        have hw' := (dq b w' hbw').2
        rcases fq a b c hac (trq b w' c hbw' (cq w' c hw'c hw' hc)) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hbc with hbc | hbc | ⟨w', hbw', hw'c⟩
      · rcases half b a c hbc (Or.inr ⟨w, haw, hwc⟩) with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · have hc := (dq b c hbc).2
        have hw := (dq a w haw).2
        rcases fq a b c (trq a w c haw (cq w c hwc hw hc)) hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · have hw := (dq a w haw).2
        have hw' := (dq b w' hbw').2
        have key : ∀ v, tq a v → tq b v → a = b ∨ (tp a b ∨ tq a b ∨ ∃ w, tq a w ∧ tp w b) ∨
            (tp b a ∨ tq b a ∨ ∃ w, tq b w ∧ tp w a) := by
          intro v hav hbv
          rcases fq a b v hav hbv with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        rcases fp w w' c hwc hw'c with h | h | h
        · rw [h] at haw
          exact key w' haw hbw'
        · exact key w' (trq a w w' haw (cq w w' h hw hw')) hbw'
        · exact key w haw (trq b w' w hbw' (cq w' w h hw' hw))
  · intro a b ha hb h
    rcases h with h | h | ⟨w, haw, hwb⟩
    · exact h
    · exact cp a b h ha hb
    · have hw := (dp w b hwb).1
      exact trp a w b (cp a w haw ha hw) hwb
  · intro a b ha hb h
    rcases h with h | h | ⟨w, haw, hwb⟩
    · exact cq a b h ha hb
    · exact h
    · have hw := (dq a w haw).2
      exact trq a w b haw (cq w b hwb hw hb)

theorem forest_add_edge {X : Type} (r : X → X → Prop) (u y : X)
    (tr : ∀ a b c, r a b → r b c → r a c) (ir : ∀ a, ¬ r a a)
    (fr : ∀ a b c, r a c → r b c → a = b ∨ r a b ∨ r b a)
    (hpred : ∀ w, r w y → r w u) (hyu : ¬ r y u) (hne : y ≠ u) :
    (∀ a b c, (r a b ∨ ((r a u ∨ a = u) ∧ (b = y ∨ r y b))) →
      (r b c ∨ ((r b u ∨ b = u) ∧ (c = y ∨ r y c))) →
      (r a c ∨ ((r a u ∨ a = u) ∧ (c = y ∨ r y c)))) ∧
    (∀ a, ¬ (r a a ∨ ((r a u ∨ a = u) ∧ (a = y ∨ r y a)))) ∧
    (∀ a b c, (r a c ∨ ((r a u ∨ a = u) ∧ (c = y ∨ r y c))) →
      (r b c ∨ ((r b u ∨ b = u) ∧ (c = y ∨ r y c))) →
      a = b ∨ (r a b ∨ ((r a u ∨ a = u) ∧ (b = y ∨ r y b))) ∨
        (r b a ∨ ((r b u ∨ b = u) ∧ (a = y ∨ r y a)))) := by

  have bad : ∀ a, (r a u ∨ a = u) → (a = y ∨ r y a) → False := by
    intro a h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [h2] at h1
        exact hyu h1
      · exact hyu (tr y a u h2 h1)
    · rcases h2 with h2 | h2
      · exact hne (h2.symm.trans h1)
      · rw [h1] at h2
        exact hyu h2

  have below : ∀ a b, (r a u ∨ a = u) → (r b u ∨ b = u) → a = b ∨ r a b ∨ r b a := by
    intro a b h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact fr a b u h1 h2
      · rw [h2]
        exact Or.inr (Or.inl h1)
    · rcases h2 with h2 | h2
      · rw [h1]
        exact Or.inr (Or.inr h2)
      · exact Or.inl (h1.trans h2.symm)
  have half : ∀ a b c, r a c → (r b u ∨ b = u) → (c = y ∨ r y c) →
      a = b ∨ (r a b ∨ ((r a u ∨ a = u) ∧ (b = y ∨ r y b))) ∨
        (r b a ∨ ((r b u ∨ b = u) ∧ (a = y ∨ r y a))) := by
    intro a b c hac hb hc
    have fin : r a u → a = b ∨ (r a b ∨ ((r a u ∨ a = u) ∧ (b = y ∨ r y b))) ∨
        (r b a ∨ ((r b u ∨ b = u) ∧ (a = y ∨ r y a))) := by
      intro hau
      rcases below a b (Or.inl hau) hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    rcases hc with hc | hc
    · rw [hc] at hac
      exact fin (hpred a hac)
    · rcases fr a y c hac hc with h | h | h
      · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inl h⟩))
      · exact fin (hpred a h)
      · exact Or.inr (Or.inr (Or.inr ⟨hb, Or.inr h⟩))
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hab hbc
    rcases hab with hab | ⟨ha, hb⟩
    · rcases hbc with hbc | ⟨hb', hc⟩
      · exact Or.inl (tr a b c hab hbc)
      · rcases hb' with hb' | hb'
        · exact Or.inr ⟨Or.inl (tr a b u hab hb'), hc⟩
        · rw [hb'] at hab
          exact Or.inr ⟨Or.inl hab, hc⟩
    · rcases hbc with hbc | ⟨hb', hc⟩
      · rcases hb with hb | hb
        · rw [hb] at hbc
          exact Or.inr ⟨ha, Or.inr hbc⟩
        · exact Or.inr ⟨ha, Or.inr (tr y b c hb hbc)⟩
      · exact (bad b hb' hb).elim
  · intro a h
    rcases h with h | ⟨h1, h2⟩
    · exact ir a h
    · exact bad a h1 h2
  · intro a b c hac hbc
    rcases hac with hac | ⟨ha, hc⟩
    · rcases hbc with hbc | ⟨hb, hc⟩
      · rcases fr a b c hac hbc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
      · exact half a b c hac hb hc
    · rcases hbc with hbc | ⟨hb, _⟩
      · rcases half b a c hbc ha hc with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · rcases below a b ha hb with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))

end Amalgam2

section GConditions

structure GCond (Fm : GuessFamily) where
  s : Finset T2
  A : Finset T2
  t : T2 → T2 → Prop
  l : T2 → T2 → T2 → Prop
  c : Cond (T2 × ℕ)
  t_dom : ∀ a b, t a b → a ∈ s ∧ b ∈ s
  t_side : ∀ a b, t a b → a ∈ Fm.a b
  t_trans : ∀ a b c, t a b → t b c → t a c
  t_forest : ∀ a b c, t a c → t b c → a = b ∨ t a b ∨ t b a
  l_dom : ∀ k a b, l k a b → k ∈ A ∧ a ∈ s ∧ b ∈ s ∧ a < k ∧ b < k
  l_refl : ∀ k a, k ∈ A → a ∈ s → a < k → l k a a
  l_trans : ∀ k a b c, l k a b → l k b c → l k a c
  l_antisymm : ∀ k a b, l k a b → l k b a → a = b
  l_total : ∀ k a b, k ∈ A → a ∈ s → b ∈ s → a < k → b < k → l k a b ∨ l k b a
  l_ext : ∀ k a b, k ∈ A → t a b → b < k → l k a b

variable {Fm : GuessFamily}

theorem GCond.t_lt (p : GCond Fm) {a b : T2} (h : p.t a b) : a < b :=
  Fm.below b a (p.t_side a b h)

theorem GCond.t_irrefl (p : GCond Fm) (a : T2) : ¬ p.t a a := fun h => lt_irrefl a (p.t_lt h)

instance (Fm : GuessFamily) : Preorder (GCond Fm) where
  le q p := p.s ⊆ q.s ∧ p.A ⊆ q.A ∧ (∀ a b, a ∈ p.s → b ∈ p.s → (q.t a b ↔ p.t a b)) ∧
    (∀ k a b, k ∈ p.A → a ∈ p.s → b ∈ p.s → (q.l k a b ↔ p.l k a b)) ∧ q.c ≤ p.c
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ => Iff.rfl, le_refl _⟩
  le_trans r q p h1 h2 := ⟨Finset.Subset.trans h2.1 h1.1, Finset.Subset.trans h2.2.1 h1.2.1,
    fun a b ha hb => (h1.2.2.1 a b (h2.1 ha) (h2.1 hb)).trans (h2.2.2.1 a b ha hb),
    fun k a b hk ha hb => (h1.2.2.2.1 k a b (h2.2.1 hk) (h2.1 ha) (h2.1 hb)).trans
      (h2.2.2.2.1 k a b hk ha hb),
    le_trans h1.2.2.2.2 h2.2.2.2.2⟩

def GCond.empty (Fm : GuessFamily) : GCond Fm where
  s := ∅
  A := ∅
  t := fun _ _ => False
  l := fun _ _ _ => False
  c := ⟨∅, fun a ha => by simp at ha⟩
  t_dom := fun _ _ h => h.elim
  t_side := fun _ _ h => h.elim
  t_trans := fun _ _ _ h => h.elim
  t_forest := fun _ _ _ h => h.elim
  l_dom := fun _ _ _ h => h.elim
  l_refl := fun _ _ hk => by simp at hk
  l_trans := fun _ _ _ _ h => h.elim
  l_antisymm := fun _ _ _ h => h.elim
  l_total := fun _ _ _ hk => by simp at hk
  l_ext := fun _ _ _ _ h => h.elim

def GCond.rel (p : GCond Fm) (i j : T2) : Prop := i ∈ p.s ∧ j ∈ p.s ∧ (i = j ∨ p.t i j)

def GCond.lin (k : T2) (p : GCond Fm) (i j : {j // j < k}) : Prop := p.l k i.1 j.1

def GCond.bit (p : GCond Fm) (i : T2) (n : ℕ) (v : Bool) : Prop := ((i, n), v) ∈ p.c.1

theorem GCond.rel_mono (p q : GCond Fm) (i j : T2) (hq : q ≤ p) (h : p.rel i j) : q.rel i j := by
  obtain ⟨hi, hj, h⟩ := h
  refine ⟨hq.1 hi, hq.1 hj, ?_⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ((hq.2.2.1 i j hi hj).2 h)

theorem GCond.rel_trans (p : GCond Fm) (i j k : T2) (h1 : p.rel i j) (h2 : p.rel j k) :
    p.rel i k := by
  obtain ⟨hi, _, h1⟩ := h1
  obtain ⟨_, hk, h2⟩ := h2
  refine ⟨hi, hk, ?_⟩
  rcases h1 with h1 | h1
  · rw [h1]
    exact h2
  · rcases h2 with h2 | h2
    · rw [← h2]
      exact Or.inr h1
    · exact Or.inr (p.t_trans i j k h1 h2)

theorem GCond.rel_antisymm (p : GCond Fm) (i j : T2) (h1 : p.rel i j) (h2 : p.rel j i) :
    i = j := by
  obtain ⟨_, _, h1⟩ := h1
  obtain ⟨_, _, h2⟩ := h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact (p.t_irrefl i (p.t_trans i j i h1 h2)).elim

theorem GCond.lin_mono (k : T2) (p q : GCond Fm) (i j : {j // j < k}) (hq : q ≤ p)
    (h : GCond.lin k p i j) : GCond.lin k q i j := by
  obtain ⟨hk, hi, hj, _, _⟩ := p.l_dom k i.1 j.1 h
  exact (hq.2.2.2.1 k i.1 j.1 hk hi hj).2 h

theorem GCond.lin_trans (k : T2) (p : GCond Fm) (i j m : {j // j < k})
    (h1 : GCond.lin k p i j) (h2 : GCond.lin k p j m) : GCond.lin k p i m :=
  p.l_trans k i.1 j.1 m.1 h1 h2

theorem GCond.lin_antisymm (k : T2) (p : GCond Fm) (i j : {j // j < k})
    (h1 : GCond.lin k p i j) (h2 : GCond.lin k p j i) : i = j :=
  Subtype.ext (p.l_antisymm k i.1 j.1 h1 h2)

theorem GCond.bit_mono (p q : GCond Fm) (i : T2) (n : ℕ) (v : Bool) (hq : q ≤ p)
    (h : p.bit i n v) : q.bit i n v := hq.2.2.2.2 h

theorem GCond.bit_cons (p : GCond Fm) (i : T2) (n : ℕ) (h1 : p.bit i n true)
    (h2 : p.bit i n false) : False := by
  have h3 := p.c.2 ((i, n), true) h1
  exact h3 h2

theorem GCond.add_node (p : GCond Fm) (i : T2) : ∃ q : GCond Fm, q ≤ p ∧ i ∈ q.s := by
  classical
  by_cases hi : i ∈ p.s
  · exact ⟨p, le_refl p, hi⟩
  · refine ⟨{ s := insert i p.s
              A := p.A
              t := p.t
              l := fun k a b => p.l k a b ∨ (k ∈ p.A ∧ b = i ∧ i < k ∧ a ∈ insert i p.s ∧ a < k)
              c := p.c
              t_dom := fun a b h => ⟨Finset.mem_insert_of_mem (p.t_dom a b h).1,
                Finset.mem_insert_of_mem (p.t_dom a b h).2⟩
              t_side := p.t_side
              t_trans := p.t_trans
              t_forest := p.t_forest
              l_dom := ?_
              l_refl := ?_
              l_trans := ?_
              l_antisymm := ?_
              l_total := ?_
              l_ext := ?_ }, ?_, Finset.mem_insert_self i p.s⟩
    · intro k a b h
      rcases h with h | ⟨hk, hb, hik, ha, hak⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := p.l_dom k a b h
        exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3, h4, h5⟩
      · rw [hb]
        exact ⟨hk, ha, Finset.mem_insert_self i p.s, hak, hik⟩
    · intro k a hk ha hak
      rcases Finset.mem_insert.1 ha with h | h
      · exact Or.inr ⟨hk, h, h ▸ hak, ha, hak⟩
      · exact Or.inl (p.l_refl k a hk h hak)
    · intro k a b c h1 h2
      rcases h2 with h2 | ⟨hk, hc, hik, hb, hbk⟩
      · rcases h1 with h1 | ⟨_, hb, _, _, _⟩
        · exact Or.inl (p.l_trans k a b c h1 h2)
        · rw [hb] at h2
          exact (hi (p.l_dom k i c h2).2.1).elim
      · rcases h1 with h1 | ⟨_, _, _, ha, hak⟩
        · obtain ⟨_, ha, _, hak, _⟩ := p.l_dom k a b h1
          exact Or.inr ⟨hk, hc, hik, Finset.mem_insert_of_mem ha, hak⟩
        · exact Or.inr ⟨hk, hc, hik, ha, hak⟩
    · intro k a b h1 h2
      rcases h1 with h1 | ⟨_, hb, _, _, _⟩
      · rcases h2 with h2 | ⟨_, ha, _, _, _⟩
        · exact p.l_antisymm k a b h1 h2
        · rw [ha] at h1
          exact (hi (p.l_dom k i b h1).2.1).elim
      · rcases h2 with h2 | ⟨_, ha, _, _, _⟩
        · rw [hb] at h2
          exact (hi (p.l_dom k i a h2).2.1).elim
        · exact ha.trans hb.symm
    · intro k a b hk ha hb hak hbk
      rcases Finset.mem_insert.1 hb with h | h
      · exact Or.inl (Or.inr ⟨hk, h, h ▸ hbk, ha, hak⟩)
      · rcases Finset.mem_insert.1 ha with h' | h'
        · exact Or.inr (Or.inr ⟨hk, h', h' ▸ hak, hb, hbk⟩)
        · exact (p.l_total k a b hk h' h hak hbk).imp Or.inl Or.inl
    · intro k a b hk h hbk
      exact Or.inl (p.l_ext k a b hk h hbk)
    · refine ⟨Finset.subset_insert i p.s, Finset.Subset.refl _, fun _ _ _ _ => Iff.rfl, ?_,
        le_refl _⟩
      intro k a b _ _ hb
      constructor
      · intro h
        rcases h with h | ⟨_, hbi, _, _, _⟩
        · exact h
        · rw [hbi] at hb
          exact (hi hb).elim
      · intro h
        exact Or.inl h

theorem GCond.rel_refl (p : GCond Fm) (i : T2) : ∃ q, q ≤ p ∧ q.rel i i := by
  obtain ⟨q, hq, hi⟩ := p.add_node i
  exact ⟨q, hq, hi, hi, Or.inl rfl⟩

end GConditions

section GRestrict

variable {Fm : GuessFamily}

def GCond.inside (p : GCond Fm) (a : Set T2) : Prop :=
  (∀ x ∈ p.s, x ∈ a) ∧ (∀ k ∈ p.A, k ∈ a) ∧ (∀ e ∈ p.c.1, e.1.1 ∈ a)

open Classical in

noncomputable def GCond.restr (p : GCond Fm) (a : Set T2) : GCond Fm where
  s := p.s.filter (fun x => x ∈ a)
  A := p.A.filter (fun x => x ∈ a)
  t := fun x z => p.t x z ∧ x ∈ a ∧ z ∈ a
  l := fun k x z => p.l k x z ∧ k ∈ a ∧ x ∈ a ∧ z ∈ a
  c := ⟨p.c.1.filter (fun e => e.1.1 ∈ a), fun e he hne =>
    p.c.2 e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 hne).1⟩
  t_dom := fun x z h => ⟨Finset.mem_filter.2 ⟨(p.t_dom x z h.1).1, h.2.1⟩,
    Finset.mem_filter.2 ⟨(p.t_dom x z h.1).2, h.2.2⟩⟩
  t_side := fun x z h => p.t_side x z h.1
  t_trans := fun x z w h1 h2 => ⟨p.t_trans x z w h1.1 h2.1, h1.2.1, h2.2.2⟩
  t_forest := fun x z w h1 h2 => by
    rcases p.t_forest x z w h1.1 h2.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, h1.2.1, h2.2.1⟩)
    · exact Or.inr (Or.inr ⟨h, h2.2.1, h1.2.1⟩)
  l_dom := fun k x z h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := p.l_dom k x z h.1
    exact ⟨Finset.mem_filter.2 ⟨h1, h.2.1⟩, Finset.mem_filter.2 ⟨h2, h.2.2.1⟩,
      Finset.mem_filter.2 ⟨h3, h.2.2.2⟩, h4, h5⟩
  l_refl := fun k x hk hx hxk => ⟨p.l_refl k x (Finset.mem_filter.1 hk).1
    (Finset.mem_filter.1 hx).1 hxk, (Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hx).2,
    (Finset.mem_filter.1 hx).2⟩
  l_trans := fun k x z w h1 h2 => ⟨p.l_trans k x z w h1.1 h2.1, h1.2.1, h1.2.2.1, h2.2.2.2⟩
  l_antisymm := fun k x z h1 h2 => p.l_antisymm k x z h1.1 h2.1
  l_total := fun k x z hk hx hz hxk hzk => by
    have hk' := Finset.mem_filter.1 hk
    have hx' := Finset.mem_filter.1 hx
    have hz' := Finset.mem_filter.1 hz
    rcases p.l_total k x z hk'.1 hx'.1 hz'.1 hxk hzk with h | h
    · exact Or.inl ⟨h, hk'.2, hx'.2, hz'.2⟩
    · exact Or.inr ⟨h, hk'.2, hz'.2, hx'.2⟩
  l_ext := fun k x z hk h hzk => ⟨p.l_ext k x z (Finset.mem_filter.1 hk).1 h.1 hzk,
    (Finset.mem_filter.1 hk).2, h.2.1, h.2.2⟩

theorem GCond.mem_restr_s (p : GCond Fm) (a : Set T2) (x : T2) :
    x ∈ (p.restr a).s ↔ x ∈ p.s ∧ x ∈ a := by
  classical
  exact Finset.mem_filter

theorem GCond.mem_restr_A (p : GCond Fm) (a : Set T2) (x : T2) :
    x ∈ (p.restr a).A ↔ x ∈ p.A ∧ x ∈ a := by
  classical
  exact Finset.mem_filter

theorem GCond.mem_restr_c (p : GCond Fm) (a : Set T2) (e : (T2 × ℕ) × Bool) :
    e ∈ (p.restr a).c.1 ↔ e ∈ p.c.1 ∧ e.1.1 ∈ a := by
  classical
  exact Finset.mem_filter

theorem GCond.restr_le (p : GCond Fm) (a : Set T2) : p ≤ p.restr a := by
  refine ⟨fun x hx => ((p.mem_restr_s a x).1 hx).1, fun x hx => ((p.mem_restr_A a x).1 hx).1,
    fun x z hx hz => ⟨fun h => ⟨h, ((p.mem_restr_s a x).1 hx).2, ((p.mem_restr_s a z).1 hz).2⟩,
      fun h => h.1⟩,
    fun k x z hk hx hz => ⟨fun h => ⟨h, ((p.mem_restr_A a k).1 hk).2,
      ((p.mem_restr_s a x).1 hx).2, ((p.mem_restr_s a z).1 hz).2⟩, fun h => h.1⟩, ?_⟩
  intro e he
  exact ((p.mem_restr_c a e).1 he).1

def GCond.R1 (p q : GCond Fm) (x z : T2) : Prop := p.t x z ∨ q.t x z ∨ ∃ w, q.t x w ∧ p.t w z

def GCond.R2 (p q : GCond Fm) (u y x z : T2) : Prop :=
  p.R1 q x z ∨ ((p.R1 q x u ∨ x = u) ∧ (z = y ∨ p.R1 q y z))

theorem GCond.amalgam (p q : GCond Fm) (y u : T2) (hy : y ∈ p.s)
    (hq : q.inside (Fm.a y)) (hqp : q ≤ p.restr (Fm.a y)) (hu : u ∈ q.s)
    (h1 : ∀ w, p.t w y → q.t w u)
    (h2 : ∀ w, w ∈ p.s → (q.t w u ∨ w = u) → p.t w y) :
    ∃ r : GCond Fm, r ≤ p ∧ r ≤ q ∧ r.t u y := by
  classical
  have hya : y ∉ Fm.a y := fun h => lt_irrefl y (Fm.below y y h)
  have hua : u ∈ Fm.a y := hq.1 u hu
  have coh : ∀ x, x ∈ Fm.a y → Fm.a x ⊆ Fm.a y := fun x hx => Fm.coherent y x hx
  have com : ∀ x, x ∈ p.s → x ∈ Fm.a y → x ∈ q.s := fun x hx hxa =>
    hqp.1 ((p.mem_restr_s _ x).2 ⟨hx, hxa⟩)
  have agree : ∀ x z, x ∈ p.s → x ∈ q.s → z ∈ p.s → z ∈ q.s → (p.t x z ↔ q.t x z) := by
    intro x z hx hxq hz hzq
    have hx' := (p.mem_restr_s (Fm.a y) x).2 ⟨hx, hq.1 x hxq⟩
    have hz' := (p.mem_restr_s (Fm.a y) z).2 ⟨hz, hq.1 z hzq⟩
    constructor
    · intro h
      exact (hqp.2.2.1 x z hx' hz').2 ⟨h, hq.1 x hxq, hq.1 z hzq⟩
    · intro h
      exact ((hqp.2.2.1 x z hx' hz').1 h).1
  have downp : ∀ x z, p.t x z → z ∈ q.s → x ∈ q.s := fun x z h hz =>
    com x (p.t_dom x z h).1 (coh z (hq.1 z hz) (p.t_side x z h))
  obtain ⟨tr1, ir1, f1, indp, indq⟩ := forest_end_amalgam (↑p.s : Set T2) (↑q.s : Set T2) p.t q.t
    (fun x z h => ⟨Finset.mem_coe.2 (p.t_dom x z h).1, Finset.mem_coe.2 (p.t_dom x z h).2⟩)
    (fun x z h => ⟨Finset.mem_coe.2 (q.t_dom x z h).1, Finset.mem_coe.2 (q.t_dom x z h).2⟩)
    (fun x z hx hxq hz hzq => agree x z (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hxq)
      (Finset.mem_coe.1 hz) (Finset.mem_coe.1 hzq))
    (fun x z h hz => Finset.mem_coe.2 (downp x z h (Finset.mem_coe.1 hz)))
    p.t_trans q.t_trans q.t_irrefl p.t_irrefl p.t_forest q.t_forest
  have tr1' : ∀ x z w, p.R1 q x z → p.R1 q z w → p.R1 q x w := tr1
  have ir1' : ∀ x, ¬ p.R1 q x x := ir1
  have f1' : ∀ x z w, p.R1 q x w → p.R1 q z w → x = z ∨ p.R1 q x z ∨ p.R1 q z x := f1
  have indp' : ∀ x z, x ∈ p.s → z ∈ p.s → p.R1 q x z → p.t x z := fun x z hx hz h =>
    indp x z (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hz) h
  have indq' : ∀ x z, x ∈ q.s → z ∈ q.s → p.R1 q x z → q.t x z := fun x z hx hz h =>
    indq x z (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hz) h
  have side1 : ∀ x z, p.R1 q x z → x ∈ Fm.a z := by
    intro x z h
    rcases h with h | h | ⟨w, hxw, hwz⟩
    · exact p.t_side x z h
    · exact q.t_side x z h
    · exact Fm.coherent z w (p.t_side w z hwz) (q.t_side x w hxw)
  have dom1 : ∀ x z, p.R1 q x z → (x ∈ p.s ∨ x ∈ q.s) ∧ (z ∈ p.s ∨ z ∈ q.s) := by
    intro x z h
    rcases h with h | h | ⟨w, hxw, hwz⟩
    · exact ⟨Or.inl (p.t_dom x z h).1, Or.inl (p.t_dom x z h).2⟩
    · exact ⟨Or.inr (q.t_dom x z h).1, Or.inr (q.t_dom x z h).2⟩
    · exact ⟨Or.inr (q.t_dom x w hxw).1, Or.inl (p.t_dom w z hwz).2⟩
  have hyq : y ∉ q.s := fun h => hya (hq.1 y h)
  have hpred : ∀ w, p.R1 q w y → p.R1 q w u := by
    intro w h
    rcases h with h | h | ⟨v, hwv, hvy⟩
    · exact Or.inr (Or.inl (h1 w h))
    · exact (hyq (q.t_dom w y h).2).elim
    · exact Or.inr (Or.inl (q.t_trans w v u hwv (h1 v hvy)))
  have hyu : ¬ p.R1 q y u := fun h => hya (coh u hua (side1 y u h))
  have hne : y ≠ u := fun h => hya (h ▸ hua)
  obtain ⟨tr2, ir2, f2⟩ := forest_add_edge (p.R1 q) u y tr1' ir1' f1' hpred hyu hne
  have tr2' : ∀ x z w, p.R2 q u y x z → p.R2 q u y z w → p.R2 q u y x w := tr2
  have ir2' : ∀ x, ¬ p.R2 q u y x x := ir2
  have f2' : ∀ x z w, p.R2 q u y x w → p.R2 q u y z w →
      x = z ∨ p.R2 q u y x z ∨ p.R2 q u y z x := f2

  have lowa : ∀ x, (p.R1 q x u ∨ x = u) → x ∈ Fm.a y := by
    intro x h
    rcases h with h | h
    · exact coh u hua (side1 x u h)
    · rw [h]
      exact hua
  have side2 : ∀ x z, p.R2 q u y x z → x ∈ Fm.a z := by
    intro x z h
    rcases h with h | ⟨hx, hz⟩
    · exact side1 x z h
    · rcases hz with hz | hz
      · rw [hz]
        exact lowa x hx
      · exact Fm.coherent z y (side1 y z hz) (lowa x hx)
  have lt2 : ∀ x z, p.R2 q u y x z → x < z := fun x z h => Fm.below z x (side2 x z h)
  have dom2 : ∀ x z, p.R2 q u y x z → (x ∈ p.s ∨ x ∈ q.s) ∧ (z ∈ p.s ∨ z ∈ q.s) := by
    intro x z h
    rcases h with h | ⟨hx, hz⟩
    · exact dom1 x z h
    · refine ⟨?_, ?_⟩
      · rcases hx with hx | hx
        · exact (dom1 x u hx).1
        · rw [hx]
          exact Or.inr hu
      · rcases hz with hz | hz
        · rw [hz]
          exact Or.inl hy
        · exact (dom1 y z hz).2
  have ind2p : ∀ x z, x ∈ p.s → z ∈ p.s → p.R2 q u y x z → p.t x z := by
    intro x z hx hz h
    rcases h with h | ⟨hxu, hzy⟩
    · exact indp' x z hx hz h
    · have hxy : p.t x y := by
        rcases hxu with hxu | hxu
        · exact h2 x hx (Or.inl (indq' x u (com x hx (lowa x (Or.inl hxu))) hu hxu))
        · exact h2 x hx (Or.inr hxu)
      rcases hzy with hzy | hzy
      · rw [hzy]
        exact hxy
      · exact p.t_trans x y z hxy (indp' y z hy hz hzy)
  have ind2q : ∀ x z, x ∈ q.s → z ∈ q.s → p.R2 q u y x z → q.t x z := by
    intro x z hx hz h
    rcases h with h | ⟨_, hzy⟩
    · exact indq' x z hx hz h
    · rcases hzy with hzy | hzy
      · rw [hzy] at hz
        exact (hyq hz).elim
      · exact (hya (coh z (hq.1 z hz) (side1 y z hzy))).elim

  have lowk : ∀ k x z, k ∈ Fm.a y → p.R2 q u y x z → z < k → p.R1 q x z := by
    intro k x z hk h hzk
    rcases h with h | ⟨_, hzy⟩
    · exact h
    · have hky : k < y := Fm.below y k hk
      rcases hzy with hzy | hzy
      · rw [hzy] at hzk
        exact (lt_irrefl y (lt_trans hzk hky)).elim
      · have hyz : y < z := Fm.below z y (side1 y z hzy)
        exact (lt_irrefl y (lt_trans hyz (lt_trans hzk hky))).elim

  have E : ∀ k, k ∈ p.A ∪ q.A → ∃ sl : T2 → T2 → Prop, (∀ x, sl x x) ∧
      (∀ x z w, sl x z → sl z w → sl x w) ∧ (∀ x z, sl x z → sl z x → x = z) ∧
      (∀ x z, sl x z ∨ sl z x) ∧ (∀ x z, p.R2 q u y x z → z < k → sl x z) ∧
      (k ∈ p.A → ∀ x z, p.l k x z → sl x z) ∧ (k ∈ q.A → ∀ x z, q.l k x z → sl x z) := by
    intro k hk
    by_cases hkq : k ∈ q.A
    · by_cases hkp : k ∈ p.A
      · have hka : k ∈ Fm.a y := hq.2.1 k hkq
        obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := amalgam_linear {x : T2 | x ∈ q.s ∧ x < k}
          (p.l k) (q.l k) (p.l_trans k) (p.l_antisymm k)
          (fun x z h => ⟨⟨(q.l_dom k x z h).2.1, (q.l_dom k x z h).2.2.2.1⟩,
            ⟨(q.l_dom k x z h).2.2.1, (q.l_dom k x z h).2.2.2.2⟩⟩)
          (fun x hx => q.l_refl k x hkq hx.1 hx.2) (q.l_trans k) (q.l_antisymm k)
          (fun x hx z hz h => by
            have hx' := (p.mem_restr_s (Fm.a y) x).2 ⟨(p.l_dom k x z h).2.1, hq.1 x hx.1⟩
            have hz' := (p.mem_restr_s (Fm.a y) z).2 ⟨(p.l_dom k x z h).2.2.1, hq.1 z hz.1⟩
            have hk' := (p.mem_restr_A (Fm.a y) k).2 ⟨hkp, hka⟩
            exact (hqp.2.2.2.1 k x z hk' hx' hz').2 ⟨h, hka, hq.1 x hx.1, hq.1 z hz.1⟩)
        refine ⟨sl, s1, s2, s3, s4, ?_, fun _ => s5, fun _ => s6⟩
        intro x z h hzk
        rcases lowk k x z hka h hzk with h | h | ⟨w, hxw, hwz⟩
        · exact s5 x z (p.l_ext k x z hkp h hzk)
        · exact s6 x z (q.l_ext k x z hkq h hzk)
        · exact s2 x w z (s6 x w (q.l_ext k x w hkq hxw (lt_trans (p.t_lt hwz) hzk)))
            (s5 w z (p.l_ext k w z hkp hwz hzk))
      · obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := linear_extension_of_partial
          (fun x z => x = z ∨ (p.R2 q u y x z ∧ z < k)) {x : T2 | x ∈ q.s ∧ x < k} (q.l k)
          (fun x => Or.inl rfl)
          (by
            intro x z w hxz hzw
            rcases hxz with hxz | hxz
            · rw [hxz]
              exact hzw
            · rcases hzw with hzw | hzw
              · rw [← hzw]
                exact Or.inr hxz
              · exact Or.inr ⟨tr2' x z w hxz.1 hzw.1, hzw.2⟩)
          (by
            intro x z hxz hzx
            rcases hxz with hxz | hxz
            · exact hxz
            · rcases hzx with hzx | hzx
              · exact hzx.symm
              · exact (ir2' x (tr2' x z x hxz.1 hzx.1)).elim)
          (fun x _ z _ w _ => q.l_trans k x z w) (fun x _ z _ => q.l_antisymm k x z)
          (by
            intro x hx z hz h
            rcases h with h | h
            · rw [← h]
              exact q.l_refl k x hkq hx.1 hx.2
            · exact q.l_ext k x z hkq (ind2q x z hx.1 hz.1 h.1) h.2)
        refine ⟨sl, s1, s2, s3, s4, fun x z h hzk => s5 x z (Or.inr ⟨h, hzk⟩),
          fun h => (hkp h).elim, fun _ x z h => ?_⟩
        exact s6 x ⟨(q.l_dom k x z h).2.1, (q.l_dom k x z h).2.2.2.1⟩ z
          ⟨(q.l_dom k x z h).2.2.1, (q.l_dom k x z h).2.2.2.2⟩ h
    · have hkp : k ∈ p.A := by
        rcases Finset.mem_union.1 hk with h | h
        · exact h
        · exact (hkq h).elim
      obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := linear_extension_of_partial
        (fun x z => x = z ∨ (p.R2 q u y x z ∧ z < k)) {x : T2 | x ∈ p.s ∧ x < k} (p.l k)
        (fun x => Or.inl rfl)
        (by
          intro x z w hxz hzw
          rcases hxz with hxz | hxz
          · rw [hxz]
            exact hzw
          · rcases hzw with hzw | hzw
            · rw [← hzw]
              exact Or.inr hxz
            · exact Or.inr ⟨tr2' x z w hxz.1 hzw.1, hzw.2⟩)
        (by
          intro x z hxz hzx
          rcases hxz with hxz | hxz
          · exact hxz
          · rcases hzx with hzx | hzx
            · exact hzx.symm
            · exact (ir2' x (tr2' x z x hxz.1 hzx.1)).elim)
        (fun x _ z _ w _ => p.l_trans k x z w) (fun x _ z _ => p.l_antisymm k x z)
        (by
          intro x hx z hz h
          rcases h with h | h
          · rw [← h]
            exact p.l_refl k x hkp hx.1 hx.2
          · exact p.l_ext k x z hkp (ind2p x z hx.1 hz.1 h.1) h.2)
      refine ⟨sl, s1, s2, s3, s4, fun x z h hzk => s5 x z (Or.inr ⟨h, hzk⟩),
        fun _ x z h => ?_, fun h => (hkq h).elim⟩
      exact s6 x ⟨(p.l_dom k x z h).2.1, (p.l_dom k x z h).2.2.2.1⟩ z
        ⟨(p.l_dom k x z h).2.2.1, (p.l_dom k x z h).2.2.2.2⟩ h
  choose! sl s1 s2 s3 s4 s5 s6 s7 using E

  have hc : ∀ e ∈ p.c.1 ∪ q.c.1, (e.1, !e.2) ∉ p.c.1 ∪ q.c.1 := by
    intro e he hne
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 hne with hne | hne
      · exact p.c.2 e he hne
      · have hea : e.1.1 ∈ Fm.a y := hq.2.2 (e.1, !e.2) hne
        have he' : e ∈ q.c.1 := hqp.2.2.2.2 ((p.mem_restr_c (Fm.a y) e).2 ⟨he, hea⟩)
        exact q.c.2 e he' hne
    · rcases Finset.mem_union.1 hne with hne | hne
      · have hea : e.1.1 ∈ Fm.a y := hq.2.2 _ he
        have hne' : (e.1, !e.2) ∈ q.c.1 :=
          hqp.2.2.2.2 ((p.mem_restr_c (Fm.a y) (e.1, !e.2)).2 ⟨hne, hea⟩)
        exact q.c.2 e he hne'
      · exact q.c.2 e he hne
  refine ⟨{ s := p.s ∪ q.s
            A := p.A ∪ q.A
            t := p.R2 q u y
            l := fun k x z => k ∈ p.A ∪ q.A ∧ sl k x z ∧ x ∈ p.s ∪ q.s ∧ z ∈ p.s ∪ q.s ∧
              x < k ∧ z < k
            c := ⟨p.c.1 ∪ q.c.1, hc⟩
            t_dom := fun x z h => ⟨Finset.mem_union.2 (dom2 x z h).1,
              Finset.mem_union.2 (dom2 x z h).2⟩
            t_side := side2
            t_trans := tr2'
            t_forest := f2'
            l_dom := fun k x z h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            l_refl := fun k x hk hx hxk => ⟨hk, s1 k hk x, hx, hx, hxk, hxk⟩
            l_trans := fun k x z w h h' => ⟨h.1, s2 k h.1 x z w h.2.1 h'.2.1, h.2.2.1,
              h'.2.2.2.1, h.2.2.2.2.1, h'.2.2.2.2.2⟩
            l_antisymm := fun k x z h h' => s3 k h.1 x z h.2.1 h'.2.1
            l_total := fun k x z hk hx hz hxk hzk => by
              rcases s4 k hk x z with h | h
              · exact Or.inl ⟨hk, h, hx, hz, hxk, hzk⟩
              · exact Or.inr ⟨hk, h, hz, hx, hzk, hxk⟩
            l_ext := fun k x z hk h hzk => ⟨hk, s5 k hk x z h hzk,
              Finset.mem_union.2 (dom2 x z h).1, Finset.mem_union.2 (dom2 x z h).2,
              lt_trans (lt2 x z h) hzk, hzk⟩ }, ?_, ?_, ?_⟩
  · refine ⟨Finset.subset_union_left, Finset.subset_union_left,
      fun x z hx hz => ⟨ind2p x z hx hz, fun h => Or.inl (Or.inl h)⟩, ?_,
      Finset.subset_union_left⟩
    intro k x z hk hx hz
    have hk' : k ∈ p.A ∪ q.A := Finset.mem_union.2 (Or.inl hk)
    constructor
    · intro h
      rcases p.l_total k x z hk hx hz h.2.2.2.2.1 h.2.2.2.2.2 with h' | h'
      · exact h'
      · have hxz : x = z := s3 k hk' x z h.2.1 (s6 k hk' hk z x h')
        rw [← hxz]
        exact p.l_refl k x hk hx h.2.2.2.2.1
    · intro h
      exact ⟨hk', s6 k hk' hk x z h, Finset.mem_union.2 (Or.inl hx),
        Finset.mem_union.2 (Or.inl hz), (p.l_dom k x z h).2.2.2.1, (p.l_dom k x z h).2.2.2.2⟩
  · refine ⟨Finset.subset_union_right, Finset.subset_union_right,
      fun x z hx hz => ⟨ind2q x z hx hz, fun h => Or.inl (Or.inr (Or.inl h))⟩, ?_,
      Finset.subset_union_right⟩
    intro k x z hk hx hz
    have hk' : k ∈ p.A ∪ q.A := Finset.mem_union.2 (Or.inr hk)
    constructor
    · intro h
      rcases q.l_total k x z hk hx hz h.2.2.2.2.1 h.2.2.2.2.2 with h' | h'
      · exact h'
      · have hxz : x = z := s3 k hk' x z h.2.1 (s7 k hk' hk z x h')
        rw [← hxz]
        exact q.l_refl k x hk hx h.2.2.2.2.1
    · intro h
      exact ⟨hk', s7 k hk' hk x z h, Finset.mem_union.2 (Or.inr hx),
        Finset.mem_union.2 (Or.inr hz), (q.l_dom k x z h).2.2.2.1, (q.l_dom k x z h).2.2.2.2⟩
  · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩

end GRestrict

theorem GuessFamily.guess_set (Fm : GuessFamily) (g : Finset T2 → Set T2)
    (hg : ∀ F, (g F).Countable) :
    ∃ y, ∀ F : Finset T2, (↑F : Set T2) ⊆ Fm.a y → g F ⊆ Fm.a y := by
  obtain ⟨y0, _⟩ := Fm.guess (fun _ _ => ∅)
  haveI : Nonempty T2 := ⟨y0⟩
  have h : ∀ F, ∃ e : ℕ → Finset T2, ∀ x ∈ g F, ∃ n, x ∈ e n := by
    intro F
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp (hg F)
    refine ⟨fun n => {f n}, fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hf hx
    exact ⟨n, Finset.mem_singleton.mpr hn.symm⟩
  choose e he using h
  obtain ⟨y, hy⟩ := Fm.guess e
  refine ⟨y, fun F hF x hx => ?_⟩
  obtain ⟨n, hn⟩ := he F x hx
  exact hy F hF n (Finset.mem_coe.mpr hn)

theorem GCond.restr_inside {Fm : GuessFamily} (p : GCond Fm) (a : Set T2) : (p.restr a).inside a :=
  ⟨fun x hx => ((p.mem_restr_s a x).1 hx).2, fun k hk => ((p.mem_restr_A a k).1 hk).2,
    fun e he => ((p.mem_restr_c a e).1 he).2⟩

theorem GCond.add_node_above {Fm : GuessFamily} (p : GCond Fm) (i : T2) (C : Set T2)
    (hi : i ∉ p.s) (hC : ∀ a ∈ C, a ∈ p.s) (hside : ∀ a ∈ C, a ∈ Fm.a i)
    (hdown : ∀ a b, p.t a b → b ∈ C → a ∈ C)
    (hchain : ∀ a ∈ C, ∀ b ∈ C, a = b ∨ p.t a b ∨ p.t b a) :
    ∃ q : GCond Fm, q ≤ p ∧ i ∈ q.s ∧ (∀ a, q.t a i ↔ a ∈ C) ∧ (∀ b, ¬ q.t i b) ∧
      (∀ x ∈ q.s, x = i ∨ x ∈ p.s) ∧ q.A = p.A ∧ q.c = p.c := by
  classical
  refine ⟨{ s := insert i p.s
            A := p.A
            t := fun a b => p.t a b ∨ (a ∈ C ∧ b = i)
            l := fun k a b => p.l k a b ∨ (k ∈ p.A ∧ b = i ∧ i < k ∧ a ∈ insert i p.s ∧ a < k)
            c := p.c
            t_dom := ?_
            t_side := ?_
            t_trans := ?_
            t_forest := ?_
            l_dom := ?_
            l_refl := ?_
            l_trans := ?_
            l_antisymm := ?_
            l_total := ?_
            l_ext := ?_ }, ?_, Finset.mem_insert_self i p.s, ?_, ?_,
            fun x hx => Finset.mem_insert.1 hx, rfl, rfl⟩
  · intro a b h
    rcases h with h | ⟨ha, hb⟩
    · exact ⟨Finset.mem_insert_of_mem (p.t_dom a b h).1,
        Finset.mem_insert_of_mem (p.t_dom a b h).2⟩
    · rw [hb]
      exact ⟨Finset.mem_insert_of_mem (hC a ha), Finset.mem_insert_self i p.s⟩
  · intro a b h
    rcases h with h | ⟨ha, hb⟩
    · exact p.t_side a b h
    · rw [hb]
      exact hside a ha
  · intro a b c h1 h2
    rcases h2 with h2 | ⟨hb, hc⟩
    · rcases h1 with h1 | ⟨_, hb⟩
      · exact Or.inl (p.t_trans a b c h1 h2)
      · rw [hb] at h2
        exact (hi (p.t_dom i c h2).1).elim
    · rcases h1 with h1 | ⟨ha, _⟩
      · exact Or.inr ⟨hdown a b h1 hb, hc⟩
      · exact Or.inr ⟨ha, hc⟩
  · intro a b c h1 h2
    rcases h1 with h1 | ⟨ha, hc⟩
    · rcases h2 with h2 | ⟨_, hc⟩
      · exact (p.t_forest a b c h1 h2).imp id (Or.imp Or.inl Or.inl)
      · rw [hc] at h1
        exact (hi (p.t_dom a i h1).2).elim
    · rcases h2 with h2 | ⟨hb, _⟩
      · rw [hc] at h2
        exact (hi (p.t_dom b i h2).2).elim
      · exact (hchain a ha b hb).imp id (Or.imp Or.inl Or.inl)
  · intro k a b h
    rcases h with h | ⟨hk, hb, hik, ha, hak⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := p.l_dom k a b h
      exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3, h4, h5⟩
    · rw [hb]
      exact ⟨hk, ha, Finset.mem_insert_self i p.s, hak, hik⟩
  · intro k a hk ha hak
    rcases Finset.mem_insert.1 ha with h | h
    · exact Or.inr ⟨hk, h, h ▸ hak, ha, hak⟩
    · exact Or.inl (p.l_refl k a hk h hak)
  · intro k a b c h1 h2
    rcases h2 with h2 | ⟨hk, hc, hik, hb, hbk⟩
    · rcases h1 with h1 | ⟨_, hb, _, _, _⟩
      · exact Or.inl (p.l_trans k a b c h1 h2)
      · rw [hb] at h2
        exact (hi (p.l_dom k i c h2).2.1).elim
    · rcases h1 with h1 | ⟨_, _, _, ha, hak⟩
      · obtain ⟨_, ha, _, hak, _⟩ := p.l_dom k a b h1
        exact Or.inr ⟨hk, hc, hik, Finset.mem_insert_of_mem ha, hak⟩
      · exact Or.inr ⟨hk, hc, hik, ha, hak⟩
  · intro k a b h1 h2
    rcases h1 with h1 | ⟨_, hb, _, _, _⟩
    · rcases h2 with h2 | ⟨_, ha, _, _, _⟩
      · exact p.l_antisymm k a b h1 h2
      · rw [ha] at h1
        exact (hi (p.l_dom k i b h1).2.1).elim
    · rcases h2 with h2 | ⟨_, ha, _, _, _⟩
      · rw [hb] at h2
        exact (hi (p.l_dom k i a h2).2.1).elim
      · exact ha.trans hb.symm
  · intro k a b hk ha hb hak hbk
    rcases Finset.mem_insert.1 hb with h | h
    · exact Or.inl (Or.inr ⟨hk, h, h ▸ hbk, ha, hak⟩)
    · rcases Finset.mem_insert.1 ha with h' | h'
      · exact Or.inr (Or.inr ⟨hk, h', h' ▸ hak, hb, hbk⟩)
      · exact (p.l_total k a b hk h' h hak hbk).imp Or.inl Or.inl
  · intro k a b hk h hbk
    rcases h with h | ⟨ha, hb⟩
    · exact Or.inl (p.l_ext k a b hk h hbk)
    · have hik : i < k := hb ▸ hbk
      exact Or.inr ⟨hk, hb, hik, Finset.mem_insert_of_mem (hC a ha),
        lt_trans (Fm.below i a (hside a ha)) hik⟩
  · refine ⟨Finset.subset_insert i p.s, Finset.Subset.refl _, ?_, ?_, le_refl _⟩
    · intro a b _ hb
      constructor
      · intro h
        rcases h with h | ⟨_, hbi⟩
        · exact h
        · rw [hbi] at hb
          exact (hi hb).elim
      · intro h
        exact Or.inl h
    · intro k a b _ _ hb
      constructor
      · intro h
        rcases h with h | ⟨_, hbi, _, _, _⟩
        · exact h
        · rw [hbi] at hb
          exact (hi hb).elim
      · intro h
        exact Or.inl h
  · intro a
    constructor
    · intro h
      rcases h with h | ⟨ha, _⟩
      · exact (hi (p.t_dom a i h).2).elim
      · exact ha
    · intro ha
      exact Or.inr ⟨ha, rfl⟩
  · intro b h
    rcases h with h | ⟨ha, _⟩
    · exact hi (p.t_dom i b h).1
    · exact hi (hC i ha)

theorem GuessFamily.exists_above (Fm : GuessFamily) (F : Finset T2) :
    ∃ x, (↑F : Set T2) ⊆ Fm.a x := by
  obtain ⟨y, hy⟩ := Fm.guess (fun _ _ => F)
  exact ⟨y, hy ∅ (by intro x hx; exact absurd hx (Finset.notMem_empty x)) 0⟩

theorem GuessFamily.guess_fresh (Fm : GuessFamily) (g : Finset T2 → Set T2)
    (hg : ∀ F, (g F).Countable) :
    ∃ y, (∀ F : Finset T2, (↑F : Set T2) ⊆ Fm.a y → g F ⊆ Fm.a y) ∧
      ∀ F : Finset T2, (↑F : Set T2) ⊆ Fm.a y →
        ∃ x, x ∈ Fm.a y ∧ (↑F : Set T2) ⊆ Fm.a x ∧ x ∉ F := by
  choose x hx using Fm.exists_above
  obtain ⟨y, hy⟩ := Fm.guess_set (fun F => g F ∪ {x F})
    (fun F => (hg F).union (Set.countable_singleton _))
  refine ⟨y, fun F hF z hz => hy F hF (Or.inl hz), fun F hF => ⟨x F, hy F hF (Or.inr rfl), hx F, ?_⟩⟩
  intro hxF
  exact lt_irrefl _ (Fm.below (x F) (x F) (hx F (Finset.mem_coe.mpr hxF)))

theorem GCond.no_ext_step2 {Fm : GuessFamily} (p₀ : GCond Fm)
    (sg : GCond Fm → T2 → T2 → Prop)
    (hmono : ∀ p q i j, q ≤ p → sg p i j → sg q i j)
    (hanti : ∀ p, p ≤ p₀ → ∀ i j, i ≠ j → sg p i j → sg p j i → False)
    (htr : ∀ p, p ≤ p₀ → ∀ i j k, sg p i j → sg p j k → sg p i k)
    (hrel : ∀ p, p ≤ p₀ → ∀ i j, GCond.rel p i j → sg p i j)
    (p q : GCond Fm) (hp : p ≤ p₀) (y u m : T2) (hy : y ∈ p.s)
    (hq : q.inside (Fm.a y)) (hqp : q ≤ p.restr (Fm.a y)) (hu : u ∈ q.s)
    (h1 : ∀ w, p.t w y → q.t w u)
    (h2 : ∀ w, w ∈ p.s → (q.t w u ∨ w = u) → p.t w y)
    (hym : sg p y m) (hmu : sg q m u) : False := by
  obtain ⟨r, hrp, hrq, hr⟩ := p.amalgam q y u hy hq hqp hu h1 h2
  have hr0 : r ≤ p₀ := le_trans hrp hp
  have huy : u ≠ y := ne_of_lt (Fm.below y u (hq.1 u hu))
  have hd := r.t_dom u y hr
  have s1 : sg r u y := hrel r hr0 u y ⟨hd.1, hd.2, Or.inr hr⟩
  have s2 : sg r y u := htr r hr0 y m u (hmono p r y m hrp hym) (hmono q r m u hrq hmu)
  exact hanti r hr0 u y huy s1 s2

theorem GCond.no_ext_core {Fm : GuessFamily} (p₀ : GCond Fm)
    (sg : GCond Fm → T2 → T2 → Prop)
    (hmono : ∀ p q i j, q ≤ p → sg p i j → sg q i j)
    (hanti : ∀ p, p ≤ p₀ → ∀ i j, i ≠ j → sg p i j → sg p j i → False)
    (htr : ∀ p, p ≤ p₀ → ∀ i j k, sg p i j → sg p j k → sg p i k)
    (hrel : ∀ p, p ≤ p₀ → ∀ i j, GCond.rel p i j → sg p i j)
    (y : T2)
    (hclos : ∀ (p' : GCond Fm) (m x' : T2), p'.inside (Fm.a y) → m ∈ Fm.a y → x' ∈ Fm.a y →
      (∃ q u, q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u) →
      ∃ q u, q.inside (Fm.a y) ∧ q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u)
    (hfresh : ∀ F : Finset T2, (↑F : Set T2) ⊆ Fm.a y →
      ∃ x, x ∈ Fm.a y ∧ (↑F : Set T2) ⊆ Fm.a x ∧ x ∉ F)
    (p : GCond Fm) (hp : p ≤ p₀) (m y2 : T2) (hm : m ∈ Fm.a y)
    (hyy : p.t y y2) (hym : sg p y m) (hmy : sg p m y2) : False := by
  have hy : y ∈ p.s := (p.t_dom y y2 hyy).1
  have hy2 : y2 ∈ p.s := (p.t_dom y y2 hyy).2
  have hR := p.restr_le (Fm.a y)
  obtain ⟨x', hx'a, hFx, hx'F⟩ := hfresh (p.restr (Fm.a y)).s
    (fun x hx => ((p.mem_restr_s (Fm.a y) x).1 (Finset.mem_coe.1 hx)).2)
  have hx'p : x' ∉ p.s := fun h => hx'F ((p.mem_restr_s (Fm.a y) x').2 ⟨h, hx'a⟩)
  have hCs : ∀ a, p.t a y → a ∈ (p.restr (Fm.a y)).s := fun a h =>
    (p.mem_restr_s (Fm.a y) a).2 ⟨(p.t_dom a y h).1, p.t_side a y h⟩
  obtain ⟨p', hp'le, hx'p', hp't, hp'n, hp's, hp'A, hp'c⟩ :=
    (p.restr (Fm.a y)).add_node_above x' {w | p.t w y} hx'F hCs
      (fun a ha => hFx (Finset.mem_coe.2 (hCs a ha)))
      (fun a b h hb => by
        have hd := (p.restr (Fm.a y)).t_dom a b h
        exact p.t_trans a b y ((hR.2.2.1 a b hd.1 hd.2).2 h) hb)
      (fun a ha b hb => by
        rcases p.t_forest a b y ha hb with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((hR.2.2.1 a b (hCs a ha) (hCs b hb)).1 h))
        · exact Or.inr (Or.inr ((hR.2.2.1 b a (hCs b hb) (hCs a ha)).1 h)))
  have hp'in : p'.inside (Fm.a y) := by
    refine ⟨fun x hx => ?_, fun k hk => ?_, fun e he => ?_⟩
    · rcases hp's x hx with h | h
      · rw [h]
        exact hx'a
      · exact ((p.mem_restr_s (Fm.a y) x).1 h).2
    · rw [hp'A] at hk
      exact ((p.mem_restr_A (Fm.a y) k).1 hk).2
    · rw [hp'c] at he
      exact ((p.mem_restr_c (Fm.a y) e).1 he).2
  obtain ⟨r, hrp, hrp', hr⟩ := p.amalgam p' y x' hy hp'in hp'le hx'p'
    (fun w h => (hp't w).2 h)
    (fun w hw h => by
      rcases h with h | h
      · exact (hp't w).1 h
      · rw [h] at hw
        exact (hx'p hw).elim)
  have hry : r.t y y2 := (hrp.2.2.1 y y2 hy hy2).2 hyy
  obtain ⟨q, u, hqin, hqle, huq, hxu, hsg⟩ := hclos p' m x' hp'in hm hx'a
    ⟨r, y2, hrp', hrp.1 hy2, Or.inl (r.t_trans x' y y2 hr hry), hmono p r m y2 hrp hmy⟩
  have hmem : ∀ w, w ∈ p.s → w ∈ q.s → w ∈ p'.s := fun w hw hwq =>
    hp'le.1 ((p.mem_restr_s (Fm.a y) w).2 ⟨hw, hqin.1 w hwq⟩)
  have hnos : ∀ w, w ∈ p.s → ¬ q.t x' w := fun w hw h =>
    hp'n w ((hqle.2.2.1 x' w hx'p' (hmem w hw (q.t_dom x' w h).2)).1 h)
  have hpre : ∀ w, w ∈ p.s → q.t w x' → p.t w y := fun w hw h =>
    (hp't w).1 ((hqle.2.2.1 w x' (hmem w hw (q.t_dom w x' h).1) hx'p').1 h)
  refine GCond.no_ext_step2 p₀ sg hmono hanti htr hrel p q hp y u m hy hqin
    (le_trans hqle hp'le) huq ?_ ?_ hym hsg
  · intro w h
    have h1 : p'.t w x' := (hp't w).2 h
    have h2 : q.t w x' := (hqle.2.2.1 w x' (p'.t_dom w x' h1).1 hx'p').2 h1
    rcases hxu with hxu | hxu
    · exact q.t_trans w x' u h2 hxu
    · rw [hxu]
      exact h2
  · intro w hw h
    rcases h with h | h
    · rcases hxu with hxu | hxu
      · rcases q.t_forest w x' u h hxu with h3 | h3 | h3
        · rw [h3] at hw
          exact (hx'p hw).elim
        · exact hpre w hw h3
        · exact (hnos w hw h3).elim
      · rw [hxu] at h
        exact hpre w hw h
    · rcases hxu with hxu | hxu
      · rw [← h] at hxu
        exact (hnos w hw hxu).elim
      · rw [h, hxu] at hw
        exact (hx'p hw).elim

theorem GCond.inside_mono {Fm : GuessFamily} (q : GCond Fm) {a b : Set T2} (h : a ⊆ b)
    (hq : q.inside a) : q.inside b :=
  ⟨fun x hx => h (hq.1 x hx), fun k hk => h (hq.2.1 k hk), fun e he => h (hq.2.2 e he)⟩

theorem GCond.exists_finset_inside {Fm : GuessFamily} (q : GCond Fm) :
    ∃ F : Finset T2, q.inside (↑F : Set T2) ∧ ∀ a : Set T2, q.inside a → (↑F : Set T2) ⊆ a := by
  classical
  refine ⟨q.s ∪ q.A ∪ q.c.1.image (fun e => e.1.1), ⟨fun x hx => ?_, fun k hk => ?_,
    fun e he => ?_⟩, fun a ha x hx => ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hk))
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  · rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ha.1 x h
      · exact ha.2.1 x h
    · obtain ⟨e, he, hex⟩ := Finset.mem_image.1 h
      rw [← hex]
      exact ha.2.2 e he

theorem GCond.add_above {Fm : GuessFamily} (p : GCond Fm) (y : T2) (hy : y ∈ p.s) :
    ∃ (q : GCond Fm) (y' : T2), q ≤ p ∧ y' ∉ p.s ∧ q.t y y' := by
  obtain ⟨y', hy'⟩ := Fm.exists_above p.s
  have hn : y' ∉ p.s := fun h => lt_irrefl y' (Fm.below y' y' (hy' (Finset.mem_coe.2 h)))
  obtain ⟨q, hq, _, hqt, _⟩ := p.add_node_above y' {w | w = y ∨ p.t w y} hn
    (fun a ha => by
      rcases ha with ha | ha
      · rw [ha]
        exact hy
      · exact (p.t_dom a y ha).1)
    (fun a ha => by
      rcases ha with ha | ha
      · rw [ha]
        exact hy' (Finset.mem_coe.2 hy)
      · exact hy' (Finset.mem_coe.2 (p.t_dom a y ha).1))
    (fun a b h hb => by
      rcases hb with hb | hb
      · rw [hb] at h
        exact Or.inr h
      · exact Or.inr (p.t_trans a b y h hb))
    (fun a ha b hb => by
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact Or.inl (ha.trans hb.symm)
        · rw [ha]
          exact Or.inr (Or.inr hb)
      · rcases hb with hb | hb
        · rw [hb]
          exact Or.inr (Or.inl ha)
        · exact p.t_forest a b y ha hb)
  exact ⟨q, y', hq, hn, (hqt y).2 (Or.inl rfl)⟩

theorem GCond.no_ext_of {Fm : GuessFamily} (p₀ : GCond Fm)
    (sg : GCond Fm → T2 → T2 → Prop) (ph : GCond Fm → T2 → ℕ → Prop)
    (hmono : ∀ p q i j, q ≤ p → sg p i j → sg q i j)
    (hanti : ∀ p, p ≤ p₀ → ∀ i j, i ≠ j → sg p i j → sg p j i → False)
    (htr : ∀ p, p ≤ p₀ → ∀ i j k, sg p i j → sg p j k → sg p i k)
    (hrel : ∀ p, p ≤ p₀ → ∀ i j, GCond.rel p i j → sg p i j)
    (hD : ∀ p, p ≤ p₀ → ∀ i j k, i ≠ j → j ≠ k → sg p i j → sg p j k →
      ∃ q, q ≤ p ∧ ∃ m n, m ≠ i ∧ m ≠ k ∧ ph q m n ∧ sg q i m ∧ sg q m k)
    (hE : {m : T2 | ∃ q, q ≤ p₀ ∧ ∃ n, ph q m n}.Countable)
    (hcnt : ∀ F : Finset T2, {q : GCond Fm | q.inside (↑F : Set T2)}.Countable) : False := by
  classical
  have hW : ∀ (p' : GCond Fm) (m x' : T2), ∃ S : Set T2, S.Countable ∧
      ((∃ q u, q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u) →
        ∃ q u, q.inside S ∧ q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u) := by
    intro p' m x'
    by_cases h : ∃ q u, q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u
    · obtain ⟨q, u, hq⟩ := h
      obtain ⟨F, hF, _⟩ := q.exists_finset_inside
      exact ⟨↑F, F.countable_toSet, fun _ => ⟨q, u, hF, hq⟩⟩
    · exact ⟨∅, Set.countable_empty, fun h' => (h h').elim⟩
  choose W hWc hW using hW
  obtain ⟨g, hg⟩ : ∃ g : Finset T2 → Set T2, ∀ F, g F =
      {m : T2 | ∃ q, q ≤ p₀ ∧ ∃ n, ph q m n} ∪
        ⋃ p' ∈ {q : GCond Fm | q.inside (↑F : Set T2)}, ⋃ m ∈ (↑F : Set T2),
          ⋃ x' ∈ (↑F : Set T2), W p' m x' := ⟨_, fun _ => rfl⟩
  have hgc : ∀ F, (g F).Countable := by
    intro F
    rw [hg]
    exact hE.union ((hcnt F).biUnion fun p' _ => F.countable_toSet.biUnion fun m _ =>
      F.countable_toSet.biUnion fun x' _ => hWc p' m x')
  obtain ⟨y, hy1, hy2⟩ := Fm.guess_fresh g hgc
  have hem : (↑(∅ : Finset T2) : Set T2) ⊆ Fm.a y := by
    intro x hx
    exact absurd (Finset.mem_coe.1 hx) (Finset.notMem_empty x)
  have hEy : ∀ m, (∃ q, q ≤ p₀ ∧ ∃ n, ph q m n) → m ∈ Fm.a y := by
    intro m h
    refine hy1 ∅ hem ?_
    rw [hg]
    exact Or.inl h
  have hclos : ∀ (p' : GCond Fm) (m x' : T2), p'.inside (Fm.a y) → m ∈ Fm.a y →
      x' ∈ Fm.a y → (∃ q u, q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u) →
      ∃ q u, q.inside (Fm.a y) ∧ q ≤ p' ∧ u ∈ q.s ∧ (q.t x' u ∨ u = x') ∧ sg q m u := by
    intro p' m x' hp' hm hx' hex
    obtain ⟨F0, hF0, hF0min⟩ := p'.exists_finset_inside
    have hF : (↑(insert m (insert x' F0)) : Set T2) ⊆ Fm.a y := by
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with h | h
      · rw [h]
        exact hm
      · rcases Finset.mem_insert.1 h with h | h
        · rw [h]
          exact hx'
        · exact hF0min _ hp' (Finset.mem_coe.2 h)
    obtain ⟨q, u, hq, hrest⟩ := hW p' m x' hex
    refine ⟨q, u, q.inside_mono (fun z hz => hy1 _ hF ?_) hq, hrest⟩
    rw [hg]
    refine Or.inr (Set.mem_biUnion (x := p') ?_ (Set.mem_biUnion (x := m) ?_
      (Set.mem_biUnion (x := x') ?_ hz)))
    · exact p'.inside_mono (fun z hz => Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_coe.1 hz)))) hF0
    · exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨p1, hp1, hy_p1⟩ := p₀.add_node y
  obtain ⟨p2, y', hp2, hy'1, hyy'⟩ := p1.add_above y hy_p1
  have hy'2 := (p2.t_dom y y' hyy').2
  obtain ⟨p3, y'', hp3, hy''2, hy'y''⟩ := p2.add_above y' hy'2
  have h30 : p3 ≤ p₀ := le_trans hp3 (le_trans hp2 hp1)
  have hd3 := p3.t_dom y' y'' hy'y''
  have hy3 : y ∈ p3.s := hp3.1 (p2.t_dom y y' hyy').1
  have hyy'3 : p3.t y y' := (hp3.2.2.1 y y' (p2.t_dom y y' hyy').1 hy'2).2 hyy'
  have hne1 : y ≠ y' := by
    intro h
    rw [← h] at hy'1
    exact hy'1 hy_p1
  have hne2 : y' ≠ y'' := by
    intro h
    rw [← h] at hy''2
    exact hy''2 hy'2
  obtain ⟨q, hq, m, n, _, _, hph, hs1, hs2⟩ := hD p3 h30 y y' y'' hne1 hne2
    (hrel p3 h30 y y' ⟨hy3, hd3.1, Or.inr hyy'3⟩)
    (hrel p3 h30 y' y'' ⟨hd3.1, hd3.2, Or.inr hy'y''⟩)
  have hq0 : q ≤ p₀ := le_trans hq h30
  have hm : m ∈ Fm.a y := hEy m ⟨q, hq0, n, hph⟩
  have hqt : q.t y y'' := (hq.2.2.1 y y'' hy3 hd3.2).2 (p3.t_trans y y' y'' hyy'3 hy'y'')
  exact GCond.no_ext_core p₀ sg hmono hanti htr hrel y hclos hy2 q hq0 m y'' hm hqt hs1 hs2

theorem countable_labelled {P : Type} [Preorder P]
    (hccc : ∀ (ι : Type) (p : ι → P), (∀ i j, i ≠ j → ¬ ∃ r, r ≤ p i ∧ r ≤ p j) → Countable ι)
    (p₀ : P) (ph : P → T2 → ℕ → Prop)
    (hph : ∀ p q i n, q ≤ p → ph p i n → ph q i n)
    (hinj : ∀ p, p ≤ p₀ → ∀ i j n, i ≠ j → ph p i n → ph p j n → False) :
    {m : T2 | ∃ q, q ≤ p₀ ∧ ∃ n, ph q m n}.Countable := by
  have h : ∀ n, {m : T2 | ∃ q, q ≤ p₀ ∧ ph q m n}.Countable := by
    intro n
    have hex : ∀ m : ↥{m : T2 | ∃ q, q ≤ p₀ ∧ ph q m n}, ∃ q, q ≤ p₀ ∧ ph q m.1 n :=
      fun m => m.2
    choose f hf using hex
    have hc : Countable ↥{m : T2 | ∃ q, q ≤ p₀ ∧ ph q m n} := by
      refine hccc _ f ?_
      rintro i j hij ⟨r, hr1, hr2⟩
      exact hinj r (le_trans hr1 (hf i).1) i.1 j.1 n (fun h => hij (Subtype.ext h))
        (hph _ r i.1 n hr1 (hf i).2) (hph _ r j.1 n hr2 (hf j).2)
    exact Set.countable_coe_iff.mp hc
  have he : {m : T2 | ∃ q, q ≤ p₀ ∧ ∃ n, ph q m n} =
      ⋃ n, {m : T2 | ∃ q, q ≤ p₀ ∧ ph q m n} := by
    ext m
    constructor
    · rintro ⟨q, hq, n, h⟩
      exact Set.mem_iUnion.2 ⟨n, q, hq, h⟩
    · intro hm
      obtain ⟨n, q, hq, h⟩ := Set.mem_iUnion.1 hm
      exact ⟨q, hq, n, h⟩
  rw [he]
  exact Set.countable_iUnion h

theorem GCond.ext' {Fm : GuessFamily} (p q : GCond Fm) (hs : p.s = q.s) (hA : p.A = q.A)
    (ht : p.t = q.t) (hl : p.l = q.l) (hc : p.c = q.c) : p = q := by
  cases p
  cases q
  simp only [GCond.mk.injEq]
  exact ⟨hs, hA, ht, hl, hc⟩

theorem GCond.countable_inside {Fm : GuessFamily} (F : Finset T2) :
    {q : GCond Fm | q.inside (↑F : Set T2)}.Countable := by
  have hF : (↑F : Set T2).Countable := F.countable_toSet
  have hc : {e : (T2 × ℕ) × Bool | e.1.1 ∈ (↑F : Set T2)}.Countable := by
    have h : {e : (T2 × ℕ) × Bool | e.1.1 ∈ (↑F : Set T2)} ⊆
        ((↑F : Set T2) ×ˢ (Set.univ : Set ℕ)) ×ˢ (Set.univ : Set Bool) :=
      fun e he => ⟨⟨he, Set.mem_univ _⟩, Set.mem_univ _⟩
    exact ((hF.prod Set.countable_univ).prod Set.countable_univ).mono h
  have h1 := Set.countable_ofPred_finite_subset hF
  have h2 := Set.countable_ofPred_finite_subset (hF.prod hF)
  have h3 := Set.countable_ofPred_finite_subset (hF.prod (hF.prod hF))
  have h5 := Set.countable_ofPred_finite_subset hc
  refine Set.MapsTo.countable_of_injOn
    (f := fun q : GCond Fm => (((↑q.s : Set T2), (↑q.A : Set T2)),
      (({ab : T2 × T2 | q.t ab.1 ab.2}, {kab : T2 × T2 × T2 | q.l kab.1 kab.2.1 kab.2.2}),
      (↑q.c.1 : Set ((T2 × ℕ) × Bool)))))
    ?_ ?_ ((h1.prod h1).prod ((h2.prod h3).prod h5))
  · intro q hq
    have sub_t : {ab : T2 × T2 | q.t ab.1 ab.2} ⊆ (↑F : Set T2) ×ˢ (↑F : Set T2) :=
      fun ab h => ⟨hq.1 _ (q.t_dom _ _ h).1, hq.1 _ (q.t_dom _ _ h).2⟩
    have sub_l : {kab : T2 × T2 × T2 | q.l kab.1 kab.2.1 kab.2.2} ⊆
        (↑F : Set T2) ×ˢ ((↑F : Set T2) ×ˢ (↑F : Set T2)) := fun kab h =>
      ⟨hq.2.1 _ (q.l_dom _ _ _ h).1, ⟨hq.1 _ (q.l_dom _ _ _ h).2.1,
        hq.1 _ (q.l_dom _ _ _ h).2.2.1⟩⟩
    exact ⟨⟨⟨q.s.finite_toSet, fun x hx => hq.1 x (Finset.mem_coe.1 hx)⟩,
        ⟨q.A.finite_toSet, fun x hx => hq.2.1 x (Finset.mem_coe.1 hx)⟩⟩,
      ⟨⟨(F.finite_toSet.prod F.finite_toSet).subset sub_t, sub_t⟩,
        ⟨(F.finite_toSet.prod (F.finite_toSet.prod F.finite_toSet)).subset sub_l, sub_l⟩⟩,
      ⟨q.c.1.finite_toSet, fun e he => hq.2.2 e (Finset.mem_coe.1 he)⟩⟩
  · intro p _ q _ h
    have e1 : (↑p.s : Set T2) = ↑q.s := congrArg (fun z => z.1.1) h
    have e2 : (↑p.A : Set T2) = ↑q.A := congrArg (fun z => z.1.2) h
    have e3 : {ab : T2 × T2 | p.t ab.1 ab.2} = {ab : T2 × T2 | q.t ab.1 ab.2} :=
      congrArg (fun z => z.2.1.1) h
    have e4 : {kab : T2 × T2 × T2 | p.l kab.1 kab.2.1 kab.2.2} =
        {kab : T2 × T2 × T2 | q.l kab.1 kab.2.1 kab.2.2} := congrArg (fun z => z.2.1.2) h
    have e5 : (↑p.c.1 : Set ((T2 × ℕ) × Bool)) = ↑q.c.1 := congrArg (fun z => z.2.2) h
    refine GCond.ext' p q (Finset.coe_injective e1) (Finset.coe_injective e2) ?_ ?_
      (Subtype.ext (Finset.coe_injective e5))
    · funext a b
      exact propext (Set.ext_iff.1 e3 (a, b))
    · funext k a b
      exact propext (Set.ext_iff.1 e4 (k, a, b))

theorem GCond.no_ext {Fm : GuessFamily}
    (hccc : ∀ (ι : Type) (p : ι → GCond Fm),
      (∀ i j, i ≠ j → ¬ ∃ r, r ≤ p i ∧ r ≤ p j) → Countable ι)
    (p₀ : GCond Fm) (sg : GCond Fm → T2 → T2 → Prop) (ph : GCond Fm → T2 → ℕ → Prop)
    (h1 : ∀ p q i j, q ≤ p → sg p i j → sg q i j)
    (h2 : ∀ p q i n, q ≤ p → ph p i n → ph q i n)
    (h3 : ∀ p, p ≤ p₀ → ∀ i j, i ≠ j → sg p i j → sg p j i → False)
    (h4 : ∀ p, p ≤ p₀ → ∀ i j k, sg p i j → sg p j k → sg p i k)
    (h5 : ∀ p, p ≤ p₀ → ∀ i j, GCond.rel p i j → sg p i j)
    (h6 : ∀ p, p ≤ p₀ → ∀ i j n, i ≠ j → ph p i n → ph p j n → False)
    (h7 : ∀ p, p ≤ p₀ → ∀ i j k, i ≠ j → j ≠ k → sg p i j → sg p j k →
      ∃ q, q ≤ p ∧ ∃ m n, m ≠ i ∧ m ≠ k ∧ ph q m n ∧ sg q i m ∧ sg q m k) : False :=
  GCond.no_ext_of p₀ sg ph h1 h3 h4 h5 h7 (countable_labelled hccc p₀ ph h2 h6)
    (fun F => GCond.countable_inside F)

theorem Cond.exists_diff (p : Cond (T2 × ℕ)) (i j : T2) (hij : i ≠ j) :
    ∃ q : Cond (T2 × ℕ), q ≤ p ∧ ∃ n, ((i, n), true) ∈ q.1 ∧ ((j, n), false) ∈ q.1 := by
  classical
  have hfresh : ∃ n : ℕ, ∀ a ∈ p.1, a.1.2 ≠ n := by
    refine ⟨(p.1.image (fun a : (T2 × ℕ) × Bool => a.1.2)).sup id + 1, fun a ha heq => ?_⟩
    have h1 : id a.1.2 ≤ (p.1.image (fun a : (T2 × ℕ) × Bool => a.1.2)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ha)
    simp only [id] at h1
    omega
  obtain ⟨n, hn⟩ := hfresh
  have hq : ∀ a ∈ p.1 ∪ {((i, n), true), ((j, n), false)},
      (a.1, !a.2) ∉ p.1 ∪ {((i, n), true), ((j, n), false)} := by
    intro a ha hca
    rw [Finset.mem_union] at ha hca
    rcases ha with ha | ha
    · rcases hca with hca | hca
      · exact p.2 a ha hca
      · have h3 : a.1.2 = n := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hca
          rcases hca with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
        exact hn a ha h3
    · have ha' : a = ((i, n), true) ∨ a = ((j, n), false) := by simpa using ha
      rcases ha' with rfl | rfl
      · rcases hca with hca | hca
        · exact hn _ hca rfl
        · simp at hca <;> first | exact hij hca | exact hij hca.symm
      · rcases hca with hca | hca
        · exact hn _ hca rfl
        · simp at hca <;> first | exact hij hca | exact hij hca.symm
  exact ⟨⟨p.1 ∪ {((i, n), true), ((j, n), false)}, hq⟩, Finset.subset_union_left, n,
    Finset.mem_union_right _ (by simp), Finset.mem_union_right _ (by simp)⟩

theorem GCond.bit_diff {Fm : GuessFamily} (p : GCond Fm) (i j : T2) (hij : i ≠ j) :
    ∃ q, q ≤ p ∧ ∃ n, (GCond.bit q i n true ∧ GCond.bit q j n false) ∨
      (GCond.bit q i n false ∧ GCond.bit q j n true) := by
  obtain ⟨c, hc, n, h1, h2⟩ := Cond.exists_diff p.c i j hij
  exact ⟨{ p with c := c }, ⟨Finset.Subset.refl _, Finset.Subset.refl _,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl, hc⟩, n, Or.inl ⟨h1, h2⟩⟩

theorem GCond.add_k {Fm : GuessFamily} (p : GCond Fm) (k : T2) :
    ∃ q : GCond Fm, q ≤ p ∧ k ∈ q.A := by
  classical
  by_cases hk : k ∈ p.A
  · exact ⟨p, le_refl p, hk⟩
  · obtain ⟨sl, s1, s2, s3, s4, s5, _⟩ := linear_extension_of_partial
      (fun a b => a = b ∨ p.t a b) (∅ : Set T2) (fun _ _ => False)
      (fun a => Or.inl rfl)
      (fun a b c h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (p.t_trans a b c h1 h2))
      (fun a b h1 h2 => by
        rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · exact h2.symm
          · exact (p.t_irrefl a (p.t_trans a b a h1 h2)).elim)
      (fun a ha => False.elim ha)
      (fun a ha => False.elim ha)
      (fun a ha => False.elim ha)
    refine ⟨{ s := p.s
              A := insert k p.A
              t := p.t
              l := fun k' a b => p.l k' a b ∨
                (k' = k ∧ a ∈ p.s ∧ b ∈ p.s ∧ a < k ∧ b < k ∧ sl a b)
              c := p.c
              t_dom := p.t_dom
              t_side := p.t_side
              t_trans := p.t_trans
              t_forest := p.t_forest
              l_dom := ?_
              l_refl := ?_
              l_trans := ?_
              l_antisymm := ?_
              l_total := ?_
              l_ext := ?_ }, ?_, Finset.mem_insert_self k p.A⟩
    · intro k' a b h
      rcases h with h | ⟨hk', ha, hb, hak, hbk, _⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := p.l_dom k' a b h
        exact ⟨Finset.mem_insert_of_mem h1, h2, h3, h4, h5⟩
      · rw [hk']
        exact ⟨Finset.mem_insert_self k p.A, ha, hb, hak, hbk⟩
    · intro k' a hk' ha hak
      rcases Finset.mem_insert.1 hk' with h | h
      · rw [h] at hak
        exact Or.inr ⟨h, ha, ha, hak, hak, s1 a⟩
      · exact Or.inl (p.l_refl k' a h ha hak)
    · intro k' a b c h1 h2
      rcases h1 with h1 | ⟨hk1, ha, _, hak, _, h1⟩
      · rcases h2 with h2 | ⟨hk2, _, _, _, _, _⟩
        · exact Or.inl (p.l_trans k' a b c h1 h2)
        · rw [hk2] at h1
          exact (hk (p.l_dom k a b h1).1).elim
      · rcases h2 with h2 | ⟨_, _, hc, _, hck, h2⟩
        · rw [hk1] at h2
          exact (hk (p.l_dom k b c h2).1).elim
        · exact Or.inr ⟨hk1, ha, hc, hak, hck, s2 a b c h1 h2⟩
    · intro k' a b h1 h2
      rcases h1 with h1 | ⟨hk1, _, _, _, _, h1⟩
      · rcases h2 with h2 | ⟨hk2, _, _, _, _, _⟩
        · exact p.l_antisymm k' a b h1 h2
        · rw [hk2] at h1
          exact (hk (p.l_dom k a b h1).1).elim
      · rcases h2 with h2 | ⟨_, _, _, _, _, h2⟩
        · rw [hk1] at h2
          exact (hk (p.l_dom k b a h2).1).elim
        · exact s3 a b h1 h2
    · intro k' a b hk' ha hb hak hbk
      rcases Finset.mem_insert.1 hk' with h | h
      · rw [h] at hak hbk
        exact (s4 a b).imp (fun h' => Or.inr ⟨h, ha, hb, hak, hbk, h'⟩)
          (fun h' => Or.inr ⟨h, hb, ha, hbk, hak, h'⟩)
      · exact (p.l_total k' a b h ha hb hak hbk).imp Or.inl Or.inl
    · intro k' a b hk' h hbk
      rcases Finset.mem_insert.1 hk' with h' | h'
      · rw [h'] at hbk
        exact Or.inr ⟨h', (p.t_dom a b h).1, (p.t_dom a b h).2, lt_trans (p.t_lt h) hbk, hbk,
          s5 a b (Or.inr h)⟩
      · exact Or.inl (p.l_ext k' a b h' h hbk)
    · refine ⟨Finset.Subset.refl _, Finset.subset_insert k p.A, fun _ _ _ _ => Iff.rfl, ?_,
        le_refl _⟩
      intro k' a b hk' _ _
      constructor
      · intro h
        rcases h with h | ⟨hk1, _⟩
        · exact h
        · rw [hk1] at hk'
          exact (hk hk').elim
      · intro h
        exact Or.inl h

theorem GCond.add_k_nodes {Fm : GuessFamily} (p : GCond Fm) (k i j : T2) :
    ∃ q : GCond Fm, q ≤ p ∧ k ∈ q.A ∧ i ∈ q.s ∧ j ∈ q.s := by
  obtain ⟨q1, h1, hk⟩ := p.add_k k
  obtain ⟨q2, h2, hi⟩ := q1.add_node i
  obtain ⟨q3, h3, hj⟩ := q2.add_node j
  exact ⟨q3, le_trans h3 (le_trans h2 h1), h3.2.1 (h2.2.1 hk), h3.1 hi, hj⟩

theorem GCond.lin_refl {Fm : GuessFamily} (k : T2) (p : GCond Fm) (i : {j // j < k}) :
    ∃ q, q ≤ p ∧ GCond.lin k q i i := by
  obtain ⟨q, hq, hk, hi, _⟩ := p.add_k_nodes k i.1 i.1
  exact ⟨q, hq, q.l_refl k i.1 hk hi i.2⟩

theorem GCond.lin_total {Fm : GuessFamily} (k : T2) (p : GCond Fm) (i j : {j // j < k}) :
    ∃ q, q ≤ p ∧ (GCond.lin k q i j ∨ GCond.lin k q j i) := by
  obtain ⟨q, hq, hk, hi, hj⟩ := p.add_k_nodes k i.1 j.1
  exact ⟨q, hq, q.l_total k i.1 j.1 hk hi hj i.2 j.2⟩

theorem GCond.lin_ext {Fm : GuessFamily} (k : T2) (p : GCond Fm) (i j : {j // j < k})
    (h : GCond.rel p i.1 j.1) : ∃ q, q ≤ p ∧ GCond.lin k q i j := by
  obtain ⟨q, hq, hk⟩ := p.add_k k
  obtain ⟨hi, hj, h⟩ := h
  rcases h with h | h
  · refine ⟨q, hq, ?_⟩
    have hij : i = j := Subtype.ext h
    rw [hij]
    exact q.l_refl k j.1 hk (hq.1 hj) j.2
  · exact ⟨q, hq, q.l_ext k i.1 j.1 hk ((hq.2.2.1 i.1 j.1 hi hj).2 h) j.2⟩

theorem GCond.insert_node {Fm : GuessFamily} (p : GCond Fm) (i : T2) (D : T2 → T2 → Prop)
    (hi : i ∉ p.s) (hD : ∀ k a b, p.l k a b → D k b → D k a) :
    ∃ q : GCond Fm, q ≤ p ∧ i ∈ q.s ∧
      (∀ k a, k ∈ p.A → i < k → a ∈ p.s → a < k → D k a → q.l k a i) ∧
      (∀ k a, k ∈ p.A → i < k → a ∈ p.s → a < k → ¬ D k a → q.l k i a) := by
  classical
  refine ⟨{ s := insert i p.s
            A := p.A
            t := p.t
            l := fun k a b => p.l k a b ∨ (k ∈ p.A ∧ i < k ∧
              ((a = i ∧ b = i) ∨ (b = i ∧ a ∈ p.s ∧ a < k ∧ D k a) ∨
                (a = i ∧ b ∈ p.s ∧ b < k ∧ ¬ D k b)))
            c := p.c
            t_dom := fun a b h => ⟨Finset.mem_insert_of_mem (p.t_dom a b h).1,
              Finset.mem_insert_of_mem (p.t_dom a b h).2⟩
            t_side := p.t_side
            t_trans := p.t_trans
            t_forest := p.t_forest
            l_dom := ?_
            l_refl := ?_
            l_trans := ?_
            l_antisymm := ?_
            l_total := ?_
            l_ext := ?_ }, ?_, Finset.mem_insert_self i p.s, ?_, ?_⟩
  · intro k a b h
    rcases h with h | ⟨hk, hik, h⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := p.l_dom k a b h
      exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3, h4, h5⟩
    · rcases h with ⟨ha, hb⟩ | ⟨hb, ha, hak, _⟩ | ⟨ha, hb, hbk, _⟩
      · rw [ha, hb]
        exact ⟨hk, Finset.mem_insert_self i p.s, Finset.mem_insert_self i p.s, hik, hik⟩
      · rw [hb]
        exact ⟨hk, Finset.mem_insert_of_mem ha, Finset.mem_insert_self i p.s, hak, hik⟩
      · rw [ha]
        exact ⟨hk, Finset.mem_insert_self i p.s, Finset.mem_insert_of_mem hb, hik, hbk⟩
  · intro k a hk ha hak
    rcases Finset.mem_insert.1 ha with h | h
    · rw [h] at hak
      exact Or.inr ⟨hk, hak, Or.inl ⟨h, h⟩⟩
    · exact Or.inl (p.l_refl k a hk h hak)
  · intro k a b c h1 h2
    rcases h1 with h1 | ⟨hk, hik, h1⟩
    · have hbs := (p.l_dom k a b h1).2.2.1
      rcases h2 with h2 | ⟨hk2, hik2, h2⟩
      · exact Or.inl (p.l_trans k a b c h1 h2)
      · rcases h2 with ⟨hb, _⟩ | ⟨hc, _, _, hDb⟩ | ⟨hb, _⟩
        · rw [hb] at hbs
          exact (hi hbs).elim
        · obtain ⟨_, has, _, hak, _⟩ := p.l_dom k a b h1
          exact Or.inr ⟨hk2, hik2, Or.inr (Or.inl ⟨hc, has, hak, hD k a b h1 hDb⟩)⟩
        · rw [hb] at hbs
          exact (hi hbs).elim
    · rcases h1 with ⟨ha, hb⟩ | ⟨hb, has, hak, hDa⟩ | ⟨ha, hbs, hbk, hDb⟩
      · have hab : a = b := ha.trans hb.symm
        rw [hab]
        exact h2
      · rcases h2 with h2 | ⟨_, _, h2⟩
        · have hbs := (p.l_dom k b c h2).2.1
          rw [hb] at hbs
          exact (hi hbs).elim
        · rcases h2 with ⟨_, hc⟩ | ⟨_, hbs, _, _⟩ | ⟨_, hcs, hck, hDc⟩
          · exact Or.inr ⟨hk, hik, Or.inr (Or.inl ⟨hc, has, hak, hDa⟩)⟩
          · rw [hb] at hbs
            exact (hi hbs).elim
          · rcases p.l_total k a c hk has hcs hak hck with h | h
            · exact Or.inl h
            · exact (hDc (hD k c a h hDa)).elim
      · rcases h2 with h2 | ⟨_, _, h2⟩
        · obtain ⟨_, _, hcs, _, hck⟩ := p.l_dom k b c h2
          exact Or.inr ⟨hk, hik, Or.inr (Or.inr ⟨ha, hcs, hck,
            fun hDc => hDb (hD k b c h2 hDc)⟩)⟩
        · rcases h2 with ⟨hb, _⟩ | ⟨_, _, _, hDb'⟩ | ⟨hb, _⟩
          · rw [hb] at hbs
            exact (hi hbs).elim
          · exact (hDb hDb').elim
          · rw [hb] at hbs
            exact (hi hbs).elim
  · intro k a b h1 h2
    rcases h1 with h1 | ⟨_, _, h1⟩
    · have has := (p.l_dom k a b h1).2.1
      have hbs := (p.l_dom k a b h1).2.2.1
      rcases h2 with h2 | ⟨_, _, h2⟩
      · exact p.l_antisymm k a b h1 h2
      · rcases h2 with ⟨hb, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
        · rw [hb] at hbs
          exact (hi hbs).elim
        · rw [ha] at has
          exact (hi has).elim
        · rw [hb] at hbs
          exact (hi hbs).elim
    · rcases h1 with ⟨ha, hb⟩ | ⟨hb, has, _, hDa⟩ | ⟨ha, hbs, _, hDb⟩
      · exact ha.trans hb.symm
      · rcases h2 with h2 | ⟨_, _, h2⟩
        · have hbs := (p.l_dom k b a h2).2.1
          rw [hb] at hbs
          exact (hi hbs).elim
        · rcases h2 with ⟨_, ha⟩ | ⟨ha, _⟩ | ⟨_, _, _, hnD⟩
          · exact ha.trans hb.symm
          · rw [ha] at has
            exact (hi has).elim
          · exact (hnD hDa).elim
      · rcases h2 with h2 | ⟨_, _, h2⟩
        · have has := (p.l_dom k b a h2).2.2.1
          rw [ha] at has
          exact (hi has).elim
        · rcases h2 with ⟨hb, _⟩ | ⟨_, _, _, hDb'⟩ | ⟨hb, _⟩
          · rw [hb] at hbs
            exact (hi hbs).elim
          · exact (hDb hDb').elim
          · rw [hb] at hbs
            exact (hi hbs).elim
  · intro k a b hk ha hb hak hbk
    rcases Finset.mem_insert.1 ha with ha' | ha'
    · have hik : i < k := by
        rw [← ha']
        exact hak
      rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact Or.inl (Or.inr ⟨hk, hik, Or.inl ⟨ha', hb'⟩⟩)
      · by_cases hDb : D k b
        · exact Or.inr (Or.inr ⟨hk, hik, Or.inr (Or.inl ⟨ha', hb', hbk, hDb⟩)⟩)
        · exact Or.inl (Or.inr ⟨hk, hik, Or.inr (Or.inr ⟨ha', hb', hbk, hDb⟩)⟩)
    · rcases Finset.mem_insert.1 hb with hb' | hb'
      · have hik : i < k := by
          rw [← hb']
          exact hbk
        by_cases hDa : D k a
        · exact Or.inl (Or.inr ⟨hk, hik, Or.inr (Or.inl ⟨hb', ha', hak, hDa⟩)⟩)
        · exact Or.inr (Or.inr ⟨hk, hik, Or.inr (Or.inr ⟨hb', ha', hak, hDa⟩)⟩)
      · exact (p.l_total k a b hk ha' hb' hak hbk).imp Or.inl Or.inl
  · intro k a b hk h hbk
    exact Or.inl (p.l_ext k a b hk h hbk)
  · refine ⟨Finset.subset_insert i p.s, Finset.Subset.refl _, fun _ _ _ _ => Iff.rfl, ?_,
      le_refl _⟩
    intro k a b _ ha hb
    constructor
    · intro h
      rcases h with h | ⟨_, _, h⟩
      · exact h
      · rcases h with ⟨ha', _⟩ | ⟨hb', _⟩ | ⟨ha', _⟩
        · rw [ha'] at ha
          exact (hi ha).elim
        · rw [hb'] at hb
          exact (hi hb).elim
        · rw [ha'] at ha
          exact (hi ha).elim
    · intro h
      exact Or.inl h
  · intro k a hk hik ha hak hDa
    exact Or.inr ⟨hk, hik, Or.inr (Or.inl ⟨rfl, ha, hak, hDa⟩)⟩
  · intro k a hk hik ha hak hDa
    exact Or.inr ⟨hk, hik, Or.inr (Or.inr ⟨rfl, ha, hak, hDa⟩)⟩

theorem exists_dns_set (k : T2) : ∃ S : Set {j // j < k}, S.Countable ∧
    ({j // j < k} → Nonempty S) ∧
    (S = Set.univ ∨ ∀ F : Finset T2, ∃ c ∈ S, c.1 ∉ F) := by
  by_cases h : Countable {j // j < k}
  · exact ⟨Set.univ, Set.countable_univ, fun j => ⟨⟨j, Set.mem_univ j⟩⟩, Or.inl rfl⟩
  · haveI : Infinite {j // j < k} :=
      not_finite_iff_infinite.mp (fun hf => h (Finite.to_countable))
    refine ⟨Set.range (Infinite.natEmbedding {j // j < k}), Set.countable_range _,
      fun _ => ⟨⟨_, Set.mem_range_self 0⟩⟩, Or.inr (fun F => ?_)⟩
    have hinj : Function.Injective
        (fun n : ℕ => (Infinite.natEmbedding {j // j < k} n).1) := fun m n hmn =>
      (Infinite.natEmbedding {j // j < k}).injective (Subtype.ext hmn)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset F
    exact ⟨_, Set.mem_range_self n, hn⟩

theorem GCond.exists_dns (Fm : GuessFamily) : ∃ dns : (k : T2) → Set {j // j < k},
    (∀ k, (dns k).Countable) ∧ (∀ k, {j // j < k} → Nonempty (dns k)) ∧
    (∀ (k : T2) (p : GCond Fm) (l x : {j // j < k}), l ≠ x → GCond.lin k p l x →
      ∃ q, q ≤ p ∧ ∃ c ∈ dns k, c ≠ l ∧ GCond.lin k q l c) ∧
    (∀ (k : T2) (p : GCond Fm) (x u : {j // j < k}), x ≠ u → GCond.lin k p x u →
      ∃ q, q ≤ p ∧ ∃ c ∈ dns k, c ≠ u ∧ GCond.lin k q c u) ∧
    (∀ (k : T2) (p : GCond Fm) (l x u : {j // j < k}), l ≠ x → x ≠ u →
      GCond.lin k p l x → GCond.lin k p x u →
      ∃ q, q ≤ p ∧ ∃ c ∈ dns k, c ≠ l ∧ c ≠ u ∧ GCond.lin k q l c ∧ GCond.lin k q c u) := by
  choose S hS1 hS2 hS3 using exists_dns_set
  refine ⟨S, hS1, hS2, ?_, ?_, ?_⟩
  · intro k p l x hlx h
    rcases hS3 k with huniv | hfresh
    · refine ⟨p, le_refl p, x, ?_, hlx.symm, h⟩
      rw [huniv]
      exact Set.mem_univ x
    · obtain ⟨c, hcS, hc⟩ := hfresh p.s
      obtain ⟨hk, hl, _, _, _⟩ := p.l_dom k l.1 x.1 h
      obtain ⟨q, hq, _, h1, _⟩ := p.insert_node c.1 (fun k' a => k' ≠ k ∨ p.l k a l.1) hc
        (fun k' a b hab hDb => by
          rcases hDb with hDb | hDb
          · exact Or.inl hDb
          · by_cases hk' : k' = k
            · rw [hk'] at hab
              exact Or.inr (p.l_trans k a b l.1 hab hDb)
            · exact Or.inl hk')
      refine ⟨q, hq, c, hcS, ?_, h1 k l.1 hk c.2 hl l.2 (Or.inr (p.l_refl k l.1 hk hl l.2))⟩
      intro hcl
      rw [hcl] at hc
      exact hc hl
  · intro k p x u hxu h
    rcases hS3 k with huniv | hfresh
    · refine ⟨p, le_refl p, x, ?_, hxu, h⟩
      rw [huniv]
      exact Set.mem_univ x
    · obtain ⟨c, hcS, hc⟩ := hfresh p.s
      obtain ⟨hk, _, hu, _, _⟩ := p.l_dom k x.1 u.1 h
      obtain ⟨q, hq, _, _, h2⟩ := p.insert_node c.1 (fun k' _ => k' ≠ k) hc
        (fun k' a b _ hDb => hDb)
      refine ⟨q, hq, c, hcS, ?_, h2 k u.1 hk c.2 hu u.2 (fun hne => hne rfl)⟩
      intro hcu
      rw [hcu] at hc
      exact hc hu
  · intro k p l x u hlx hxu h1 h2
    rcases hS3 k with huniv | hfresh
    · refine ⟨p, le_refl p, x, ?_, hlx.symm, hxu, h1, h2⟩
      rw [huniv]
      exact Set.mem_univ x
    · obtain ⟨c, hcS, hc⟩ := hfresh p.s
      obtain ⟨hk, hl, _, _, _⟩ := p.l_dom k l.1 x.1 h1
      obtain ⟨_, _, hu, _, _⟩ := p.l_dom k x.1 u.1 h2
      obtain ⟨q, hq, _, g1, g2⟩ := p.insert_node c.1 (fun k' a => k' ≠ k ∨ p.l k a l.1) hc
        (fun k' a b hab hDb => by
          rcases hDb with hDb | hDb
          · exact Or.inl hDb
          · by_cases hk' : k' = k
            · rw [hk'] at hab
              exact Or.inr (p.l_trans k a b l.1 hab hDb)
            · exact Or.inl hk')
      refine ⟨q, hq, c, hcS, ?_, ?_,
        g1 k l.1 hk c.2 hl l.2 (Or.inr (p.l_refl k l.1 hk hl l.2)),
        g2 k u.1 hk c.2 hu u.2 ?_⟩
      · intro hcl
        rw [hcl] at hc
        exact hc hl
      · intro hcu
        rw [hcu] at hc
        exact hc hu
      · intro hDu
        rcases hDu with hDu | hDu
        · exact hDu rfl
        · have hxl : p.l k x.1 l.1 := p.l_trans k x.1 u.1 l.1 h2 hDu
          exact hlx (Subtype.ext (p.l_antisymm k l.1 x.1 h1 hxl))

theorem GCond.join {Fm : GuessFamily} (p q : GCond Fm)
    (hpq : ∀ a b, p.t a b → b ∈ q.s → q.t a b)
    (hqp : ∀ a b, q.t a b → b ∈ p.s → p.t a b)
    (hlpq : ∀ k a b, p.l k a b → k ∈ q.A → a ∈ q.s → b ∈ q.s → q.l k a b)
    (hlqp : ∀ k a b, q.l k a b → k ∈ p.A → a ∈ p.s → b ∈ p.s → p.l k a b)
    (hcoh : ∀ e ∈ p.c.1, (e.1, !e.2) ∉ q.c.1) :
    ∃ r : GCond Fm, r ≤ p ∧ r ≤ q := by
  classical
  have htr : ∀ a b c, (p.t a b ∨ q.t a b) → (p.t b c ∨ q.t b c) → (p.t a c ∨ q.t a c) := by
    intro a b c h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (p.t_trans a b c h1 h2)
      · exact Or.inr (q.t_trans a b c (hpq a b h1 (q.t_dom b c h2).1) h2)
    · rcases h2 with h2 | h2
      · exact Or.inl (p.t_trans a b c (hqp a b h1 (p.t_dom b c h2).1) h2)
      · exact Or.inr (q.t_trans a b c h1 h2)
  have hirr : ∀ a, ¬ (p.t a a ∨ q.t a a) := by
    intro a h
    rcases h with h | h
    · exact p.t_irrefl a h
    · exact q.t_irrefl a h
  have P1 : ∀ a b c, (a = b ∨ p.t a b ∨ q.t a b) → (b = c ∨ p.t b c ∨ q.t b c) →
      (a = c ∨ p.t a c ∨ q.t a c) := by
    intro a b c h1 h2
    rcases h1 with h1 | h1
    · rw [h1]
      exact h2
    · rcases h2 with h2 | h2
      · rw [← h2]
        exact Or.inr h1
      · exact Or.inr (htr a b c h1 h2)
  have P2 : ∀ a b, (a = b ∨ p.t a b ∨ q.t a b) → (b = a ∨ p.t b a ∨ q.t b a) → a = b := by
    intro a b h1 h2
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · exact (hirr a (htr a b a h1 h2)).elim
  have E : ∀ k, ∃ sl : T2 → T2 → Prop, (∀ a, sl a a) ∧ (∀ a b c, sl a b → sl b c → sl a c) ∧
      (∀ a b, sl a b → sl b a → a = b) ∧ (∀ a b, sl a b ∨ sl b a) ∧
      (∀ a b, (p.t a b ∨ q.t a b) → b < k → sl a b) ∧
      (k ∈ p.A → ∀ a b, p.l k a b → sl a b) ∧ (k ∈ q.A → ∀ a b, q.l k a b → sl a b) := by
    intro k
    by_cases hkp : k ∈ p.A
    · by_cases hkq : k ∈ q.A
      · obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := amalgam_linear
          {x | x ∈ q.s ∧ x < k} (p.l k) (q.l k)
          (p.l_trans k) (p.l_antisymm k)
          (fun a b h => ⟨⟨(q.l_dom k a b h).2.1, (q.l_dom k a b h).2.2.2.1⟩,
            ⟨(q.l_dom k a b h).2.2.1, (q.l_dom k a b h).2.2.2.2⟩⟩)
          (fun a ha' => q.l_refl k a hkq ha'.1 ha'.2)
          (q.l_trans k) (q.l_antisymm k)
          (fun a ha' b hb' h => hlpq k a b h hkq ha'.1 hb'.1)
        refine ⟨sl, s1, s2, s3, s4, ?_, fun _ => s5, fun _ => s6⟩
        intro a b h hbk
        rcases h with h | h
        · exact s5 a b (p.l_ext k a b hkp h hbk)
        · exact s6 a b (q.l_ext k a b hkq h hbk)
      · obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := linear_extension_of_partial
          (fun a b => a = b ∨ p.t a b ∨ q.t a b) {x | x ∈ p.s ∧ x < k} (p.l k)
          (fun a => Or.inl rfl) P1 P2
          (fun a _ b _ c _ => p.l_trans k a b c)
          (fun a _ b _ => p.l_antisymm k a b)
          (fun a ha' b hb' h => by
            rcases h with h | h | h
            · rw [← h]
              exact p.l_refl k a hkp ha'.1 ha'.2
            · exact p.l_ext k a b hkp h hb'.2
            · exact p.l_ext k a b hkp (hqp a b h hb'.1) hb'.2)
        refine ⟨sl, s1, s2, s3, s4, fun a b h _ => s5 a b (Or.inr h), fun _ a b h => ?_,
          fun h => (hkq h).elim⟩
        exact s6 a ⟨(p.l_dom k a b h).2.1, (p.l_dom k a b h).2.2.2.1⟩ b
          ⟨(p.l_dom k a b h).2.2.1, (p.l_dom k a b h).2.2.2.2⟩ h
    · by_cases hkq : k ∈ q.A
      · obtain ⟨sl, s1, s2, s3, s4, s5, s6⟩ := linear_extension_of_partial
          (fun a b => a = b ∨ p.t a b ∨ q.t a b) {x | x ∈ q.s ∧ x < k} (q.l k)
          (fun a => Or.inl rfl) P1 P2
          (fun a _ b _ c _ => q.l_trans k a b c)
          (fun a _ b _ => q.l_antisymm k a b)
          (fun a ha' b hb' h => by
            rcases h with h | h | h
            · rw [← h]
              exact q.l_refl k a hkq ha'.1 ha'.2
            · exact q.l_ext k a b hkq (hpq a b h hb'.1) hb'.2
            · exact q.l_ext k a b hkq h hb'.2)
        refine ⟨sl, s1, s2, s3, s4, fun a b h _ => s5 a b (Or.inr h),
          fun h => (hkp h).elim, fun _ a b h => ?_⟩
        exact s6 a ⟨(q.l_dom k a b h).2.1, (q.l_dom k a b h).2.2.2.1⟩ b
          ⟨(q.l_dom k a b h).2.2.1, (q.l_dom k a b h).2.2.2.2⟩ h
      · obtain ⟨sl, s1, s2, s3, s4, s5, _⟩ := linear_extension_of_partial
          (fun a b => a = b ∨ p.t a b ∨ q.t a b) (∅ : Set T2) (fun _ _ => False)
          (fun a => Or.inl rfl) P1 P2
          (fun a h => False.elim h) (fun a h => False.elim h) (fun a h => False.elim h)
        exact ⟨sl, s1, s2, s3, s4, fun a b h _ => s5 a b (Or.inr h),
          fun h => (hkp h).elim, fun h => (hkq h).elim⟩
  choose sl s1 s2 s3 s4 s5 s6 s7 using E
  have hcond : ∀ a ∈ p.c.1 ∪ q.c.1, (a.1, !a.2) ∉ p.c.1 ∪ q.c.1 := by
    intro a ha hca
    rcases Finset.mem_union.1 ha with ha | ha
    · rcases Finset.mem_union.1 hca with hca | hca
      · exact p.c.2 a ha hca
      · exact hcoh a ha hca
    · rcases Finset.mem_union.1 hca with hca | hca
      · have h : (a.1, !(!a.2)) ∉ q.c.1 := hcoh (a.1, !a.2) hca
        rw [Bool.not_not] at h
        exact h ha
      · exact q.c.2 a ha hca
  refine ⟨{ s := p.s ∪ q.s
            A := p.A ∪ q.A
            t := fun a b => p.t a b ∨ q.t a b
            l := fun k a b => k ∈ p.A ∪ q.A ∧ a ∈ p.s ∪ q.s ∧ b ∈ p.s ∪ q.s ∧ a < k ∧ b < k ∧
              sl k a b
            c := ⟨p.c.1 ∪ q.c.1, hcond⟩
            t_dom := ?_
            t_side := ?_
            t_trans := htr
            t_forest := ?_
            l_dom := fun k a b h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
            l_refl := fun k a hk ha hak => ⟨hk, ha, ha, hak, hak, s1 k a⟩
            l_trans := fun k a b c h1 h2 => ⟨h1.1, h1.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.2.1,
              s2 k a b c h1.2.2.2.2.2 h2.2.2.2.2.2⟩
            l_antisymm := fun k a b h1 h2 => s3 k a b h1.2.2.2.2.2 h2.2.2.2.2.2
            l_total := fun k a b hk ha hb hak hbk =>
              (s4 k a b).imp (fun h => ⟨hk, ha, hb, hak, hbk, h⟩)
                (fun h => ⟨hk, hb, ha, hbk, hak, h⟩)
            l_ext := ?_ }, ?_, ?_⟩
  · intro a b h
    rcases h with h | h
    · exact ⟨Finset.mem_union_left _ (p.t_dom a b h).1, Finset.mem_union_left _ (p.t_dom a b h).2⟩
    · exact ⟨Finset.mem_union_right _ (q.t_dom a b h).1,
        Finset.mem_union_right _ (q.t_dom a b h).2⟩
  · intro a b h
    rcases h with h | h
    · exact p.t_side a b h
    · exact q.t_side a b h
  · intro a b c h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact (p.t_forest a b c h1 h2).imp id (Or.imp Or.inl Or.inl)
      · exact (q.t_forest a b c (hpq a c h1 (q.t_dom b c h2).2) h2).imp id
          (Or.imp Or.inr Or.inr)
    · rcases h2 with h2 | h2
      · exact (q.t_forest a b c h1 (hpq b c h2 (q.t_dom a c h1).2)).imp id
          (Or.imp Or.inr Or.inr)
      · exact (q.t_forest a b c h1 h2).imp id (Or.imp Or.inr Or.inr)
  · intro k a b hk h hbk
    have hd : a ∈ p.s ∪ q.s ∧ b ∈ p.s ∪ q.s ∧ a < b := by
      rcases h with h | h
      · exact ⟨Finset.mem_union_left _ (p.t_dom a b h).1,
          Finset.mem_union_left _ (p.t_dom a b h).2, p.t_lt h⟩
      · exact ⟨Finset.mem_union_right _ (q.t_dom a b h).1,
          Finset.mem_union_right _ (q.t_dom a b h).2, q.t_lt h⟩
    exact ⟨hk, hd.1, hd.2.1, lt_trans hd.2.2 hbk, hbk, s5 k a b h hbk⟩
  · refine ⟨Finset.subset_union_left, Finset.subset_union_left, ?_, ?_,
      (show p.c.1 ⊆ p.c.1 ∪ q.c.1 from Finset.subset_union_left)⟩
    · intro a b _ hb
      constructor
      · intro h
        rcases h with h | h
        · exact h
        · exact hqp a b h hb
      · intro h
        exact Or.inl h
    · intro k a b hk ha hb
      constructor
      · intro h
        rcases p.l_total k a b hk ha hb h.2.2.2.1 h.2.2.2.2.1 with h' | h'
        · exact h'
        · have hab : a = b := s3 k a b h.2.2.2.2.2 (s6 k hk b a h')
          rw [hab]
          exact p.l_refl k b hk hb h.2.2.2.2.1
      · intro h
        exact ⟨Finset.mem_union_left _ hk, Finset.mem_union_left _ ha,
          Finset.mem_union_left _ hb, (p.l_dom k a b h).2.2.2.1, (p.l_dom k a b h).2.2.2.2,
          s6 k hk a b h⟩
  · refine ⟨Finset.subset_union_right, Finset.subset_union_right, ?_, ?_,
      (show q.c.1 ⊆ p.c.1 ∪ q.c.1 from Finset.subset_union_right)⟩
    · intro a b _ hb
      constructor
      · intro h
        rcases h with h | h
        · exact hpq a b h hb
        · exact h
      · intro h
        exact Or.inr h
    · intro k a b hk ha hb
      constructor
      · intro h
        rcases q.l_total k a b hk ha hb h.2.2.2.1 h.2.2.2.2.1 with h' | h'
        · exact h'
        · have hab : a = b := s3 k a b h.2.2.2.2.2 (s7 k hk b a h')
          rw [hab]
          exact q.l_refl k b hk hb h.2.2.2.2.1
      · intro h
        exact ⟨Finset.mem_union_right _ hk, Finset.mem_union_right _ ha,
          Finset.mem_union_right _ hb, (q.l_dom k a b h).2.2.2.1, (q.l_dom k a b h).2.2.2.2,
          s7 k hk a b h⟩

theorem GCond.join_of_root {Fm : GuessFamily} (p q : GCond Fm) (R Fp Fq : Finset T2)
    (hp : p.inside (↑Fp : Set T2)) (hq : q.inside (↑Fq : Set T2))
    (common : ∀ x, x ∈ Fp → x ∈ Fq → x ∈ R)
    (heq : p.restr (↑R : Set T2) = q.restr (↑R : Set T2))
    (thp : ∀ x ∈ Fp, ∀ r ∈ R, x ∈ Fm.a r → x ∈ R)
    (thq : ∀ x ∈ Fq, ∀ r ∈ R, x ∈ Fm.a r → x ∈ R) :
    ∃ r : GCond Fm, r ≤ p ∧ r ≤ q := by
  have hps : ∀ x, x ∈ p.s → x ∈ Fp := fun x hx => Finset.mem_coe.1 (hp.1 x hx)
  have hqs : ∀ x, x ∈ q.s → x ∈ Fq := fun x hx => Finset.mem_coe.1 (hq.1 x hx)
  have hpA : ∀ x, x ∈ p.A → x ∈ Fp := fun x hx => Finset.mem_coe.1 (hp.2.1 x hx)
  have hqA : ∀ x, x ∈ q.A → x ∈ Fq := fun x hx => Finset.mem_coe.1 (hq.2.1 x hx)
  refine GCond.join p q ?_ ?_ ?_ ?_ ?_
  · intro a b h hb
    have hbR : b ∈ R := common b (hps b (p.t_dom a b h).2) (hqs b hb)
    have haR : a ∈ R := thp a (hps a (p.t_dom a b h).1) b hbR (p.t_side a b h)
    have ha1 : a ∈ (p.restr (↑R : Set T2)).s :=
      (p.mem_restr_s _ a).2 ⟨(p.t_dom a b h).1, Finset.mem_coe.2 haR⟩
    have hb1 : b ∈ (p.restr (↑R : Set T2)).s :=
      (p.mem_restr_s _ b).2 ⟨(p.t_dom a b h).2, Finset.mem_coe.2 hbR⟩
    have h1 : (p.restr (↑R : Set T2)).t a b :=
      ((p.restr_le (↑R : Set T2)).2.2.1 a b ha1 hb1).1 h
    rw [heq] at h1 ha1 hb1
    exact ((q.restr_le (↑R : Set T2)).2.2.1 a b ha1 hb1).2 h1
  · intro a b h hb
    have hbR : b ∈ R := common b (hps b hb) (hqs b (q.t_dom a b h).2)
    have haR : a ∈ R := thq a (hqs a (q.t_dom a b h).1) b hbR (q.t_side a b h)
    have ha1 : a ∈ (q.restr (↑R : Set T2)).s :=
      (q.mem_restr_s _ a).2 ⟨(q.t_dom a b h).1, Finset.mem_coe.2 haR⟩
    have hb1 : b ∈ (q.restr (↑R : Set T2)).s :=
      (q.mem_restr_s _ b).2 ⟨(q.t_dom a b h).2, Finset.mem_coe.2 hbR⟩
    have h1 : (q.restr (↑R : Set T2)).t a b :=
      ((q.restr_le (↑R : Set T2)).2.2.1 a b ha1 hb1).1 h
    rw [← heq] at h1 ha1 hb1
    exact ((p.restr_le (↑R : Set T2)).2.2.1 a b ha1 hb1).2 h1
  · intro k a b h hkq haq hbq
    obtain ⟨hk, ha, hb, _, _⟩ := p.l_dom k a b h
    have hk1 : k ∈ (p.restr (↑R : Set T2)).A :=
      (p.mem_restr_A _ k).2 ⟨hk, Finset.mem_coe.2 (common k (hpA k hk) (hqA k hkq))⟩
    have ha1 : a ∈ (p.restr (↑R : Set T2)).s :=
      (p.mem_restr_s _ a).2 ⟨ha, Finset.mem_coe.2 (common a (hps a ha) (hqs a haq))⟩
    have hb1 : b ∈ (p.restr (↑R : Set T2)).s :=
      (p.mem_restr_s _ b).2 ⟨hb, Finset.mem_coe.2 (common b (hps b hb) (hqs b hbq))⟩
    have h1 : (p.restr (↑R : Set T2)).l k a b :=
      ((p.restr_le (↑R : Set T2)).2.2.2.1 k a b hk1 ha1 hb1).1 h
    rw [heq] at h1 hk1 ha1 hb1
    exact ((q.restr_le (↑R : Set T2)).2.2.2.1 k a b hk1 ha1 hb1).2 h1
  · intro k a b h hkp hap hbp
    obtain ⟨hk, ha, hb, _, _⟩ := q.l_dom k a b h
    have hk1 : k ∈ (q.restr (↑R : Set T2)).A :=
      (q.mem_restr_A _ k).2 ⟨hk, Finset.mem_coe.2 (common k (hpA k hkp) (hqA k hk))⟩
    have ha1 : a ∈ (q.restr (↑R : Set T2)).s :=
      (q.mem_restr_s _ a).2 ⟨ha, Finset.mem_coe.2 (common a (hps a hap) (hqs a ha))⟩
    have hb1 : b ∈ (q.restr (↑R : Set T2)).s :=
      (q.mem_restr_s _ b).2 ⟨hb, Finset.mem_coe.2 (common b (hps b hbp) (hqs b hb))⟩
    have h1 : (q.restr (↑R : Set T2)).l k a b :=
      ((q.restr_le (↑R : Set T2)).2.2.2.1 k a b hk1 ha1 hb1).1 h
    rw [← heq] at h1 hk1 ha1 hb1
    exact ((p.restr_le (↑R : Set T2)).2.2.2.1 k a b hk1 ha1 hb1).2 h1
  · intro e he hne
    have eR : e.1.1 ∈ R := common e.1.1 (Finset.mem_coe.1 (hp.2.2 e he))
      (Finset.mem_coe.1 (hq.2.2 (e.1, !e.2) hne))
    have h1 : e ∈ (p.restr (↑R : Set T2)).c.1 :=
      (p.mem_restr_c _ e).2 ⟨he, Finset.mem_coe.2 eR⟩
    rw [heq] at h1
    exact q.c.2 e ((q.mem_restr_c _ e).1 h1).1 hne

theorem GCond.ccc (Fm : GuessFamily) : ∀ (ι : Type) (P : ι → GCond Fm),
    (∀ i j, i ≠ j → ¬ ∃ r, r ≤ P i ∧ r ≤ P j) → Countable ι := by
  classical
  intro ι P hanti
  by_contra hι
  choose F hF hFm using fun i => (P i).exists_finset_inside
  obtain ⟨J, R, hJ, hJR⟩ := delta_system ι F hι
  haveI : Countable ↥{q : GCond Fm | q.inside (↑R : Set T2)} :=
    (GCond.countable_inside R).to_subtype
  have hJ' : ¬ Countable ↥J := fun h => hJ (Set.countable_coe_iff.mp h)
  obtain ⟨g, hg⟩ : ∃ g : ↥J → ↥{q : GCond Fm | q.inside (↑R : Set T2)},
      ∀ i, (g i).1 = (P i.1).restr (↑R : Set T2) :=
    ⟨fun i => ⟨(P i.1).restr (↑R : Set T2), (P i.1).restr_inside (↑R : Set T2)⟩, fun _ => rfl⟩
  obtain ⟨q0, hq0⟩ := fibre_of_countable hJ' g
  have hU : (⋃ r ∈ (↑R : Set T2), Fm.a r).Countable :=
    R.countable_toSet.biUnion (fun r _ => Fm.countable r)
  obtain ⟨B, hBdef⟩ : ∃ B : Set ↥J, B = ⋃ x ∈ (⋃ r ∈ (↑R : Set T2), Fm.a r),
      {i : ↥J | x ∈ F i.1 ∧ x ∉ R} := ⟨_, rfl⟩
  have hB : B.Countable := by
    rw [hBdef]
    refine hU.biUnion (fun x _ => Set.Subsingleton.countable (fun i hi j hj => ?_))
    by_contra hij
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hx : x ∈ F i.1 ∩ F j.1 := Finset.mem_inter.2 ⟨hi.1, hj.1⟩
    rw [hJR i.1 i.2 j.1 j.2 hne] at hx
    exact hi.2 hx
  have hex : ∃ i j : ↥J, i ≠ j ∧ (g i = q0 ∧ i ∉ B) ∧ (g j = q0 ∧ j ∉ B) := by
    by_contra hcon
    apply hq0
    refine ((Set.Subsingleton.countable (s := {i : ↥J | g i = q0 ∧ i ∉ B}) ?_).union hB).mono ?_
    · intro i hi j hj
      by_contra hij
      exact hcon ⟨i, j, hij, hi, hj⟩
    · intro i hi
      by_cases hb : i ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hi, hb⟩
  obtain ⟨i, j, hij, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hex
  have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  have heq : (P i.1).restr (↑R : Set T2) = (P j.1).restr (↑R : Set T2) := by
    rw [← hg i, ← hg j, hi1, hj1]
  have thin : ∀ i : ↥J, i ∉ B → ∀ x ∈ F i.1, ∀ r ∈ R, x ∈ Fm.a r → x ∈ R := by
    intro i hiB x hx r hr hxr
    by_contra hxR
    apply hiB
    rw [hBdef]
    exact Set.mem_biUnion (Set.mem_biUnion (Finset.mem_coe.2 hr) hxr) ⟨hx, hxR⟩
  have common : ∀ x, x ∈ F i.1 → x ∈ F j.1 → x ∈ R := by
    intro x h1 h2
    have hx : x ∈ F i.1 ∩ F j.1 := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [hJR i.1 i.2 j.1 j.2 hne] at hx
    exact hx
  obtain ⟨r, hr1, hr2⟩ := GCond.join_of_root (P i.1) (P j.1) R (F i.1) (F j.1)
    (hF i.1) (hF j.1) common heq (thin i hi2) (thin j hj2)
  exact hanti i.1 j.1 hne ⟨r, hr1, hr2⟩

theorem exists_forcing : ∃ (P : Type) (_ : Preorder P), Nonempty (Forcing P) := by
  obtain ⟨Fm⟩ := exists_guessFamily
  have hccc := GCond.ccc Fm
  obtain ⟨dns, hd1, hd2, hd3, hd4, hd5⟩ := GCond.exists_dns Fm
  exact ⟨GCond Fm, inferInstance, ⟨{
    bit := GCond.bit
    rel := GCond.rel
    lin := GCond.lin
    dns := dns
    nonempty := ⟨GCond.empty Fm⟩
    ccc := hccc
    bit_mono := fun p q i n v hq h => GCond.bit_mono p q i n v hq h
    bit_cons := fun p i n h1 h2 => GCond.bit_cons p i n h1 h2
    bit_diff := fun p i j hij => GCond.bit_diff p i j hij
    rel_mono := fun p q i j hq h => GCond.rel_mono p q i j hq h
    rel_refl := fun p i => GCond.rel_refl p i
    rel_trans := fun p i j k h1 h2 => GCond.rel_trans p i j k h1 h2
    rel_antisymm := fun p i j h1 h2 => GCond.rel_antisymm p i j h1 h2
    lin_mono := fun k p q i j hq h => GCond.lin_mono k p q i j hq h
    lin_refl := fun k p i => GCond.lin_refl k p i
    lin_trans := fun k p i j l h1 h2 => GCond.lin_trans k p i j l h1 h2
    lin_antisymm := fun k p i j h1 h2 => GCond.lin_antisymm k p i j h1 h2
    lin_total := fun k p i j => GCond.lin_total k p i j
    lin_ext := fun k p i j h => GCond.lin_ext k p i j h
    dns_countable := hd1
    dns_nonempty := hd2
    dns_right := hd3
    dns_left := hd4
    dns_mid := hd5
    no_ext := fun p₀ sg ph h1 h2 h3 h4 h5 h6 h7 =>
      GCond.no_ext hccc p₀ sg ph h1 h2 h3 h4 h5 h6 h7 }⟩⟩

theorem exists_ccc_algebra_boolean : BooleanHole := by
  obtain ⟨P, inst, ⟨F⟩⟩ := exists_forcing
  exact @boolean_of_forcing P inst F

theorem exists_ccc_algebra_with_orders :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B), CCC B ∧
      (∃ b : T2 → ℕ → B, ∀ i j, i ≠ j → (⨅ n, (b i n ⇨ b j n) ⊓ (b j n ⇨ b i n)) = ⊥) ∧
      ∃ ρ : T2 → T2 → B, (∀ i, ρ i i = ⊤) ∧ (∀ i j k, ρ i j ⊓ ρ j k ≤ ρ i k) ∧
        (∀ i j, i ≠ j → ρ i j ⊓ ρ j i = ⊥) ∧
        (∀ k : T2, ∃ (lam : {j // j < k} → {j // j < k} → B) (S : Set {j // j < k}),
          S.Countable ∧ (∀ i, lam i i = ⊤) ∧ (∀ i j l, lam i j ⊓ lam j l ≤ lam i l) ∧
          (∀ i j, i ≠ j → lam i j ⊓ lam j i = ⊥) ∧ (∀ i j, lam i j ⊔ lam j i = ⊤) ∧
          (∀ i j, ρ i.1 j.1 ≤ lam i j) ∧ ({j // j < k} → Nonempty S) ∧
          (∀ l x, BSet.strictOf lam l x ≤ ⨆ c : S, BSet.strictOf lam l c.1) ∧
          (∀ x h, BSet.strictOf lam x h ≤ ⨆ c : S, BSet.strictOf lam c.1 h) ∧
          (∀ l x h, BSet.strictOf lam l x ⊓ BSet.strictOf lam x h ≤
            ⨆ c : S, BSet.strictOf lam l c.1 ⊓ BSet.strictOf lam c.1 h)) ∧
        ∃ U : Ult B, ¬ HasSep' (BSet.qmem U) (BSet.qcls U BSet.omega)
          (BSet.qcls U (BSet.relName BSet.seg ρ)) (BSet.qcls U (BSet.ordn T2)) := by
  obtain ⟨B, inst, hnt, hccc, hb, ρ, hrefl, htrans, hanti, hk, hNE⟩ := exists_ccc_algebra_boolean
  obtain ⟨U, -⟩ := BVS.exists_ult (⊤ : B) hnt
  exact ⟨B, inst, hccc, hb, ρ, hrefl, htrans, hanti, hk, U,
    BSet.q_not_hasSep BSet.seg BSet.seg_discrete ρ hNE U⟩

theorem exists_ccc_algebra_with_order :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B) (U : Ult B), CCC B ∧
      (∃ b : T2 → ℕ → B, ∀ i j, i ≠ j → (⨅ n, (b i n ⇨ b j n) ⊓ (b j n ⇨ b i n)) = ⊥) ∧
      ∃ p, RelationOn' (BSet.qmem U) p (BSet.qcls U (BSet.ordn T2)) (BSet.qcls U (BSet.ordn T2)) ∧
        IsPO' (BSet.qmem U) (BSet.qcls U (BSet.ordn T2)) p ∧
        (∀ a, BSet.qmem U a (BSet.qcls U (BSet.ordn T2)) →
          HasSep' (BSet.qmem U) (BSet.qcls U BSet.omega) p a) ∧
        ¬ HasSep' (BSet.qmem U) (BSet.qcls U BSet.omega) p (BSet.qcls U (BSet.ordn T2)) := by
  obtain ⟨B, inst, hccc, hb, ρ, hrefl, htrans, hanti, hk, U, hU⟩ := exists_ccc_algebra_with_orders
  refine ⟨B, inst, U, hccc, hb, BSet.qcls U (BSet.relName BSet.seg ρ), ?_, ?_, ?_, hU⟩
  · exact BSet.q_relName_on BSet.seg ρ BSet.seg_discrete U
  · exact BSet.q_relName_po BSet.seg ρ BSet.seg_discrete hrefl htrans hanti U
  · intro a ha
    refine BSet.q_sep_of_std BSet.seg BSet.omega (BSet.relName BSet.seg ρ) (fun U' k => ?_) U a ha
    obtain ⟨lam, S, hS, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hk k
    haveI : Countable S := hS.to_subtype
    rw [BSet.seg_eq k]
    exact BSet.q_hasSep_std BSet.seg BSet.seg_discrete ρ Subtype.val Subtype.val_injective lam
      h1 h2 h3 h4 h5 Subtype.val Subtype.val_injective h6 h7 h8 h9 U'

theorem main_modulo_algebra : type_of% @OMA.S_mo_271154.main := by
  obtain ⟨B, _, U, hccc, ⟨b, hb⟩, hp⟩ := exists_ccc_algebra_with_order
  exact BSet.main_of_ccc hccc b hb U hp

end GM

theorem OMA.solution : type_of% @OMA.S_mo_271154.main :=
  GM.main_modulo_algebra
