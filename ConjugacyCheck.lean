import HarnessLisp

namespace HarnessLisp.ConjugacyCheck
open Unmarked Recovery RichTree RichTree.X UniversalHarness UniversalIso DataInternal

variable {H K : System}

-- The hypothesis below spells out the quantifiers with no convenience
-- predicate, shared program, translation or observation comparison.
example (a : DataModel.Format H)
    (evaluation : ∃ b : Flow.C, ∀ s p x y t, a.run s p x y t ↔ Flow.Executes b p s x y t)
    (coverage : ∀ (b : Flow.C) (z : X), ∃ p, ∀ s x y t,
      a.run s p x y t ↔ Flow.Executes b z s x y t)
    (bind : ∃ q, ∀ p z, ∃ b u, a.run nil q (cell p z) b u ∧
      ∀ s x y t, a.run s b x y t ↔ a.run s p (cell z x) y t) :
    Nonempty (Iso H T) := necessity ⟨a,evaluation,coverage,bind⟩

example (a : DataModel.Format H) (evaluation : Computed a.run) (make : X → X)
    (computes : DataFlow.Total make)
    (realizes : ∀ b : Flow.C, ∃ k : X, ∀ z s x y t,
      a.run s (make (cell k z)) x y t ↔ Flow.Executes b z s x y t) :
    Nonempty (Iso H T) := programmable_iff.mp ⟨a,evaluation,make,computes,realizes⟩

example : Complete T := reference
example : Complete H ↔ Nonempty (Iso H T) := characterization
example : Programmable H ↔ Nonempty (Iso H T) := programmable_iff
example (a : Complete H) (b : Complete K) : Nonempty (Iso H K) := categorical a b
example (h : Complete H) : H.Capable ∧ Nonempty H.Strong ∧ H.Evolves :=
  UniversalFeatures.capable h

example (a : DataModel.Format H) (h : Computed a.run) (c : Covers a.run) (b : Binds a.run) :
    ∃ f : Iso H T, DataFlow.Total (fun z => f.toHom.code (a.obj z)) ∧
      DataFlow.Total (fun z => a.val (f.invHom.code z)) ∧ (∀ s, f.toHom.state s = a.put s) :=
  effective_iso a h c b

example (a : Complete H) : ∃ u : Aut H, (∀ s, u.toHom.state s = s) ∧
    ∀ x, u.toHom.code x ≠ x := UniversalSymmetry.free a

example : Complete (UniversalRedundancy.machine DataFlow.l) :=
  UniversalRedundancy.discard.1

-- In the code layout example of Section 9, every isomorphism moves save.
example (i : Iso (UniversalRedundancy.machine DataFlow.l) T) : i.toHom.code save ≠ save :=
  UniversalRedundancy.moves_save i

-- Instantiate Section 9 with a concrete bijection and two distinct snapshots.
example :
    let e := Flattening.standard
    let a := e.encode (nil, nil)
    let b := e.encode (nil, cell nil nil)
    let M := Flattening.machine e e a b
    let h := Flattening.swap a b
    (∀ p z w, Flattening.flat e e T.run p z w ↔ Flattening.flat e e M.run (h p) (h z) (h w)) ∧
    (∃ f : Iso T M, ∀ s, f.toHom.state s = s) ∧
    (∀ f : Iso T M, f.toHom.code ≠ h) := by
  obtain ⟨_, _, _, _, graph, iso, fails⟩ :=
    Flattening.counterexample Flattening.standard Flattening.standard nil (cell nil nil) (by decide)
  exact ⟨graph, iso, fails⟩

example (s : X) (e : List RichLambda.Closure) (t : RichLambda.Term) (y u : X) :
    T.run s (RichLambda.compile t) (RichLambda.env e) y u ↔
      ∃ v, RichLambda.Eval e t v ∧ y = RichLambda.encode v ∧ u = s :=
  RichLambda.exact_run

example : Product.D.Capable ∧ Product.D.Separated ∧ ¬ Nonempty (Iso Product.D T) :=
  ⟨Product.capable, Product.separated, Product.different⟩

example (h : Complete H) (P : H.S → Prop)
    (step : ∀ {s p x y t}, H.run s p x y t → P s → P t) (s t : H.S) :
    P s ↔ P t := State.invariant h P step s t

end HarnessLisp.ConjugacyCheck

#print axioms HarnessLisp.DataCompile.total
#print axioms HarnessLisp.DataCompile.compile
#print axioms HarnessLisp.DataCriterion.erase
#print axioms HarnessLisp.DataField.specialize
#print axioms HarnessLisp.DataFresh.unique_output
#print axioms HarnessLisp.DataFresh.deterministic
#print axioms HarnessLisp.DataFresh.build
#print axioms HarnessLisp.DataFresh.header
#print axioms HarnessLisp.DataFresh.many
#print axioms HarnessLisp.DataFresh.fresh
#print axioms HarnessLisp.DataInternal.effective
#print axioms HarnessLisp.DataInternal.extraction
#print axioms HarnessLisp.DataInternal.acceptable
#print axioms HarnessLisp.DataInternal.full
#print axioms HarnessLisp.DataInternal.binds
#print axioms HarnessLisp.DataIso.direct
#print axioms HarnessLisp.DataIso.fixed
#print axioms HarnessLisp.DataIso.unique
#print axioms HarnessLisp.DataMain.effective
#print axioms HarnessLisp.DataMain.universal
#print axioms HarnessLisp.DataMain.complete
#print axioms HarnessLisp.DataMain.reference
#print axioms HarnessLisp.DataMain.effective_iso
#print axioms HarnessLisp.DataMain.necessity
#print axioms HarnessLisp.DataMain.characterization
#print axioms HarnessLisp.DataModel.Format.recover
#print axioms HarnessLisp.DataModel.categorical
#print axioms HarnessLisp.DataModel.pull_run
#print axioms HarnessLisp.DataModel.invariant
#print axioms HarnessLisp.DataModel.iff_iso
#print axioms HarnessLisp.DataPad.boundary_iff
#print axioms HarnessLisp.DataPad.inverse
#print axioms HarnessLisp.DataPad.pad
#print axioms HarnessLisp.DataPad.equivalence
#print axioms HarnessLisp.DataRoute.undo
#print axioms HarnessLisp.DataRoute.larger
#print axioms HarnessLisp.DataRoute.decreases
#print axioms HarnessLisp.DataRoute.chain
#print axioms HarnessLisp.DataRoute.incoming
#print axioms HarnessLisp.DataRoute.outgoing
#print axioms HarnessLisp.DataRoute.left
#print axioms HarnessLisp.DataRoute.right
#print axioms HarnessLisp.DataRoute.edge
#print axioms HarnessLisp.DataRoute.trace_mark
#print axioms HarnessLisp.DataRoute.total_F
#print axioms HarnessLisp.DataRoute.total_G
#print axioms HarnessLisp.DataRoute.total_prev
#print axioms HarnessLisp.DataRoute.total_tick
#print axioms HarnessLisp.DataRoute.total_mark
#print axioms HarnessLisp.DataRoute.uniform_go
#print axioms HarnessLisp.DataRoute.uniform_back
#print axioms HarnessLisp.DataWrap.prep_ok
#print axioms HarnessLisp.DataWrap.result_ok
#print axioms HarnessLisp.DataWrap.program
#print axioms HarnessLisp.DataWrap.action
#print axioms HarnessLisp.DataWrap.header
#print axioms HarnessLisp.Flattening.simultaneous
#print axioms HarnessLisp.Flattening.acceptable
#print axioms HarnessLisp.Flattening.complete
#print axioms HarnessLisp.Flattening.constant_output
#print axioms HarnessLisp.Flattening.obstruction
#print axioms HarnessLisp.Flattening.counterexample
#print axioms HarnessLisp.FlowCompile.sound
#print axioms HarnessLisp.FlowCompile.reflectFuel
#print axioms HarnessLisp.FlowCompile.exact_body
#print axioms HarnessLisp.FlowCompile.exact_run
#print axioms HarnessLisp.FlowCompile.realizes
#print axioms HarnessLisp.FlowEqual.det
#print axioms HarnessLisp.FlowEqual.equal
#print axioms HarnessLisp.FlowEval.exact_run
#print axioms HarnessLisp.FlowEval.exact_step
#print axioms HarnessLisp.Product.capable
#print axioms HarnessLisp.Product.isolated
#print axioms HarnessLisp.Product.separated
#print axioms HarnessLisp.Product.rectangle
#print axioms HarnessLisp.Product.no_cover
#print axioms HarnessLisp.Product.incomplete
#print axioms HarnessLisp.Product.different
#print axioms HarnessLisp.RichLambda.lookup_iff
#print axioms HarnessLisp.RichLambda.invoke_iff
#print axioms HarnessLisp.RichLambda.sound
#print axioms HarnessLisp.RichLambda.reflectFuel
#print axioms HarnessLisp.RichLambda.exact_run
#print axioms HarnessLisp.RichLambda.terminates_iff
#print axioms HarnessLisp.RichLive.atIndex_ok
#print axioms HarnessLisp.RichLive.reader_ok
#print axioms HarnessLisp.RichLive.push_ok
#print axioms HarnessLisp.RichLive.serial
#print axioms HarnessLisp.RichLive.build_ok
#print axioms HarnessLisp.RichLive.apply_iff
#print axioms HarnessLisp.RichLive.diag_iff
#print axioms HarnessLisp.RichLive.capable
#print axioms HarnessLisp.RichLive.diverges
#print axioms HarnessLisp.RichTree.runOp_sound
#print axioms HarnessLisp.RichTree.runOp_complete
#print axioms HarnessLisp.RichTree.runFuel_sound
#print axioms HarnessLisp.RichTree.runFuel_complete
#print axioms HarnessLisp.RichTree.run_iff_fuel
#print axioms HarnessLisp.RichTree.deterministic
#print axioms HarnessLisp.State.overwrite
#print axioms HarnessLisp.State.reachable
#print axioms HarnessLisp.State.invariant
#print axioms HarnessLisp.TreeBasic.of_circuit
#print axioms HarnessLisp.TreeBound.bigger_total
#print axioms HarnessLisp.TreeBound.unbounded
#print axioms HarnessLisp.TreeFold.fold
#print axioms HarnessLisp.TreeOrder.next_nil
#print axioms HarnessLisp.TreeOrder.next_end
#print axioms HarnessLisp.TreeOrder.next_move
#print axioms HarnessLisp.TreeOrder.prev_nil
#print axioms HarnessLisp.TreeOrder.prev_start
#print axioms HarnessLisp.TreeOrder.prev_begin
#print axioms HarnessLisp.TreeOrder.prev_move
#print axioms HarnessLisp.TreeOrder.next_cell
#print axioms HarnessLisp.TreeOrder.prev_next
#print axioms HarnessLisp.TreeOrder.next_prev
#print axioms HarnessLisp.TreeOrder.enum_zero
#print axioms HarnessLisp.TreeOrder.enum_succ
#print axioms HarnessLisp.TreeOrder.covers
#print axioms HarnessLisp.TreeOrder.injective
#print axioms HarnessLisp.TreeOrder.step
#print axioms HarnessLisp.TreeOrder.previous
#print axioms HarnessLisp.TreeSeek.ticking
#print axioms HarnessLisp.TreeSeek.trace
#print axioms HarnessLisp.TreeSeek.seek
#print axioms HarnessLisp.UniversalFeatures.serial
#print axioms HarnessLisp.UniversalFeatures.capable
#print axioms HarnessLisp.UniversalIso.computed
#print axioms HarnessLisp.UniversalIso.acceptable_T
#print axioms HarnessLisp.UniversalIso.normal
#print axioms HarnessLisp.UniversalIso.full_of_covers
#print axioms HarnessLisp.UniversalIso.covers
#print axioms HarnessLisp.UniversalIso.conditions
#print axioms HarnessLisp.UniversalIso.uniform
#print axioms HarnessLisp.UniversalIso.reference
#print axioms HarnessLisp.UniversalIso.strengthen
#print axioms HarnessLisp.UniversalIso.invariant
#print axioms HarnessLisp.UniversalIso.categorical
#print axioms HarnessLisp.UniversalIso.necessity
#print axioms HarnessLisp.UniversalIso.characterization
#print axioms HarnessLisp.UniversalIso.no_roles
#print axioms HarnessLisp.UniversalIso.programmable_iff
#print axioms HarnessLisp.UniversalIso.effective_iso
#print axioms HarnessLisp.UniversalRedundancy.acceptable
#print axioms HarnessLisp.UniversalRedundancy.absorbed
#print axioms HarnessLisp.UniversalRedundancy.discard
#print axioms HarnessLisp.UniversalRedundancy.moves_save
#print axioms HarnessLisp.UniversalSymmetry.moved
#print axioms HarnessLisp.UniversalSymmetry.free
#print axioms HarnessLisp.UniversalSymmetry.no_fixed_value
#print axioms HarnessLisp.UniversalSymmetry.nonunique
#print axioms HarnessLisp.Unmarked.System.Evolution.first
#print axioms HarnessLisp.Unmarked.System.Evolution.advance
#print axioms HarnessLisp.Unmarked.System.Evolution.next
#print axioms HarnessLisp.Unmarked.System.Evolution.separate
#print axioms HarnessLisp.Unmarked.System.evolves_of_strong
#print axioms HarnessLisp.Conjugacy.matching
#print axioms HarnessLisp.Conjugacy.effective
