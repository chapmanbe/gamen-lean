import Tests.ManyValued
import GamenProofs.Bridge
import GamenProofs.WellFormed
import GamenProofs.NNF
import GamenProofs.Correspondence
import GamenProofs.Order
import GamenProofs.Tableau.Branch
import GamenProofs.Tableau.Rules
import GamenProofs.Tableau.Step
import GamenProofs.Tableau.Soundness
import GamenProofs.Tableau.Systems

/-!
# Axiom audit and checks for `GamenProofs`

Every theorem in `GamenProofs/` is listed here under `#assert_kernel_only`
(defined in `Tests/ManyValued.lean`): the build fails unless the theorem
depends only on `propext`, `Quot.sound` and `Classical.choice`. That
rejects `sorryAx` and the axioms `native_decide` introduces.

When a theorem is added to `GamenProofs/`, add its name here.
-/

namespace GamenProofsTests

open Gamen GamenProofs

#assert_kernel_only
  -- Spec
  holds_iff_abbrev holds_implies
  -- Bridge
  allM_correct anyM_correct satisfies_correct satisfies_eq_true_iff isTrueIn_correct
  -- WellFormed
  forIn_ok_all foldl_insert_succ mkFrame_wellFormed mkModel_wellFormed
  -- NNF
  nnf_basic_and_holds isBasic_toNNF isBasic_pushNeg holds_toNNF holds_pushNeg satisfies_toNNF
  -- Order: lexicographic helpers, Atom, Formula, Sign, Prefix, PrefixedFormula
  then_eq_eq then_swap lex_isLE_trans lex_formula lex_inst
  atom_compare_eq atom_compare_eq_iff
  cmp_of_ne ctorIdx_eq_of_eq cmp_eq_iff_of_ne cmp_eq_iff formula_compare_eq_iff
  swap_of_ne cmp_swap_rev cmp_swap formula_compare_swap nat_le_of_isLE idx_le_of_isLE
  trans_of_idx cmp_isLE_trans formula_compare_isLE_trans
  sign_compare_eq_iff sign_compare_swap sign_compare_isLE_trans
  prefix_compare_eq prefix_compare_eq_iff
  pf_compare_eq pf_compare_eq_iff pf_compare_swap pf_compare_isLE_trans
  formula_beq_iff sign_beq_iff
  -- Tableau.Branch: Defs 6.3-6.4, invariants, Prop 6.5
  prefixOK_mono interp_congr formulas_append mem_append onBranch_append coherent_append
  inv_append contains_iff_mem_formulas addUnique_spec satWith_addUnique_same
  isChildOf_iff extend_isChildOf mem_childrenOf freshPrefix_def freshPrefix_eq
  freshPrefix_isChildOf extend_inj freshPrefix_not_mem fresh_prefixOK fresh_not_onBranch
  closed_unsat mem_ofList_formulas inv_ofList satWith_ofList_root
  -- Tableau.Rules: Tables 6.1-6.2
  onBranch_of_mem stack_same split_same propositionalRule_sound onBranch_of_child
  boxTrueRule_sound diamondFalseRule_sound prefix_ext interp_extend satPF_congr stack_fresh
  boxFalseRule_sound diamondTrueRule_sound sound_of_noRule futureRules_noRule
  futureBoxTrueRule_sound futureBoxFalseRule_sound futureDiamondTrueRule_sound
  futureDiamondFalseRule_sound tryRules_sound tryPriority1_K_sound
  -- Tableau.Step: one expansion step
  onBranch_sameContent inv_sameContent sat_sameContent good_stack getElem!_mem forIn_early
  tryPriority1Pass_sound tryWitnessPass_K tryWitnessCreatingPass_sound tryBoxFalsePass_sound
  tryDiamondTruePass_sound tryBetaPass_sound orElse_eq_some applyAllRules_K_sound
  -- Tableau.Soundness: Theorem 6.6, Corollary 6.7
  find_zip_get mem_set_of_ne self_mem_set mem_splice mem_splice_of_ne finished_ne_closed
  go_sound buildTableau_K_sound proofAssumptions_spec tableauProves_K_sound
  tableauConsistent_K_sound tableauProves_K_entails
  -- Generalization over a semantic class (B&D §6.6)
  kClass_satIn_iff onBranch_addUnique_same closed_unsatIn tryPriority1_sound good_of_goodIn
  tryWitnessPass_sound applyAllRules_sound go_soundIn buildTableau_soundIn satIn_ofList_root
  tableauProves_soundIn tableauConsistent_soundIn entails_of_holds systemK_prefix systemK_witness
  -- Tableau.Systems: Table 6.3 rules (Props 6.10-6.14)
  symmetric_of_refl_eucl single_same parentOf_spec parent_onBranch
  tBoxRule_sound tDiamondRule_sound dBoxRule_sound dDiamondRule_sound bBoxRule_sound
  bDiamondRule_sound fourBoxRule_sound fourDiamondRule_sound fourRBoxRule_sound
  fourRDiamondRule_sound
  -- Tableau.Systems: Table 6.4
  systemKT_rules systemKT_witness tableauProves_KT_sound tableauConsistent_KT_sound
  tableauProves_KT_entails
  systemKD_rules systemKD_witness tableauProves_KD_sound tableauConsistent_KD_sound
  tableauProves_KD_entails
  systemK4_rules systemK4_witness tableauProves_K4_sound tableauConsistent_K4_sound
  tableauProves_K4_entails
  systemKB_rules systemKB_witness tableauProves_KB_sound tableauConsistent_KB_sound
  tableauProves_KB_entails
  systemS4_rules systemS4_witness tableauProves_S4_sound tableauConsistent_S4_sound
  tableauProves_S4_entails
  systemS5_rules systemS5_witness tableauProves_S5_sound tableauConsistent_S5_sound
  tableauProves_S5_entails
  -- Correspondence: Std helpers
  treeSet_all_eq_toList_all treeSet_all_eq_true mem_singleton holds_p_valP
  -- Correspondence: Table 2.1 properties vs. FrameProperties checks
  isSerial_iff isReflexive_iff isSymmetric_iff isTransitive_iff isEuclidean_iff
  -- Correspondence: Prop 1.19, Prop 1.13, Theorem 2.1, Theorem 2.6, Def 2.5
  k_valid necessitation
  table21_D table21_T table21_B table21_four table21_five
  thm26_D thm26_T thm26_B thm26_four thm26_five
  defines_D defines_T defines_B defines_four defines_five
  satisfies_T

-- `isBasic` is B&D Definition 1.2 plus `↔`, and nothing else.
#guard (Formula.box (.implies (.atom "p") (.diamond (.atom "q")))).isBasic
#guard (Formula.iff (.atom "p") (.atom "q")).isBasic
#guard !(Formula.futureBox (.atom "p")).isBasic
#guard !(Formula.knowledge "a" (.atom "p")).isBasic
#guard !(Formula.stit "a" (.atom "p")).isBasic
#guard !(Formula.and (.atom "p") (.next (.atom "q"))).isBasic

-- The order on formulas is unchanged by the hand-written `Formula.cmp`
-- (constructor order, then fields); `Tests/FormulaOrder.lean` checks it
-- against the derived order at scale.
#guard compare (Formula.atom "p") (.atom "q") == .lt
#guard compare (Formula.box .bot) (.and .bot .bot) == .gt
#guard compare (Formula.knowledge "a" .bot) (.knowledge "b" .bot) == .lt

end GamenProofsTests

/-! Non-vacuity for the Table 6.4 theorems: each system proves its
characteristic axiom, and K and K4 do not prove T. -/
namespace SystemsNonVacuity
open Gamen
def p : Formula := .atomF ⟨"p"⟩
#guard tableauProves systemKT 100 [] (.implies (.box p) p) == .definitely true
#guard tableauProves systemKD 100 [] (.implies (.box p) (.diamond p)) == .definitely true
#guard tableauProves systemK4 100 [] (.implies (.box p) (.box (.box p))) == .definitely true
#guard tableauProves systemKB 100 [] (.implies p (.box (.diamond p))) == .definitely true
#guard tableauProves systemS4 100 [] (.implies (.box p) (.box (.box p))) == .definitely true
#guard tableauProves systemS5 100 [] (.implies (.diamond p) (.box (.diamond p))) == .definitely true
#guard tableauProves systemK 100 [] (.implies (.box p) p) == .definitely false
#guard tableauProves systemK4 100 [] (.implies (.box p) p) == .definitely false
end SystemsNonVacuity
