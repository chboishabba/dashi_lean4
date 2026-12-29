import YangMills.LiteralSU3CollarGaussianConditional

/-!
# Audit surface for the verified finite collar/action split

This test deliberately audits only the constructive finite declarations.  The
conditional Gaussian comparison remains outside the compiled surface until its
source-native measure-theoretic obligations are repaired.
-/

namespace RequestProject.YangMills

#check SU3CollarInternalNonTreeIndex
#check SU3CollarBoundaryNonTreeIndex
#check SU3CollarExternalNonTreeIndex
#check su3CollarInPlaquetteSet
#check su3CollarRestPlaquetteSet
#check su3_collar_action_split
#check su3_collar_action_split_tree_gauge
#check su3_collar_inAction_indep_ext
#check su3_collar_restAction_indep_in

#print axioms su3_collar_action_split
#print axioms su3_collar_action_split_tree_gauge
#print axioms su3_collar_inAction_indep_ext
#print axioms su3_collar_restAction_indep_in

end RequestProject.YangMills
