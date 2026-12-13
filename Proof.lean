/-
Entry-point verification file for JSP-000415 / Erdős Problem #518.
Re-exports all main theorems from `JSP415` and prints their axiom dependencies.
-/
import JSP415

#check @JSP415.gerencser_gyarfas_partition
#check @JSP415.erdos_gyarfas_lower_bound
#check @JSP415.monoCoverNum_one
#check @JSP415.prop_additive_bound
#check @JSP415.erdos_518
#check @JSP415.erdos_518_exact_cover_number
#check @JSP415.erdos_518_simpleGraph

#print axioms JSP415.gerencser_gyarfas_partition
#print axioms JSP415.erdos_gyarfas_lower_bound
#print axioms JSP415.monoCoverNum_one
#print axioms JSP415.prop_additive_bound
#print axioms JSP415.erdos_518
#print axioms JSP415.erdos_518_exact_cover_number
#print axioms JSP415.erdos_518_simpleGraph
