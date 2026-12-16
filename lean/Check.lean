import ModularBoxes.Definitions
import ModularBoxes.Interfaces
import ModularBoxes.Witness
import ModularBoxes.Grid
import ModularBoxes.RootDistance
import ModularBoxes.ArchBounds
import Radical.Base
import Radical.Plane
import Radical.Basis
import Radical.Arcs
import Radical.Tones
import Radical.Parseval
import Radical.Variation
import Radical.Sampling
import PolySieve.Resultant
import PolySieve.CriticalValues
import PolySieve.Pullback
import PolySieve.RadicalBudget
import PolySieve.Weight
import PolySieve.Rigidity
import PolySieve.Projection
import PolySieve.Direction
import PolySieve.Transport
import PolySieve.Change
import PolySieve.Form
import PolySieve.Height
import PolySieve.BoxCount
import PolySieve.Lattice
import PolySieve.Tiles
import PolySieve.Growth
import PolySieve.Scale
import PolySieve.Block
import PolySieve.Dyadic
import PolySieve.Sieve
import PolySieve.Inputs
import PolySieve.LocalCount
import PolySieve.GlobalCount
import PolySieve.Order
import PolySieve.Padding
import PolySieve.CriticalLength
import PolySieve.Probe
import PolySieve.Congruence
import PolySieve.Progressions
import PolySieve.StepSize
import PolySieve.Shifted
import PolySieve.ShiftCluster
import PolySieve.Corollary
import PolySieve.Cubic
import PolySieve.Divisors
import PolySieve.Products
import PolySieve.Multiplicity
import PolySieve.BoxUpper
import PolySieve.BoxLower
import PolySieve.Box
import PolySieve.Excess
import PolySieve.Obstruction
import PolySieve.ProductPolynomial

/- Definitions used in the statements below. -/
#print ModularBoxes.TwoDimVojtaReduction
#print ModularBoxes.CurveIntegralParametrisation
#print ModularBoxes.BirationalComponent
#print PolySieve.CriticalRoots
#print PolySieve.CriticalData
#print PolySieve.Weight
#print PolySieve.BoxBound
#print PolySieve.Dyadic
#print PolySieve.LocalBound
#print RadicalSieve.phase
#print RadicalSieve.signal
#print RadicalSieve.energy
#print PolySieve.reduced
#print PolySieve.inputs
#print PolySieve.modulus
#print PolySieve.familySum
#print PolySieve.ratios
#print PolySieve.best
#print PolySieve.delta
#print PolySieve.mainTerm
#print PolySieve.shifted
#print PolySieve.companion
#print PolySieve.box
#print PolySieve.productModulus
#print PolySieve.boxDelta
#print PolySieve.fibre
#print PolySieve.rStar
#print PolySieve.criticalN
#print PolySieve.gainExp
#print PolySieve.benchmark

/- Geometric hypotheses and nonempty instances. -/
#check ModularBoxes.reduction_interface_exact
#print axioms ModularBoxes.reduction_interface_exact
#check ModularBoxes.curve_interface_exact
#print axioms ModularBoxes.curve_interface_exact
#check ModularBoxes.reduction_witness
#print axioms ModularBoxes.reduction_witness
#check ModularBoxes.curve_witness
#print axioms ModularBoxes.curve_witness
#check ModularBoxes.near_root
#print axioms ModularBoxes.near_root
#check ModularBoxes.arch_bound
#print axioms ModularBoxes.arch_bound

/- Critical values, the derivative and the radical. -/
#check PolySieve.sylvester_identity
#print axioms PolySieve.sylvester_identity
#check PolySieve.resultant_ne
#print axioms PolySieve.resultant_ne
#check PolySieve.criticalRes_roots
#print axioms PolySieve.criticalRes_roots
#check PolySieve.criticalRes_ne
#print axioms PolySieve.criticalRes_ne
#check PolySieve.critical_poly
#print axioms PolySieve.critical_poly
#check PolySieve.deriv_order
#print axioms PolySieve.deriv_order
#check PolySieve.pullback_complex
#print axioms PolySieve.pullback_complex
#check PolySieve.pullback_rat
#print axioms PolySieve.pullback_rat
#check PolySieve.resultant_integral_ne
#print axioms PolySieve.resultant_integral_ne
#check PolySieve.critical_values
#print axioms PolySieve.critical_values
#check PolySieve.radical_bound
#print axioms PolySieve.radical_bound
#check PolySieve.CriticalData.rad_bound
#print axioms PolySieve.CriticalData.rad_bound
#check PolySieve.gcd_res
#print axioms PolySieve.gcd_res
#check PolySieve.CriticalData.hit
#print axioms PolySieve.CriticalData.hit

/- Degree comparison, change of variables and equation counting. -/
#check PolySieve.top_after_substitution
#print axioms PolySieve.top_after_substitution
#check PolySieve.weight_rigidity
#print axioms PolySieve.weight_rigidity
#check PolySieve.piece_projection
#print axioms PolySieve.piece_projection
#check PolySieve.projected_count
#print axioms PolySieve.projected_count
#check PolySieve.weighted_projection
#print axioms PolySieve.weighted_projection
#check PolySieve.choose_direction
#print axioms PolySieve.choose_direction
#check PolySieve.transport_top
#print axioms PolySieve.transport_top
#check PolySieve.change_coordinates
#print axioms PolySieve.change_coordinates
#check PolySieve.test_degree
#print axioms PolySieve.test_degree
#check PolySieve.test_height
#print axioms PolySieve.test_height
#check PolySieve.test_hit
#print axioms PolySieve.test_hit
#check PolySieve.count_on_equation
#print axioms PolySieve.count_on_equation
#check PolySieve.eventual_box
#print axioms PolySieve.eventual_box

/- Lattice rectangles, tiles and uniform local counting. -/
#check RadicalSieve.Plane.shortest
#print axioms RadicalSieve.Plane.shortest
#check RadicalSieve.Plane.reduced_area
#print axioms RadicalSieve.Plane.reduced_area
#check PolySieve.reduced_length
#print axioms PolySieve.reduced_length
#check PolySieve.lattice_box
#print axioms PolySieve.lattice_box
#check PolySieve.width_area
#print axioms PolySieve.width_area
#check PolySieve.tile_count
#print axioms PolySieve.tile_count
#check PolySieve.eventual_regular
#print axioms PolySieve.eventual_regular
#check PolySieve.scale_area
#print axioms PolySieve.scale_area
#check PolySieve.scale_gap
#print axioms PolySieve.scale_gap
#check PolySieve.repeated_value
#print axioms PolySieve.repeated_value
#check PolySieve.block_count
#print axioms PolySieve.block_count
#check PolySieve.dyadic_bound
#print axioms PolySieve.dyadic_bound
#check PolySieve.numerator_unique
#print axioms PolySieve.numerator_unique
#check PolySieve.eventually_local
#print axioms PolySieve.eventually_local
#check PolySieve.cluster_bound
#print axioms PolySieve.cluster_bound

/- Exponential sums and optimal constants. -/
#check RadicalSieve.wave_integral
#print axioms RadicalSieve.wave_integral
#check RadicalSieve.change_integral
#print axioms RadicalSieve.change_integral
#check RadicalSieve.gallagher_sampling
#print axioms RadicalSieve.gallagher_sampling
#check PolySieve.signal_interval
#print axioms PolySieve.signal_interval
#check PolySieve.energy_interval
#print axioms PolySieve.energy_interval
#check PolySieve.modulus_exact
#print axioms PolySieve.modulus_exact
#check PolySieve.polynomial_exact
#print axioms PolySieve.polynomial_exact
#check PolySieve.sample
#print axioms PolySieve.sample
#check PolySieve.ratios_nonempty
#print axioms PolySieve.ratios_nonempty
#check PolySieve.ratios_bdd
#print axioms PolySieve.ratios_bdd
#check PolySieve.family_le
#print axioms PolySieve.family_le
#check PolySieve.delta_upper
#print axioms PolySieve.delta_upper
#check PolySieve.theorem_one
#print axioms PolySieve.theorem_one

/- Padding and the subcritical bound. -/
#check PolySieve.pad_signal
#print axioms PolySieve.pad_signal
#check PolySieve.pad_energy
#print axioms PolySieve.pad_energy
#check PolySieve.best_mono
#print axioms PolySieve.best_mono
#check PolySieve.critical_term
#print axioms PolySieve.critical_term
#check PolySieve.proposition_three
#print axioms PolySieve.proposition_three

/- Unconditional clusters and shifted powers. -/
#check PolySieve.single_frequency
#print axioms PolySieve.single_frequency
#check PolySieve.cluster_gain
#print axioms PolySieve.cluster_gain
#check PolySieve.rational_hit
#print axioms PolySieve.rational_hit
#check PolySieve.right_closed_class
#print axioms PolySieve.right_closed_class
#check PolySieve.left_closed_multiples
#print axioms PolySieve.left_closed_multiples
#check PolySieve.lower_from_steps
#print axioms PolySieve.lower_from_steps
#check PolySieve.shifted_degree
#print axioms PolySieve.shifted_degree
#check PolySieve.avoiding_step
#print axioms PolySieve.avoiding_step
#check PolySieve.shifted_cluster
#print axioms PolySieve.shifted_cluster
#check PolySieve.shifted_eventual_input
#print axioms PolySieve.shifted_eventual_input
#check PolySieve.shifted_lower
#print axioms PolySieve.shifted_lower
#check PolySieve.corollary_two
#print axioms PolySieve.corollary_two
#check PolySieve.empty_delta
#print axioms PolySieve.empty_delta
#check PolySieve.small_shift_example
#print axioms PolySieve.small_shift_example
#check PolySieve.cubic_lower
#print axioms PolySieve.cubic_lower
#check PolySieve.cubic_upper
#print axioms PolySieve.cubic_upper
#check PolySieve.cubic_limit
#print axioms PolySieve.cubic_limit

/- Product moduli and the proposed multivariate bound. -/
#check PolySieve.companion_eval
#print axioms PolySieve.companion_eval
#check PolySieve.companion_degree
#print axioms PolySieve.companion_degree
#check PolySieve.companion_growth
#print axioms PolySieve.companion_growth
#check PolySieve.box_iff
#print axioms PolySieve.box_iff
#check PolySieve.box_definition
#print axioms PolySieve.box_definition
#check PolySieve.rStar_exact
#print axioms PolySieve.rStar_exact
#check PolySieve.divisor_subpower
#print axioms PolySieve.divisor_subpower
#check PolySieve.multiplicity
#print axioms PolySieve.multiplicity
#check PolySieve.box_comparison
#print axioms PolySieve.box_comparison
#check PolySieve.box_upper
#print axioms PolySieve.box_upper
#check PolySieve.product_fraction
#print axioms PolySieve.product_fraction
#check PolySieve.box_cluster
#print axioms PolySieve.box_cluster
#check PolySieve.box_lower
#print axioms PolySieve.box_lower
#check PolySieve.theorem_four
#print axioms PolySieve.theorem_four
#check PolySieve.critical_excess
#print axioms PolySieve.critical_excess
#check PolySieve.hm_failure_power
#print axioms PolySieve.hm_failure_power
#check PolySieve.hm_obstruction
#print axioms PolySieve.hm_obstruction
