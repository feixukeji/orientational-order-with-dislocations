import Orientation

/-! `main` proves the proposition `Theorem1` of `Orientation/Statement.lean`.
Reductions used on the way keep their explicit hypotheses. -/

#check Orientation.Theorem1

-- Model, finite-volume rigidity, partition function and local moments
#print axioms Orientation.edge_mem_iff
#print axioms Orientation.face_up
#print axioms Orientation.face_down
#print axioms Orientation.curl_d
#print axioms Orientation.curl_B
#print axioms Orientation.inactive_curl
#print axioms Orientation.inactive_B
#print axioms Orientation.rigid
#print axioms Orientation.coercive
#print axioms Orientation.penalty_lower
#print axioms Orientation.slipTail
#print axioms Orientation.volume_cell
#print axioms Orientation.slice_mass
#print axioms Orientation.density_upper
#print axioms Orientation.tilted_moment
#print axioms Orientation.normalized
#print axioms Orientation.local_normalized
#print axioms Orientation.observable_moments
#print axioms Orientation.Pd_injective
#print axioms Orientation.closed_potential
#print axioms Orientation.sum_curl
#print axioms Orientation.adjoint
#print axioms Orientation.charge_adjoint

-- Separation, Airy tests, Gram inequality and positivity
#print axioms Orientation.convex_step
#print axioms Orientation.airy_identity
#print axioms Orientation.stress_pairing
#print axioms Orientation.airy_pairing
#print axioms Orientation.AiryTests.one_test
#print axioms Orientation.gram_bound
#print axioms Orientation.activity
#print axioms Orientation.factor_pos
#print axioms Orientation.factor_pair
#print axioms Orientation.symmetric_product

-- Finite-support Korn, decomposition, moment and orientation reductions
#print axioms Orientation.triangle_korn
#print axioms Orientation.korn
#print axioms Orientation.korn_finset
#print axioms Orientation.dual_potential
#print axioms Orientation.stress_extension
#print axioms Orientation.split_test
#print axioms Orientation.variance_of_cosine
#print axioms Orientation.edge_of_joint
#print axioms Orientation.omega_moment
#print axioms Orientation.orientation_of_edge
#print axioms Orientation.order_of_joint
#print axioms Orientation.beta_threshold
#print axioms Orientation.finite_of_concentration

-- Charge and spectrum
#print axioms Orientation.charge_of_joint
#print axioms Orientation.entry_integrable
#print axioms Orientation.spectrum_form
#print axioms Orientation.spectrum_nonneg
#print axioms Orientation.spectrum_zero
#print axioms Orientation.pol_lipschitz
#print axioms Orientation.spectrum_of_lip

-- Position
#print axioms Orientation.routes_exist
#print axioms Orientation.reciprocal_integer
#print axioms Orientation.position_path
#print axioms Orientation.fan_estimate
#print axioms Orientation.axis_green
#print axioms Orientation.green
#print axioms Orientation.path_estimate
#print axioms Orientation.path_split
#print axioms Orientation.position_lower

-- Response
#print axioms Orientation.strain_dual
#print axioms Orientation.strain_lipschitz
#print axioms Orientation.strain_pair
#print axioms Orientation.strain_variance
#print axioms Orientation.tilt_domain
#print axioms Orientation.free_cgf
#print axioms Orientation.hessian_bounds
#print axioms Orientation.response_of_lip

-- Rotation
#print axioms Orientation.B_rotate
#print axioms Orientation.P_rotate
#print axioms Orientation.q_rotate
#print axioms Orientation.allowed_rotate
#print axioms Orientation.weight_rotate
#print axioms Orientation.omega_rotate
#print axioms Orientation.measurable_rotate
#print axioms Orientation.breaks_rotation

-- The upper half of (1.5), proved directly on the sample fundamental domain
#print axioms Orientation.sample_domain
#print axioms Orientation.shift_integral
#print axioms Orientation.shift_integrable
#print axioms Orientation.gauge_B
#print axioms Orientation.gauge_q
#print axioms Orientation.gauge_density
#print axioms Orientation.gauge_position
#print axioms Orientation.gaussian_wave
#print axioms Orientation.smooth_bound
#print axioms Orientation.variational_upper
#print axioms Orientation.profile_center
#print axioms Orientation.profile_outside
#print axioms Orientation.profile_cost
#print axioms Orientation.test_stiffness
#print axioms Orientation.position_at_scale
#print axioms Orientation.choose_scale
#print axioms Orientation.position_upper

-- Inversion on the sample cell and the exact second derivative (7.2)
#print axioms Orientation.neg_ambient
#print axioms Orientation.neg_domain
#print axioms Orientation.gauge_inversion
#print axioms Orientation.density_inv
#print axioms Orientation.odd_mean
#print axioms Orientation.mean_edge
#print axioms Orientation.tilt_centered
#print axioms Orientation.hessian

-- Joint/Finite
#print axioms Orientation.finite_volume_of_bounds

-- Joint/Comparison
#print axioms Orientation.joint_of_comparison
#print axioms Orientation.lip_of_comparison
#print axioms Orientation.wrapped_of_comparison
#print axioms Orientation.bounds_of_comparison

-- Joint/Truncation
#print axioms Orientation.weight_factor
#print axioms Orientation.truncated_eq
#print axioms Orientation.truncated_integral
#print axioms Orientation.remove_cutoff

-- Joint/Local
#print axioms Orientation.lattice_gap
#print axioms Orientation.ticket_sum
#print axioms Orientation.localK_bound
#print axioms Orientation.local_mixture

-- Joint/Kernel
#print axioms Orientation.Joint.start
#print axioms Orientation.Joint.Compare.phase
#print axioms Orientation.Joint.Compare.integrate

-- Joint/Gaussian
#print axioms Orientation.Joint.bell_wave
#print axioms Orientation.Joint.Compare.bond
#print axioms Orientation.Joint.Compare.bonds

-- Joint/Pair
#print axioms Orientation.Joint.period_wave
#print axioms Orientation.Joint.pair_wave
#print axioms Orientation.Joint.Compare.pair

-- Joint/Average
#print axioms Orientation.Joint.average
#print axioms Orientation.Joint.Compare.test

-- Joint/Window
#print axioms Orientation.Joint.charge_sub
#print axioms Orientation.Joint.elong_sub
#print axioms Orientation.Joint.window_pair
#print axioms Orientation.Joint.overlap_bounds

-- Joint/Transfer
#print axioms Orientation.Joint.positive_overlap
#print axioms Orientation.Joint.positive_integral

-- Joint/Sample
#print axioms Orientation.Joint.obs_sub
#print axioms Orientation.Joint.sample_comparison
#print axioms Orientation.Joint.sample_core_comparison

-- Joint/Vector
#print axioms Orientation.Joint.Compare.mask
#print axioms Orientation.Joint.Compare.vacuum
#print axioms Orientation.Joint.Compare.cluster

-- Joint/Sites
#print axioms Orientation.Joint.site_small
#print axioms Orientation.Joint.Compare.site
#print axioms Orientation.Joint.site_comparison
#print axioms Orientation.Joint.joint_site_bound

-- Joint/Split
#print axioms Orientation.Joint.vector_orthogonal
#print axioms Orientation.Joint.vector_size
#print axioms Orientation.Joint.vector_pair
#print axioms Orientation.Joint.split_square
#print axioms Orientation.Joint.split_coefficients

-- Joint/Product
#print axioms Orientation.Joint.Compare.block
#print axioms Orientation.Joint.product_compare
#print axioms Orientation.Joint.product_cases
#print axioms Orientation.Joint.product_damping

-- Joint/Branch
#print axioms Orientation.Joint.split_kernel
#print axioms Orientation.Joint.half_compare
#print axioms Orientation.Joint.branch_compare

-- Joint/Paths
#print axioms Orientation.Joint.length_add
#print axioms Orientation.Joint.dual_path

-- Joint/Phase
#print axioms Orientation.Joint.center_bound
#print axioms Orientation.Joint.dot_length
#print axioms Orientation.Joint.cluster_phase
#print axioms Orientation.Joint.lip_close

-- Joint/Multiplicity
#print axioms Orientation.Joint.count_roots
#print axioms Orientation.Joint.root_multiplicity
#print axioms Orientation.Joint.weighted_boxes

-- Joint/Budget
#print axioms Orientation.Joint.absorb
#print axioms Orientation.Joint.local_budget
#print axioms Orientation.Joint.phase_cost

-- Joint/Endpoint
#print axioms Orientation.Joint.endpoint
#print axioms Orientation.Joint.conclusions_of_expansion

-- Joint/Blocks
#print axioms Orientation.Joint.gas_eq
#print axioms Orientation.Joint.gas_insert
#print axioms Orientation.Joint.Block.convex

-- Joint/Initial
#print axioms Orientation.Joint.gas_point
#print axioms Orientation.Joint.mixture_step
#print axioms Orientation.Joint.expand_sites
#print axioms Orientation.Joint.charge_neutral
#print axioms Orientation.Joint.initial_comparison

-- Joint/Transition
#print axioms Orientation.Joint.join_sound
#print axioms Orientation.Joint.expand_pair
#print axioms Orientation.Joint.gas_neutral
#print axioms Orientation.Joint.trim

-- Joint/Scales
#print axioms Orientation.Joint.sep_tri
#print axioms Orientation.Joint.fits_level
#print axioms Orientation.Joint.level_mono
#print axioms Orientation.Joint.stop_mono
#print axioms Orientation.Joint.sound.inside'

-- Joint/Isolation
#print axioms Orientation.Joint.linked.union
#print axioms Orientation.Joint.linked.cut
#print axioms Orientation.Joint.join_isolated

-- Joint/Packing
#print axioms Orientation.Joint.net_covers
#print axioms Orientation.Joint.number_anti
#print axioms Orientation.Joint.tile_count
#print axioms Orientation.Joint.near_count

-- Joint/Fees
#print axioms Orientation.Joint.paid.start
#print axioms Orientation.Joint.paying.move
#print axioms Orientation.Joint.paying.finish
#print axioms Orientation.Joint.Outcome.live'

-- Joint/Invariants
#print axioms Orientation.Joint.weight_join
#print axioms Orientation.Joint.initial_valid
#print axioms Orientation.Joint.valid.move
#print axioms Orientation.Joint.valid.next
#print axioms Orientation.Joint.sparse.move

-- Joint/Separation
#print axioms Orientation.Joint.separation

-- Joint/Selection
#print axioms Orientation.Joint.good_count
#print axioms Orientation.Joint.selected_charge

-- Joint/Counting
#print axioms Orientation.Joint.rectangles
#print axioms Orientation.Joint.count_tests
#print axioms Orientation.Joint.level_total
#print axioms Orientation.Joint.terminal_bounds

-- Joint/Reduction
#print axioms Orientation.Joint.comparison_of_tests
#print axioms Orientation.Joint.conclusions_of_tests

-- Joint/Jet
#print axioms Orientation.Joint.sep_dist
#print axioms Orientation.Joint.SmoothOn.restrict
#print axioms Orientation.Joint.Band.of_estimates
#print axioms Orientation.Joint.Band.times

-- Joint/Ramp
#print axioms Orientation.Joint.ramp_bounds
#print axioms Orientation.Joint.rate_lip
#print axioms Orientation.Joint.ramp_err
#print axioms Orientation.Joint.ramp_band

-- Joint/Cutoff
#print axioms Orientation.Joint.cutoff_one
#print axioms Orientation.Joint.cutoff_zero
#print axioms Orientation.Joint.cutoff_band

-- Joint/Replace
#print axioms Orientation.Joint.replace_inner
#print axioms Orientation.Joint.replace_out
#print axioms Orientation.Joint.replace_flat
#print axioms Orientation.Joint.replace_smooth
#print axioms Orientation.Joint.initial_smooth

-- Joint/Halos
#print axioms Orientation.Joint.exists_wide
#print axioms Orientation.Joint.gap
#print axioms Orientation.Joint.halo_sum

-- Joint/Reserve
#print axioms Orientation.Joint.tiny
#print axioms Orientation.Joint.children
#print axioms Orientation.Joint.affected_card
#print axioms Orientation.Joint.account_step

-- Joint/Protection
#print axioms Orientation.Joint.protect_old
#print axioms Orientation.Joint.protect_new
#print axioms Orientation.Joint.renew_edge
#print axioms Orientation.Joint.renew_block

-- Joint/Patch
#print axioms Orientation.Joint.patch_all
#print axioms Orientation.Joint.mem_region
#print axioms Orientation.Joint.build_jet

-- Joint/StressCost
#print axioms Orientation.Joint.corners
#print axioms Orientation.Joint.adj_dist
#print axioms Orientation.Joint.field_flat
#print axioms Orientation.Joint.stress_flat
#print axioms Orientation.Joint.stress_bound

-- Joint/TestGeometry
#print axioms Orientation.Joint.chosen.small
#print axioms Orientation.Joint.obstructed
#print axioms Orientation.Joint.make_test
#print axioms Orientation.Joint.testShape.support
#print axioms Orientation.Joint.testShape.avoids

-- Joint/Pairing
#print axioms Orientation.Joint.align
#print axioms Orientation.Joint.sum_work
#print axioms Orientation.Joint.own_work
#print axioms Orientation.Joint.other_work

-- Joint/Disjoint
#print axioms Orientation.Joint.distinct_blocks
#print axioms Orientation.Joint.distinct_scales
#print axioms Orientation.Joint.unique_test

-- Joint/Tests
#print axioms Orientation.Joint.event
#print axioms Orientation.Joint.event_inj
#print axioms Orientation.Joint.simultaneous

-- Joint/Results
#print axioms Orientation.joint_characteristic
#print axioms Orientation.joint_conclusions
#print axioms Orientation.concentration
#print axioms Orientation.lip_concentration
#print axioms Orientation.wrapped_concentration
#print axioms Orientation.finite_volume
#print axioms Orientation.FiniteBounds
#print axioms Orientation.Infinite.min_C
#print axioms Orientation.Infinite.cont_kernel
#print axioms Orientation.Infinite.exchange_ref
#print axioms Orientation.Infinite.gibbs_consistent
#print axioms Orientation.Infinite.gibbs_move
#print axioms Orientation.Infinite.dlr_of_weak
#print axioms Orientation.Infinite.kernel_rotate
#print axioms Orientation.Infinite.dlr_rotate
#print axioms Orientation.Infinite.gibbs_limit
#print axioms Orientation.Infinite.weak_exists
#print axioms Orientation.Infinite.lim_sq
#print axioms Orientation.Infinite.state_exists
#print axioms Orientation.Infinite.raw_coeff_lim
#print axioms Orientation.Infinite.blend_limit
#print axioms Orientation.Infinite.spectrum_of_raw
#print axioms Orientation.Infinite.raw_bound
#print axioms Orientation.Infinite.channel_mean_zero
#print axioms Orientation.Infinite.net_bound
#print axioms Orientation.Infinite.spectrum
#print axioms Orientation.Infinite.assemble
#print axioms Orientation.spectrum_mono
#print axioms Orientation.infinite_of_finite_explicit
#print axioms Orientation.infinite_of_finite
#check (Orientation.main : Orientation.Theorem1)
#print axioms Orientation.main
