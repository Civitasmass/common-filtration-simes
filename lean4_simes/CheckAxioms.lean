import Simes

-- Simes/Rat.lean
#print axioms Simes.price_pos
#print axioms Simes.price_anti
#print axioms Simes.price_iff
#print axioms Simes.mix_le
#print axioms Simes.total_nil
#print axioms Simes.total_cons
#print axioms Simes.total_perm
#print axioms Simes.total_congr
#print axioms Simes.total_mono
#print axioms Simes.total_add
#print axioms Simes.total_sub
#print axioms Simes.total_mul
#print axioms Simes.total_zero
#print axioms Simes.total_nonneg
#print axioms Simes.total_swap
#print axioms Simes.sum_change
#print axioms Simes.sum_axis
#print axioms Simes.sum_mix
#print axioms Simes.nodup_map
#print axioms Simes.count_embed
#print axioms Simes.count_mono
#print axioms Simes.hit_mono
#print axioms Simes.simes_mono
#print axioms Simes.hit_all

-- Simes/Primal.lean
#print axioms Simes.cost_leaf
#print axioms Simes.cost_branch
#print axioms Simes.valid_nonneg
#print axioms Simes.join_grid
#print axioms Simes.grid_refl
#print axioms Simes.forces_extend
#print axioms Simes.testHit_sound
#print axioms Simes.checkPaths_sound
#print axioms Simes.checkPrimal_sound
#print axioms Simes.total_append
#print axioms Simes.leaf_expectation
#print axioms Simes.leaf_law
#print axioms Simes.rotate_perm
#print axioms Simes.primal_soundness

-- Simes/Dual.lean
#print axioms Simes.liveTest_sound
#print axioms Simes.exchange_twice
#print axioms Simes.rename_inj
#print axioms Simes.unchanged
#print axioms Simes.rename_self
#print axioms Simes.adapt_sound
#print axioms Simes.checkDual_sound
#print axioms Simes.debit_bounds
#print axioms Simes.word_guarantee

-- Simes/Words.lean
#print axioms Simes.perm_of_inj
#print axioms Simes.live_equivariant
#print axioms Simes.entry_equivariant
#print axioms Simes.rename_word
#print axioms Simes.canonical_coverage
#print axioms Simes.canonical_receipts
#print axioms Simes.canonical_guarantee

-- Simes/Game.lean
#print axioms Simes.capital_branch
#print axioms Simes.pay_le
#print axioms Simes.not_hit
#print axioms Simes.caught_join
#print axioms Simes.stopping_budget
#print axioms Simes.weak_duality_finite

-- Simes/Compression.lean
#print axioms Simes.Compression.scaled
#print axioms Simes.Compression.settle
#print axioms Simes.Compression.edge_sound
#print axioms Simes.Compression.check_sound

-- Simes/BranchAdmissibility.lean
#print axioms Simes.split_spec
#print axioms Simes.split_bounds
#print axioms Simes.reroute_val
#print axioms Simes.reroute_valid
#print axioms Simes.Path.gain_mark
#print axioms Simes.Path.effects
#print axioms Simes.Path.keeps_grid
#print axioms Simes.Path.prior_join
#print axioms Simes.Path.intermediate
#print axioms Simes.Path.forcing
#print axioms Simes.branch_perturbation_theorem

-- Simes/Exact.lean
#print axioms Simes.exact_of_valid
#print axioms Simes.exact_of_checks
#print axioms Simes.Exact.admissible

-- Simes/Dimension.lean
#print axioms Simes.sole_iff
#print axioms Simes.fresh
#print axioms Simes.lower_keeps
#print axioms Simes.lower_grid
#print axioms Simes.lower_forces
#print axioms Simes.lower_cost
#print axioms Simes.embed_cost
#print axioms Simes.embed_valid
#print axioms Simes.embed_val
#print axioms Simes.embed_miss
#print axioms Simes.embed_forces
#print axioms Simes.embed_hit
#print axioms Simes.zero_misses
#print axioms Simes.step_algebra
#print axioms Simes.dimension_witness
#print axioms Simes.strict_monotonicity_step

-- Simes/Certificates.lean
#print axioms Simes.kappa2_exact
#print axioms Simes.kappa3_exact
#print axioms Simes.kappa4_exact
#print axioms Simes.kappa5_exact
#print axioms Simes.simes_admissible_K2
#print axioms Simes.simes_admissible_K3
#print axioms Simes.simes_admissible_K4
#print axioms Simes.simes_admissible_K5

-- Simes/SixPrimal.lean
#print axioms Simes.K6.primal

-- Simes/Six.lean
#print axioms Simes.K6.dual
#print axioms Simes.kappa6_exact
#print axioms Simes.simes_admissible_K6

-- Simes/Admissibility.lean
#print axioms Simes.sorted_corner
#print axioms Simes.forces_imp
#print axioms Simes.Merger.pv_cube
#print axioms Simes.Merger.pv_hit
#print axioms Simes.Merger.reciprocal_corner
#print axioms Simes.Merger.activation
#print axioms Simes.Merger.rot_inj
#print axioms Simes.Merger.rot_cost
#print axioms Simes.Merger.symmetric_admissibility
#print axioms Simes.Merger.valid_scale
#print axioms Simes.Merger.scale_val
#print axioms Simes.Merger.scale_forces
#print axioms Simes.Merger.normalized_hit
#print axioms Simes.Merger.corrected_valid
#print axioms Simes.Merger.sharp_of_exact

-- Simes/EntropyCore.lean
#print axioms Simes.Entropy.mem_interval
#print axioms Simes.Entropy.seg_empty
#print axioms Simes.Entropy.seg_split
#print axioms Simes.Entropy.seg_cons
#print axioms Simes.Entropy.seg_snoc
#print axioms Simes.Entropy.seg_congr
#print axioms Simes.Entropy.seg_mono
#print axioms Simes.Entropy.seg_nonneg
#print axioms Simes.Entropy.seg_zero
#print axioms Simes.Entropy.seg_add
#print axioms Simes.Entropy.seg_sub
#print axioms Simes.Entropy.seg_mul
#print axioms Simes.Entropy.seg_right
#print axioms Simes.Entropy.Group.dpos
#print axioms Simes.Entropy.telescope
#print axioms Simes.Entropy.monotone_fraction
#print axioms Simes.Entropy.f_floor
#print axioms Simes.Entropy.eq1_nonneg
#print axioms Simes.Entropy.contribution_nonneg
#print axioms Simes.Entropy.eq1_point_mass_lower
#print axioms Simes.Entropy.tail_diff
#print axioms Simes.Entropy.max_pos
#print axioms Simes.Entropy.hinge_flip
#print axioms Simes.Entropy.eq3_pre_division_identity
#print axioms Simes.Entropy.eq3_bound
#print axioms Simes.Entropy.tail_bounds
#print axioms Simes.Entropy.eq4_cutoff
#print axioms Simes.Entropy.eq4_failure
#print axioms Simes.Entropy.singleton_sum
#print axioms Simes.Entropy.decompose
#print axioms Simes.Entropy.slope_identity
#print axioms Simes.Entropy.active_nonneg
#print axioms Simes.Entropy.max_support
#print axioms Simes.Entropy.hinge_support
#print axioms Simes.Entropy.piece_support
#print axioms Simes.Entropy.supporting_slope
#print axioms Simes.Entropy.eq1_convex
#print axioms Simes.Entropy.max_loss
#print axioms Simes.Entropy.hinge_loss
#print axioms Simes.Entropy.piece_loss
#print axioms Simes.Entropy.label_loss
#print axioms Simes.Entropy.loss_bound
#print axioms Simes.Entropy.eq5_loss
#print axioms Simes.Entropy.cancel_loss
#print axioms Simes.Entropy.eq5_dilution_bounds
#print axioms Simes.Entropy.dilution_of_failure
#print axioms Simes.Entropy.eq6_subgradient
#print axioms Simes.Entropy.objective_support
#print axioms Simes.Entropy.eq6_comparison
#print axioms Simes.Entropy.same_ceiling
#print axioms Simes.Entropy.one_drop
#print axioms Simes.Entropy.eq6_slope_drop_bound

-- Simes/MonotonePF.lean
#print axioms Simes.PF.capped_increasing
#print axioms Simes.PF.freeze_dominates
#print axioms Simes.PF.monotone_pf_obstruction
#print axioms Simes.PF.grid_tight
#print axioms Simes.PF.monotone_pf_refutation

-- Simes/SupFDR.lean
#print axioms Simes.FDP.one_purchase
#print axioms Simes.FDP.fdp_budget
#print axioms Simes.FDP.endpoint
#print axioms Simes.FDP.interpolate
#print axioms Simes.FDP.endpoint_laws
#print axioms Simes.FDP.piece_of_knots
#print axioms Simes.FDP.supfdr_five_pieces

-- Simes.lean
#print axioms Simes.corrected_simes
