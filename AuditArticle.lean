import AM11V97StandardWitness
import AM11V99Localize
import AM11V99Open
import AM11V99Radius
import AM13AbstractColour
import AM13ArticleMain
import AM13ArticleSpectrum
import AM13BoundedLift
import AM13ColourLocalize
import AM13ColourMain
import AM13ColourPhysical
import AM13CompressionCatalogue
import AM13Cube
import AM13CubeCoordinates
import AM13Geometry
import AM13Grid
import AM13IncidenceFibres
import AM13ObservationReindex
import AM13OptimumReindex
import AM13PassParity
import AM13PathOptimum
import AM13PhysicalCompression
import AM13PhysicalLocalize
import AM13PrescribedFull
import AM13Reindex
import AM13SelectedFamily
import AM13SplitLP
import AM13SplitTree
import AM13Tree
import CP07V96Incidence
import CP07V98Metric
import CP07V99Compression
import CP07V99CoverLift
import M08V88BuildSelect
import TIR3ActiveIncidence
import TIR3AffineArticle
import TIR3ArticleDefinitions
import TIR3ArticleMoments
import TIR3ArticleRegional
import TIR3BalancedArticle
import TIR3BlockConsequences
import TIR3CutMarginals
import TIR3CutVertices
import TIR3DiamondArticle
import TIR3DiamondConnected
import TIR3DiamondIteration
import TIR3DiamondPhysicalLP
import TIR3K4Statement
import TIR3MasterClassification
import TIR3MasterLayers
import TIR3MomentDimension
import TIR3MomentQueryCount
import TIR3MomentRecover
import TIR3MomentSupport
import TIR3OriginalClosedRigidity
import TIR3OriginalOptimumPairs
import TIR3OriginalPairSeparator
import TIR3ParityExample
import TIR3RegionPartBinding
import TIR3RegionWeightsArticle
import TIR3Section103
import TIR3TerminalMasks
import TIR3TricolourCapacity

set_option pp.universes true
#check CP07V98.radius_comm
#print axioms CP07V98.radius_comm
#check CP07V98.radius_eq_zero_iff
#print axioms CP07V98.radius_eq_zero_iff
#check CP07V98.radius_nonneg
#print axioms CP07V98.radius_nonneg
#check CP07V98.radius_reindex
#print axioms CP07V98.radius_reindex
#check CP07V98.radius_triangle
#print axioms CP07V98.radius_triangle
#check TIR2.AM11.V97.standard_tree_witness
#print axioms TIR2.AM11.V97.standard_tree_witness
#check TIR2.AM13.AbstractColour.manuscript_catalogue
#print axioms TIR2.AM13.AbstractColour.manuscript_catalogue
#check TIR2.AM13.Article.arbitrary_integer_lift_rank_ge
#print axioms TIR2.AM13.Article.arbitrary_integer_lift_rank_ge
#check TIR2.AM13.Article.boolean_cube_of_hamming
#print axioms TIR2.AM13.Article.boolean_cube_of_hamming
#check TIR2.AM13.Article.bounded_lift_with_local_paths
#print axioms TIR2.AM13.Article.bounded_lift_with_local_paths
#check TIR2.AM13.Article.physical_cube_of_opening
#print axioms TIR2.AM13.Article.physical_cube_of_opening
#check TIR2.AM13.Article.tagMask_disjoint
#print axioms TIR2.AM13.Article.tagMask_disjoint
#check TIR2.AM13.Colour.compressed_colour_bound
#print axioms TIR2.AM13.Colour.compressed_colour_bound
#check TIR2.AM13.Colour.physical_colour_bound
#print axioms TIR2.AM13.Colour.physical_colour_bound
#check TIR2.AM13.Compression.physical_compression_bounds
#print axioms TIR2.AM13.Compression.physical_compression_bounds
#check TIR2.AM13.Compression.physical_data_kernel
#print axioms TIR2.AM13.Compression.physical_data_kernel
#check TIR2.AM13.Compression.physical_kernel_dimension
#print axioms TIR2.AM13.Compression.physical_kernel_dimension
#check TIR2.AM13.Compression.physical_singleton_circuits
#print axioms TIR2.AM13.Compression.physical_singleton_circuits
#check TIR2.AM13.Grid.manuscript_grid
#print axioms TIR2.AM13.Grid.manuscript_grid
#check TIR2.AM13.Grid.radius_one_example
#print axioms TIR2.AM13.Grid.radius_one_example
#check TIR2.AM13.Grid.radius_three_example
#print axioms TIR2.AM13.Grid.radius_three_example
#check TIR2.AM13.Tree.all_even_constructed
#print axioms TIR2.AM13.Tree.all_even_constructed
#check TIR2.AM13.Tree.all_even_optimal
#print axioms TIR2.AM13.Tree.all_even_optimal
#check TIR2.AM13.Tree.empty_is_canonical
#print axioms TIR2.AM13.Tree.empty_is_canonical
#check TIR2.AM13.Tree.family_of_actual_edges
#print axioms TIR2.AM13.Tree.family_of_actual_edges
#check TIR2.AM13.Tree.geometry_of_opening
#print axioms TIR2.AM13.Tree.geometry_of_opening
#check TIR2.AM13.Tree.minimum_in_mechanism
#print axioms TIR2.AM13.Tree.minimum_in_mechanism
#check TIR2.AM13.Tree.opened_cell_tree
#print axioms TIR2.AM13.Tree.opened_cell_tree
#check TIR2.AM13.Tree.path_order_minimum
#print axioms TIR2.AM13.Tree.path_order_minimum
#check TIR2.AM13.Tree.prescribed_tree_joint
#print axioms TIR2.AM13.Tree.prescribed_tree_joint
#check TIR2.AM13.Tree.quotient_cut_iff
#print axioms TIR2.AM13.Tree.quotient_cut_iff
#check TIR2.AM13.Tree.reindex_observation_spectrum
#print axioms TIR2.AM13.Tree.reindex_observation_spectrum
#check TIR2.AM13.Tree.reindex_open_optimum
#print axioms TIR2.AM13.Tree.reindex_open_optimum
#check TIR2.AM13.Tree.split_literal_two_terminal
#print axioms TIR2.AM13.Tree.split_literal_two_terminal
#check TIR2.AM13.all_even_iff_passages_agree
#print axioms TIR2.AM13.all_even_iff_passages_agree
#check TIR2.AM13.article_component_equilibrium
#print axioms TIR2.AM13.article_component_equilibrium
#check TIR2.AM13.article_no_small_odd
#print axioms TIR2.AM13.article_no_small_odd
#check TIR2.AM13.article_observation_spectrum
#print axioms TIR2.AM13.article_observation_spectrum
#check TIR2.AM13.article_passage_localization
#print axioms TIR2.AM13.article_passage_localization
#check TIR2.AM13.article_radius_formula
#print axioms TIR2.AM13.article_radius_formula
#check TIR2.AM13.difference_parity
#print axioms TIR2.AM13.difference_parity
#check TIR2.AM13.exactly_half_masks_odd
#print axioms TIR2.AM13.exactly_half_masks_odd
#check TIR2.AM13.incidence_fibre_card
#print axioms TIR2.AM13.incidence_fibre_card
#check TIR2.AM13.parity_classes_equinumerous
#print axioms TIR2.AM13.parity_classes_equinumerous
#check TIR2.CP07.V96.incidence_finrank
#print axioms TIR2.CP07.V96.incidence_finrank
#check TIR2.CP07.V96.incidence_range_eq_ker
#print axioms TIR2.CP07.V96.incidence_range_eq_ker
#check TIR2.CP07.V99.AM11.canonical_selected_card
#print axioms TIR2.CP07.V99.AM11.canonical_selected_card
#check TIR2.CP07.V99.AM11.closeMinimal
#print axioms TIR2.CP07.V99.AM11.closeMinimal
#check TIR2.CP07.V99.AM11.no_radius_one_or_three_structural_two
#print axioms TIR2.CP07.V99.AM11.no_radius_one_or_three_structural_two
#check TIR2.CP07.V99.AM11.picked_cover
#print axioms TIR2.CP07.V99.AM11.picked_cover
#check TIR2.CP07.V99.AM11.picked_noTrio
#print axioms TIR2.CP07.V99.AM11.picked_noTrio
#check TIR2.CP07.V99.AM11.picked_onlyStars
#print axioms TIR2.CP07.V99.AM11.picked_onlyStars
#check TIR2.CP07.V99.AM11.radius_decomp
#print axioms TIR2.CP07.V99.AM11.radius_decomp
#check TIR2.CP07.V99.AM11.three_marked_impossible_structural
#print axioms TIR2.CP07.V99.AM11.three_marked_impossible_structural
#check TIR2.CP07.V99.literal_compressed_iff
#print axioms TIR2.CP07.V99.literal_compressed_iff
#check TIR2.CP07.V99.partition_iff
#print axioms TIR2.CP07.V99.partition_iff
#check TIR2.CP07.V99.relationEquiv
#print axioms TIR2.CP07.V99.relationEquiv
#check TIR2.CP07.V99.relation_subset_image
#print axioms TIR2.CP07.V99.relation_subset_image
#check TIR2.V87.AM13.admissible_partition_upper
#print axioms TIR2.V87.AM13.admissible_partition_upper
#check TIR2.V87.AM13.arbitrary_canonical_open_circuit
#print axioms TIR2.V87.AM13.arbitrary_canonical_open_circuit
#check TIR2.V87.AM13.arbitrary_labelling_optimum
#print axioms TIR2.V87.AM13.arbitrary_labelling_optimum
#check TIR2.V87.AM13.arbitrary_literal_saturation
#print axioms TIR2.V87.AM13.arbitrary_literal_saturation
#check TIR2.V87.AM13.arbitrary_literal_slack
#print axioms TIR2.V87.AM13.arbitrary_literal_slack
#check TIR2.V88.Separators.simultaneous_partition
#print axioms TIR2.V88.Separators.simultaneous_partition
#check TIR3.ActiveIncidence.local_terminal_table_matches_heritage
#print axioms TIR3.ActiveIncidence.local_terminal_table_matches_heritage
#check TIR3.ActiveIncidence.parity_is_three_occurrences
#print axioms TIR3.ActiveIncidence.parity_is_three_occurrences
#check TIR3.ActiveIncidence.retained_endpoints_agree
#print axioms TIR3.ActiveIncidence.retained_endpoints_agree
#check TIR3.AffineArticle.path_star_dimension_distinction
#print axioms TIR3.AffineArticle.path_star_dimension_distinction
#check TIR3.AffineArticle.physical_path_dimension
#print axioms TIR3.AffineArticle.physical_path_dimension
#check TIR3.AffineArticle.physical_star_dimension
#print axioms TIR3.AffineArticle.physical_star_dimension
#check TIR3.AffineArticle.proposition_9_2
#print axioms TIR3.AffineArticle.proposition_9_2
#check TIR3.ArticleDefinitions.admissible
#print axioms TIR3.ArticleDefinitions.admissible
#check TIR3.ArticleDefinitions.canonical_admissible
#print axioms TIR3.ArticleDefinitions.canonical_admissible
#check TIR3.BalancedArticle.all_eligible
#print axioms TIR3.BalancedArticle.all_eligible
#check TIR3.BalancedArticle.theorem_9_1
#print axioms TIR3.BalancedArticle.theorem_9_1
#check TIR3.CutVertices.vertex_count
#print axioms TIR3.CutVertices.vertex_count
#check TIR3.DiamondArticle.proposition_10_2
#print axioms TIR3.DiamondArticle.proposition_10_2
#check TIR3.DiamondConnected.expanded_biconnected
#print axioms TIR3.DiamondConnected.expanded_biconnected
#check TIR3.DiamondIteration.infinite_family
#print axioms TIR3.DiamondIteration.infinite_family
#check TIR3.DiamondPhysicalLP.affine_weights
#print axioms TIR3.DiamondPhysicalLP.affine_weights
#check TIR3.K4FullLP.article_theorem_10_1
#print axioms TIR3.K4FullLP.article_theorem_10_1
#check TIR3.MasterClassification.article_classification
#print axioms TIR3.MasterClassification.article_classification
#check TIR3.MasterClassification.article_exact_count_and_metric
#print axioms TIR3.MasterClassification.article_exact_count_and_metric
#check TIR3.MasterClassification.article_exact_layers
#print axioms TIR3.MasterClassification.article_exact_layers
#check TIR3.MetricMoments.catalogue_identifiability
#print axioms TIR3.MetricMoments.catalogue_identifiability
#check TIR3.MetricMoments.component_is_partition_fibre
#print axioms TIR3.MetricMoments.component_is_partition_fibre
#check TIR3.MetricMoments.even_odd_example
#print axioms TIR3.MetricMoments.even_odd_example
#check TIR3.MetricMoments.first_moment_marginal
#print axioms TIR3.MetricMoments.first_moment_marginal
#check TIR3.MetricMoments.identifiability_fixed
#print axioms TIR3.MetricMoments.identifiability_fixed
#check TIR3.MetricMoments.kernel_dimension
#print axioms TIR3.MetricMoments.kernel_dimension
#check TIR3.MetricMoments.marginals_determine_means
#print axioms TIR3.MetricMoments.marginals_determine_means
#check TIR3.MetricMoments.moment_query_lower
#print axioms TIR3.MetricMoments.moment_query_lower
#check TIR3.MetricMoments.moment_query_upper
#print axioms TIR3.MetricMoments.moment_query_upper
#check TIR3.MetricMoments.power_spectrum
#print axioms TIR3.MetricMoments.power_spectrum
#check TIR3.MetricMoments.proposition_11_2
#print axioms TIR3.MetricMoments.proposition_11_2
#check TIR3.OriginalClosedRigidity.original_closed_rigidity
#print axioms TIR3.OriginalClosedRigidity.original_closed_rigidity
#check TIR3.OriginalOptimumPairs.article_passage_pairs
#print axioms TIR3.OriginalOptimumPairs.article_passage_pairs
#check TIR3.OriginalPairSeparator.article_pair_separators
#print axioms TIR3.OriginalPairSeparator.article_pair_separators
#check TIR3.RegionWeightsArticle.coordinates
#print axioms TIR3.RegionWeightsArticle.coordinates
#check TIR3.Support.lcm_blocks
#print axioms TIR3.Support.lcm_blocks
#check TIR3.Support.literal_block_rank
#print axioms TIR3.Support.literal_block_rank
#check TIR3.Support.optimal_blocks
#print axioms TIR3.Support.optimal_blocks
#check TIR3.Support.proposition_10_3_denominator
#print axioms TIR3.Support.proposition_10_3_denominator
#check TIR3.Support.support_factorization
#print axioms TIR3.Support.support_factorization
#check TIR3.TerminalMasks.only_opening_may_be_active
#print axioms TIR3.TerminalMasks.only_opening_may_be_active
#check TIR3.TerminalMasks.terminal_flags_and_charges
#print axioms TIR3.TerminalMasks.terminal_flags_and_charges
#check TIR3.TricolourCapacity.component_capacity
#print axioms TIR3.TricolourCapacity.component_capacity
