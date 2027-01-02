import YangMills.LiteralSU3CollarGaussianConditional

/-!
Focused audit for the activated collar small-field event / averaged Gibbs mass.

Source attribution:
- Wilson lattice action: K. G. Wilson, "Confinement of Quarks",
  Phys. Rev. D 10 (1974), 2445-2459, DOI 10.1103/PhysRevD.10.2445.
- Maximal-tree gauge fixing / factorization: K. Osterwalder and E. Seiler,
  "Gauge Field Theories on a Lattice", Annals of Physics 110 (1978), 440-471,
  DOI 10.1016/0003-4916(78)90039-8.
- Small-field/collar localization and Gaussian-scale chart control:
  T. Bałaban, "Large Field Renormalization. I. The Basic Step of the R Operation",
  Commun. Math. Phys. 122 (1989), 175-202, DOI 10.1007/BF01257412;
  B. C. Hall, Lie Groups, Lie Algebras, and Representations, 2nd ed.,
  Springer GTM 222, 2015, DOI 10.1007/978-3-319-13467-3.

This test does NOT claim a selected internal fibre mass lower bound; it audits
only the unconditional/marginal literal Wilson probability lower bound for the
collar small-field event.
-/

namespace RequestProject.YangMills

#check su3CollarSmallFieldLinkPred
#check su3CollarSmallFieldEvent
#check su3CollarSmallFieldColSet
#check su3_even_L_collar_small_field_prob

#print axioms su3_even_L_collar_small_field_prob

end RequestProject.YangMills
