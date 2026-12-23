import Std

namespace ShanDenseSemantics.ExactMoment

/-- Pure integer-algebra splice. The displayed graph identities are hypotheses,
so this theorem does not claim they have all been proved for the used/leave graph. -/
theorem signed_moment_scalar
    (m S2 S3 W E T score P D A I J K U : Int)
    (score_def : 2*score = 6*(D-P))
    (pair_def : 2*P + S2 = m^2 + 2*m)
    (all_def : 6*A = m^3 - 3*m^2 + 2*m)
    (compl_def : D+I+J = A+K)
    (inter_edge_def : 2*I = (m-2)*(S2-3*m))
    (wedge_def : 2*K = S3 + 9*m^2 - 8*S2 - 2*W + 12*m)
    (inter_triangle_def : 6*J = S3 - 3*S2 + 6*U)
    (used_triangle_def : 6*U = 2184 - 234*m + 12*S2 - 6*T)
    (energy_def : 2*W = 13*S2 - 2*S3 - E) :
    2*score = m^3 + 30*m^2 + 248*m - (3*m+63)*S2 +
      8*S3 - 2184 + 3*E + 6*T := by
  have exp_edge : (m-2)*(S2-3*m) =
      m*S2 - 2*S2 - 3*m^2 + 6*m := by grind
  have exp_target : (3*m+63)*S2 = 3*(m*S2) + 63*S2 := by grind
  rw [exp_edge] at inter_edge_def
  rw [exp_target]
  omega

#print axioms signed_moment_scalar

end ShanDenseSemantics.ExactMoment
