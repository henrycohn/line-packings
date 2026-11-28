module

public import LinePackings.Certificates.Geometry.SphericalStressKernel
public import LinePackings.Certificates.Geometry.StressBranchCheck

/-! # The two finite checks on a stress support -/

@[expose] public section
namespace LinePackings.Certificates.Schur

noncomputable def Programs.resolves (programs : Programs) (t mask : ℕ) : Bool :=
  programs.covers mask && StressBranchCheck.check t mask

end LinePackings.Certificates.Schur
