module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Certificates.Cases.PackedHints
public import LinePackings.Certificates.Map.AngleKernel
public import LinePackings.Census.PackedDisk.Tables.Order11
public import Lean.ToExpr
public import LinePackings.Certificates.Cases.PackedHints
public import LinePackings.Certificates.Angles.Parameters
public import LinePackings.Certificates.Cases.AngleMasks

/-! # 11-line map certificates for AnglesBatch0

-/

@[expose] public section

namespace LinePackings.Certificates.Cases.Order11.AnglesBatch0
open LinePackings.Certificates.Map LinePackings.Census.PackedDisk LinePackings.Certificates.PackedHints

def idx0 : List Nat := [36818]

def hints0 : List Nat :=
  (eval% ([[[(page 38 0x3a2508430000001818188f83b05a603051000982003c2b09e30400a81001d1d16f8fd400600980022c9a8760c40500880300000d8002e810000000200d861000055ca246050378000c800000036220b0000024d43a0a0038000d85037810058000000001800400480040000d8941000088057db7480500400480020000d89030000d89430000d8984000088044000000002bedba407009 0)]]] : List (List (List Nat)))).map fromPages

theorem ok0 : angleChunk par11 tab11 idx0 hints0 = true := by decide +kernel

def localIdx0 := selectedRows idx0 0x1
theorem localOk0 : localRowsB hints0 0x1 = true := by decide +kernel

end LinePackings.Certificates.Cases.Order11.AnglesBatch0
