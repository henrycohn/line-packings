module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08.Bounds

/-! # Gram checks for row 30312 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram0_right.bind (run row30312Orientation.signs 27 0xa651652121a6a162615265a16571a295a975615265a16571a76121a6615265a1657121a6615265a1657121a6617276a121a6615265a1))).map Grid.toRows)
private def box30312_8_gram48_run0 : Option (Grid 12) := box30312_8_gram48_run0Rows.map Grid.ofRows
private theorem box30312_8_gram48_run0_eq : (box30312_8_gram0_right.bind (run row30312Orientation.signs 27 0xa651652121a6a162615265a16571a295a975615265a16571a76121a6615265a1657121a6615265a1657121a6617276a121a6615265a1)) = box30312_8_gram48_run0 := by decide +kernel

private theorem box30312_8_gram48_run : box30312_8_gram0_right.bind (run row30312Orientation.signs 27 0xa651652121a6a162615265a16571a295a975615265a16571a76121a6615265a1657121a6615265a1657121a6617276a121a6615265a1) = box30312_8_gram48_run0 :=
  box30312_8_gram48_run0_eq

def box30312_8_gram48 : Tree 12 := .close 27 0xa651652121a6a162615265a16571a295a975615265a16571a76121a6615265a1657121a6615265a1657121a6617276a121a6615265a1
theorem box30312_8_gram48_checked : box30312_8_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
