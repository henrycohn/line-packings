module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

/-! # Gram checks for row 30312 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram0_right.bind (run row30312Orientation.signs 32 0x5162615265a16571762121a672a5a16261526571a761762121a6a295a975615265a16571a761762121a672a561526571a761615265a16571615265a16571615265a1657121a6617276a121a6615265a1))).map Grid.toRows)
private def box30312_4_gram40_run0 : Option (Grid 12) := box30312_4_gram40_run0Rows.map Grid.ofRows
private theorem box30312_4_gram40_run0_eq : (box30312_4_gram0_right.bind (run row30312Orientation.signs 32 0x5162615265a16571762121a672a5a16261526571a761762121a6a295a975615265a16571a761762121a672a561526571a761615265a16571615265a16571615265a1657121a6617276a121a6615265a1)) = box30312_4_gram40_run0 := by decide +kernel

private def box30312_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram40_run0.bind (run row30312Orientation.signs 8 0x5162615265a16571762121a672a5a162))).map Grid.toRows)
private def box30312_4_gram40_run32 : Option (Grid 12) := box30312_4_gram40_run32Rows.map Grid.ofRows
private theorem box30312_4_gram40_run32_eq : (box30312_4_gram40_run0.bind (run row30312Orientation.signs 8 0x5162615265a16571762121a672a5a162)) = box30312_4_gram40_run32 := by decide +kernel

private theorem box30312_4_gram40_run : box30312_4_gram0_right.bind (run row30312Orientation.signs 40 0x5162615265a16571762121a672a5a16261526571a761762121a6a295a975615265a16571a761762121a672a561526571a761615265a16571615265a16571615265a1657121a6617276a121a6615265a1) = box30312_4_gram40_run32 :=
  run_from_eq row30312Orientation.signs 32 8 0x5162615265a16571762121a672a5a16261526571a761762121a6a295a975615265a16571a761762121a672a561526571a761615265a16571615265a16571615265a1657121a6617276a121a6615265a1 box30312_4_gram40_run0_eq (box30312_4_gram40_run32_eq)

def box30312_4_gram40 : Tree 12 := .close 40 0x5162615265a16571762121a672a5a16261526571a761762121a6a295a975615265a16571a761762121a672a561526571a761615265a16571615265a16571615265a1657121a6617276a121a6615265a1
theorem box30312_4_gram40_checked : box30312_4_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram40_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
