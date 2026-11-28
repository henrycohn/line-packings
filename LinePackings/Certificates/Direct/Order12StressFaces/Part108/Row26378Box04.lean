module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26378_4_start : Option (Grid 12) := box26378_4_startRows.map Grid.ofRows
private theorem box26378_4_start_eq : (some (angleStart row26378Pattern row26378Cuts (206743370393976, 207112806300908))) = box26378_4_start := by decide +kernel

private def box26378_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_start.bind (run row26378Orientation.signs 17 0xa29792a7a29792a770a37395a0412160321073a5a0439043504354a1a34160312160))).map Grid.toRows)
private def box26378_4_gram0_run0 : Option (Grid 12) := box26378_4_gram0_run0Rows.map Grid.ofRows
private theorem box26378_4_gram0_run0_eq : (box26378_4_start.bind (run row26378Orientation.signs 17 0xa29792a7a29792a770a37395a0412160321073a5a0439043504354a1a34160312160)) = box26378_4_gram0_run0 := by decide +kernel

private theorem box26378_4_gram0_run : box26378_4_start.bind (run row26378Orientation.signs 17 0xa29792a7a29792a770a37395a0412160321073a5a0439043504354a1a34160312160) = box26378_4_gram0_run0 :=
  box26378_4_gram0_run0_eq

private def box26378_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_4_gram0_run0 0 0 4 5 (129366020148848) false).map Grid.toRows)
private def box26378_4_gram0_left : Option (Grid 12) := box26378_4_gram0_leftRows.map Grid.ofRows
private theorem box26378_4_gram0_left_eq : splitChild? row26378Orientation.signs box26378_4_gram0_run0 0 0 4 5 (129366020148848) false = box26378_4_gram0_left := by decide +kernel

private def box26378_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_4_gram0_run0 0 0 4 5 (129366020148848) true).map Grid.toRows)
private def box26378_4_gram0_right : Option (Grid 12) := box26378_4_gram0_rightRows.map Grid.ofRows
private theorem box26378_4_gram0_right_eq : splitChild? row26378Orientation.signs box26378_4_gram0_run0 0 0 4 5 (129366020148848) true = box26378_4_gram0_right := by decide +kernel

private def box26378_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_gram0_left.bind (run row26378Orientation.signs 1 0x7495))).map Grid.toRows)
private def box26378_4_gram1_run0 : Option (Grid 12) := box26378_4_gram1_run0Rows.map Grid.ofRows
private theorem box26378_4_gram1_run0_eq : (box26378_4_gram0_left.bind (run row26378Orientation.signs 1 0x7495)) = box26378_4_gram1_run0 := by decide +kernel

private theorem box26378_4_gram1_run : box26378_4_gram0_left.bind (run row26378Orientation.signs 1 0x7495) = box26378_4_gram1_run0 :=
  box26378_4_gram1_run0_eq

private def box26378_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_4_gram1_run0 0 0 4 5 (90492627072818) false).map Grid.toRows)
private def box26378_4_gram1_left : Option (Grid 12) := box26378_4_gram1_leftRows.map Grid.ofRows
private theorem box26378_4_gram1_left_eq : splitChild? row26378Orientation.signs box26378_4_gram1_run0 0 0 4 5 (90492627072818) false = box26378_4_gram1_left := by decide +kernel

private def box26378_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_4_gram1_run0 0 0 4 5 (90492627072818) true).map Grid.toRows)
private def box26378_4_gram1_right : Option (Grid 12) := box26378_4_gram1_rightRows.map Grid.ofRows
private theorem box26378_4_gram1_right_eq : splitChild? row26378Orientation.signs box26378_4_gram1_run0 0 0 4 5 (90492627072818) true = box26378_4_gram1_right := by decide +kernel

private def box26378_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_gram1_left.bind (run row26378Orientation.signs 32 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a1768186717051a3415341a04150413290b39892a7a4957395a19571959354735491549054b953b05387a154a1a2715210b3987495a195719571949354915453415041))).map Grid.toRows)
private def box26378_4_gram2_run0 : Option (Grid 12) := box26378_4_gram2_run0Rows.map Grid.ofRows
private theorem box26378_4_gram2_run0_eq : (box26378_4_gram1_left.bind (run row26378Orientation.signs 32 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a1768186717051a3415341a04150413290b39892a7a4957395a19571959354735491549054b953b05387a154a1a2715210b3987495a195719571949354915453415041)) = box26378_4_gram2_run0 := by decide +kernel

private def box26378_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_gram2_run0.bind (run row26378Orientation.signs 32 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a17681))).map Grid.toRows)
private def box26378_4_gram2_run32 : Option (Grid 12) := box26378_4_gram2_run32Rows.map Grid.ofRows
private theorem box26378_4_gram2_run32_eq : (box26378_4_gram2_run0.bind (run row26378Orientation.signs 32 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a17681)) = box26378_4_gram2_run32 := by decide +kernel

private def box26378_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_gram2_run32.bind (run row26378Orientation.signs 5 0x21606140214042b660b5))).map Grid.toRows)
private def box26378_4_gram2_run64 : Option (Grid 12) := box26378_4_gram2_run64Rows.map Grid.ofRows
private theorem box26378_4_gram2_run64_eq : (box26378_4_gram2_run32.bind (run row26378Orientation.signs 5 0x21606140214042b660b5)) = box26378_4_gram2_run64 := by decide +kernel

private theorem box26378_4_gram2_run : box26378_4_gram1_left.bind (run row26378Orientation.signs 69 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a1768186717051a3415341a04150413290b39892a7a4957395a19571959354735491549054b953b05387a154a1a2715210b3987495a195719571949354915453415041) = box26378_4_gram2_run64 :=
  run_from_eq row26378Orientation.signs 32 37 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a1768186717051a3415341a04150413290b39892a7a4957395a19571959354735491549054b953b05387a154a1a2715210b3987495a195719571949354915453415041 box26378_4_gram2_run0_eq (run_from_eq row26378Orientation.signs 32 5 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a17681 box26378_4_gram2_run32_eq (box26378_4_gram2_run64_eq))

def box26378_4_gram2 : Tree 12 := .close 69 0x21606140214042b660b521a4b453b2536072764276815341504142a032a0869096406540a2405240b398b09842b6a4957495a054b493b293b09380935273b953b453607287a154a1768186717051a3415341a04150413290b39892a7a4957395a19571959354735491549054b953b05387a154a1a2715210b3987495a195719571949354915453415041
private theorem box26378_4_gram2_checked : box26378_4_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box26378_4_gram2_run (by decide +kernel)

private def box26378_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_gram1_right.bind (run row26378Orientation.signs 30 0x32b9b3a892a7a297b9a5ba759275327592b352b3b953b753b732325052b3b753b253325052733250a3955273ba5373505210b3987395705353415041))).map Grid.toRows)
private def box26378_4_gram3_run0 : Option (Grid 12) := box26378_4_gram3_run0Rows.map Grid.ofRows
private theorem box26378_4_gram3_run0_eq : (box26378_4_gram1_right.bind (run row26378Orientation.signs 30 0x32b9b3a892a7a297b9a5ba759275327592b352b3b953b753b732325052b3b753b253325052733250a3955273ba5373505210b3987395705353415041)) = box26378_4_gram3_run0 := by decide +kernel

private theorem box26378_4_gram3_run : box26378_4_gram1_right.bind (run row26378Orientation.signs 30 0x32b9b3a892a7a297b9a5ba759275327592b352b3b953b753b732325052b3b753b253325052733250a3955273ba5373505210b3987395705353415041) = box26378_4_gram3_run0 :=
  box26378_4_gram3_run0_eq

def box26378_4_gram3 : Tree 12 := .close 30 0x32b9b3a892a7a297b9a5ba759275327592b352b3b953b753b732325052b3b753b253325052733250a3955273ba5373505210b3987395705353415041
private theorem box26378_4_gram3_checked : box26378_4_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box26378_4_gram3_run (by decide +kernel)

def box26378_4_gram1 : Tree 12 := .split 1 0x7495 4 5 (90492627072818) box26378_4_gram2 box26378_4_gram3
private theorem box26378_4_gram1_checked : box26378_4_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_4_gram1_run box26378_4_gram1_left_eq box26378_4_gram1_right_eq box26378_4_gram2_checked box26378_4_gram3_checked

private def box26378_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_4_gram0_right.bind (run row26378Orientation.signs 7 0x754054977495745074a570535041))).map Grid.toRows)
private def box26378_4_gram4_run0 : Option (Grid 12) := box26378_4_gram4_run0Rows.map Grid.ofRows
private theorem box26378_4_gram4_run0_eq : (box26378_4_gram0_right.bind (run row26378Orientation.signs 7 0x754054977495745074a570535041)) = box26378_4_gram4_run0 := by decide +kernel

private theorem box26378_4_gram4_run : box26378_4_gram0_right.bind (run row26378Orientation.signs 7 0x754054977495745074a570535041) = box26378_4_gram4_run0 :=
  box26378_4_gram4_run0_eq

def box26378_4_gram4 : Tree 12 := .close 7 0x754054977495745074a570535041
private theorem box26378_4_gram4_checked : box26378_4_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_4_gram4_run (by decide +kernel)

def box26378_4_gram0 : Tree 12 := .split 17 0xa29792a7a29792a770a37395a0412160321073a5a0439043504354a1a34160312160 4 5 (129366020148848) box26378_4_gram1 box26378_4_gram4
private theorem box26378_4_gram0_checked : box26378_4_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_4_start = true :=
  Tree.checkToFrom_split_eq box26378_4_gram0_run box26378_4_gram0_left_eq box26378_4_gram0_right_eq box26378_4_gram1_checked box26378_4_gram4_checked

def box26378_4 : CoherenceTree 12 := .box box26378_4_gram0

theorem box26378_4_checked : box26378_4.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26378_4_gram0)
    box26378_4_start_eq box26378_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
