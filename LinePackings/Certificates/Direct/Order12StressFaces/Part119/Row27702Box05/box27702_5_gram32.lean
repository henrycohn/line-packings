module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

/-! # Gram checks for row 27702 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_5_gram32_run : box27702_5_gram31_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram31_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram31_left

private def box27702_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram31_left 0 0 3 11 (-84877869871879) false).map Grid.toRows)
private def box27702_5_gram32_left : Option (Grid 12) := box27702_5_gram32_leftRows.map Grid.ofRows
private theorem box27702_5_gram32_left_eq : splitChild? row27702Orientation.signs box27702_5_gram31_left 0 0 3 11 (-84877869871879) false = box27702_5_gram32_left := by decide +kernel

private def box27702_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram31_left 0 0 3 11 (-84877869871879) true).map Grid.toRows)
private def box27702_5_gram32_right : Option (Grid 12) := box27702_5_gram32_rightRows.map Grid.ofRows
private theorem box27702_5_gram32_right_eq : splitChild? row27702Orientation.signs box27702_5_gram31_left 0 0 3 11 (-84877869871879) true = box27702_5_gram32_right := by decide +kernel

private def box27702_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram32_left.bind (run row27702Orientation.signs 2 0x61b363b9))).map Grid.toRows)
private def box27702_5_gram33_run0 : Option (Grid 12) := box27702_5_gram33_run0Rows.map Grid.ofRows
private theorem box27702_5_gram33_run0_eq : (box27702_5_gram32_left.bind (run row27702Orientation.signs 2 0x61b363b9)) = box27702_5_gram33_run0 := by decide +kernel

private theorem box27702_5_gram33_run : box27702_5_gram32_left.bind (run row27702Orientation.signs 2 0x61b363b9) = box27702_5_gram33_run0 :=
  box27702_5_gram33_run0_eq

private def box27702_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram33_run0 0 0 1 11 (40641725694742) false).map Grid.toRows)
private def box27702_5_gram33_left : Option (Grid 12) := box27702_5_gram33_leftRows.map Grid.ofRows
private theorem box27702_5_gram33_left_eq : splitChild? row27702Orientation.signs box27702_5_gram33_run0 0 0 1 11 (40641725694742) false = box27702_5_gram33_left := by decide +kernel

private def box27702_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram33_run0 0 0 1 11 (40641725694742) true).map Grid.toRows)
private def box27702_5_gram33_right : Option (Grid 12) := box27702_5_gram33_rightRows.map Grid.ofRows
private theorem box27702_5_gram33_right_eq : splitChild? row27702Orientation.signs box27702_5_gram33_run0 0 0 1 11 (40641725694742) true = box27702_5_gram33_right := by decide +kernel

private def box27702_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram33_left.bind (run row27702Orientation.signs 29 0x321032b992b621b661b3b26361926132b3212130321032b992b6b263213032b992b6b26332b1321021b0b29692b6b210b03191b39143b04343b1))).map Grid.toRows)
private def box27702_5_gram34_run0 : Option (Grid 12) := box27702_5_gram34_run0Rows.map Grid.ofRows
private theorem box27702_5_gram34_run0_eq : (box27702_5_gram33_left.bind (run row27702Orientation.signs 29 0x321032b992b621b661b3b26361926132b3212130321032b992b6b263213032b992b6b26332b1321021b0b29692b6b210b03191b39143b04343b1)) = box27702_5_gram34_run0 := by decide +kernel

private theorem box27702_5_gram34_run : box27702_5_gram33_left.bind (run row27702Orientation.signs 29 0x321032b992b621b661b3b26361926132b3212130321032b992b6b263213032b992b6b26332b1321021b0b29692b6b210b03191b39143b04343b1) = box27702_5_gram34_run0 :=
  box27702_5_gram34_run0_eq

def box27702_5_gram34 : Tree 12 := .close 29 0x321032b992b621b661b3b26361926132b3212130321032b992b6b263213032b992b6b26332b1321021b0b29692b6b210b03191b39143b04343b1
private theorem box27702_5_gram34_checked : box27702_5_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram34_run (by decide +kernel)

private def box27702_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram33_right.bind (run row27702Orientation.signs 6 0x321021b0b031b04343b1b041))).map Grid.toRows)
private def box27702_5_gram35_run0 : Option (Grid 12) := box27702_5_gram35_run0Rows.map Grid.ofRows
private theorem box27702_5_gram35_run0_eq : (box27702_5_gram33_right.bind (run row27702Orientation.signs 6 0x321021b0b031b04343b1b041)) = box27702_5_gram35_run0 := by decide +kernel

private theorem box27702_5_gram35_run : box27702_5_gram33_right.bind (run row27702Orientation.signs 6 0x321021b0b031b04343b1b041) = box27702_5_gram35_run0 :=
  box27702_5_gram35_run0_eq

private def box27702_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram35_run0 0 0 3 11 (-105065641323251) false).map Grid.toRows)
private def box27702_5_gram35_left : Option (Grid 12) := box27702_5_gram35_leftRows.map Grid.ofRows
private theorem box27702_5_gram35_left_eq : splitChild? row27702Orientation.signs box27702_5_gram35_run0 0 0 3 11 (-105065641323251) false = box27702_5_gram35_left := by decide +kernel

private def box27702_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram35_run0 0 0 3 11 (-105065641323251) true).map Grid.toRows)
private def box27702_5_gram35_right : Option (Grid 12) := box27702_5_gram35_rightRows.map Grid.ofRows
private theorem box27702_5_gram35_right_eq : splitChild? row27702Orientation.signs box27702_5_gram35_run0 0 0 3 11 (-105065641323251) true = box27702_5_gram35_right := by decide +kernel

private def box27702_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram35_left.bind (run row27702Orientation.signs 32 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b261326121303210ba8552638163613285b1326152b021b08563b263816365b1b261326161b36193321091b3859321b086b963b9a3b891b8a1b598b381b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_5_gram36_run0 : Option (Grid 12) := box27702_5_gram36_run0Rows.map Grid.ofRows
private theorem box27702_5_gram36_run0_eq : (box27702_5_gram35_left.bind (run row27702Orientation.signs 32 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b261326121303210ba8552638163613285b1326152b021b08563b263816365b1b261326161b36193321091b3859321b086b963b9a3b891b8a1b598b381b3ba5343b150b1b031)) = box27702_5_gram36_run0 := by decide +kernel

private def box27702_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram36_run0.bind (run row27702Orientation.signs 25 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b26132612130))).map Grid.toRows)
private def box27702_5_gram36_run32 : Option (Grid 12) := box27702_5_gram36_run32Rows.map Grid.ofRows
private theorem box27702_5_gram36_run32_eq : (box27702_5_gram36_run0.bind (run row27702Orientation.signs 25 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b26132612130)) = box27702_5_gram36_run32 := by decide +kernel

private theorem box27702_5_gram36_run : box27702_5_gram35_left.bind (run row27702Orientation.signs 57 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b261326121303210ba8552638163613285b1326152b021b08563b263816365b1b261326161b36193321091b3859321b086b963b9a3b891b8a1b598b381b3ba5343b150b1b031) = box27702_5_gram36_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b261326121303210ba8552638163613285b1326152b021b08563b263816365b1b261326161b36193321091b3859321b086b963b9a3b891b8a1b598b381b3ba5343b150b1b031 box27702_5_gram36_run0_eq (box27702_5_gram36_run32_eq)

def box27702_5_gram36 : Tree 12 := .close 57 0x32a5a274a4b3a25343b2a47252b142b1b261b4212130321042a7ba85a4b3b263a253613285b1a2b152b142b1b261326121303210ba8552638163613285b1326152b021b08563b263816365b1b261326161b36193321091b3859321b086b963b9a3b891b8a1b598b381b3ba5343b150b1b031
private theorem box27702_5_gram36_checked : box27702_5_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram36_run (by decide +kernel)

private def box27702_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram35_right.bind (run row27702Orientation.signs 13 0x321032b992b6b2632130321032b992b6b26321b0b21063b9b031))).map Grid.toRows)
private def box27702_5_gram37_run0 : Option (Grid 12) := box27702_5_gram37_run0Rows.map Grid.ofRows
private theorem box27702_5_gram37_run0_eq : (box27702_5_gram35_right.bind (run row27702Orientation.signs 13 0x321032b992b6b2632130321032b992b6b26321b0b21063b9b031)) = box27702_5_gram37_run0 := by decide +kernel

private theorem box27702_5_gram37_run : box27702_5_gram35_right.bind (run row27702Orientation.signs 13 0x321032b992b6b2632130321032b992b6b26321b0b21063b9b031) = box27702_5_gram37_run0 :=
  box27702_5_gram37_run0_eq

def box27702_5_gram37 : Tree 12 := .close 13 0x321032b992b6b2632130321032b992b6b26321b0b21063b9b031
private theorem box27702_5_gram37_checked : box27702_5_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram37_run (by decide +kernel)

def box27702_5_gram35 : Tree 12 := .split 6 0x321021b0b031b04343b1b041 3 11 (-105065641323251) box27702_5_gram36 box27702_5_gram37
private theorem box27702_5_gram35_checked : box27702_5_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram35_run box27702_5_gram35_left_eq box27702_5_gram35_right_eq box27702_5_gram36_checked box27702_5_gram37_checked

def box27702_5_gram33 : Tree 12 := .split 2 0x61b363b9 1 11 (40641725694742) box27702_5_gram34 box27702_5_gram35
private theorem box27702_5_gram33_checked : box27702_5_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram33_run box27702_5_gram33_left_eq box27702_5_gram33_right_eq box27702_5_gram34_checked box27702_5_gram35_checked

private def box27702_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram32_right.bind (run row27702Orientation.signs 27 0x321032b1b26121306120321032b6b163b261603121b06120b21063b9b094609464b361b3b341b431b031403143b961b565b3b04343b1))).map Grid.toRows)
private def box27702_5_gram38_run0 : Option (Grid 12) := box27702_5_gram38_run0Rows.map Grid.ofRows
private theorem box27702_5_gram38_run0_eq : (box27702_5_gram32_right.bind (run row27702Orientation.signs 27 0x321032b1b26121306120321032b6b163b261603121b06120b21063b9b094609464b361b3b341b431b031403143b961b565b3b04343b1)) = box27702_5_gram38_run0 := by decide +kernel

private theorem box27702_5_gram38_run : box27702_5_gram32_right.bind (run row27702Orientation.signs 27 0x321032b1b26121306120321032b6b163b261603121b06120b21063b9b094609464b361b3b341b431b031403143b961b565b3b04343b1) = box27702_5_gram38_run0 :=
  box27702_5_gram38_run0_eq

def box27702_5_gram38 : Tree 12 := .close 27 0x321032b1b26121306120321032b6b163b261603121b06120b21063b9b094609464b361b3b341b431b031403143b961b565b3b04343b1
private theorem box27702_5_gram38_checked : box27702_5_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram38_run (by decide +kernel)

def box27702_5_gram32 : Tree 12 := .split 0 0x0 3 11 (-84877869871879) box27702_5_gram33 box27702_5_gram38
theorem box27702_5_gram32_checked : box27702_5_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram32_run box27702_5_gram32_left_eq box27702_5_gram32_right_eq box27702_5_gram33_checked box27702_5_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
