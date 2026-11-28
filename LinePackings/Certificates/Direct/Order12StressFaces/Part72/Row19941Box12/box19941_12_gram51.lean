module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram19_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_12_gram51_run0 : Option (Grid 12) := box19941_12_gram51_run0Rows.map Grid.ofRows
private theorem box19941_12_gram51_run0_eq : (box19941_12_gram19_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_12_gram51_run0 := by decide +kernel

private theorem box19941_12_gram51_run : box19941_12_gram19_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_12_gram51_run0 :=
  box19941_12_gram51_run0_eq

private def box19941_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram51_run0 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram51_left : Option (Grid 12) := box19941_12_gram51_leftRows.map Grid.ofRows
private theorem box19941_12_gram51_left_eq : splitChild? row19941Orientation.signs box19941_12_gram51_run0 0 0 1 11 (43329746641927) false = box19941_12_gram51_left := by decide +kernel

private def box19941_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram51_run0 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram51_right : Option (Grid 12) := box19941_12_gram51_rightRows.map Grid.ofRows
private theorem box19941_12_gram51_right_eq : splitChild? row19941Orientation.signs box19941_12_gram51_run0 0 0 1 11 (43329746641927) true = box19941_12_gram51_right := by decide +kernel

private def box19941_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram51_left.bind (run row19941Orientation.signs 7 0x81b04371b031b05274b1b251b731))).map Grid.toRows)
private def box19941_12_gram52_run0 : Option (Grid 12) := box19941_12_gram52_run0Rows.map Grid.ofRows
private theorem box19941_12_gram52_run0_eq : (box19941_12_gram51_left.bind (run row19941Orientation.signs 7 0x81b04371b031b05274b1b251b731)) = box19941_12_gram52_run0 := by decide +kernel

private theorem box19941_12_gram52_run : box19941_12_gram51_left.bind (run row19941Orientation.signs 7 0x81b04371b031b05274b1b251b731) = box19941_12_gram52_run0 :=
  box19941_12_gram52_run0_eq

private def box19941_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram52_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram52_left : Option (Grid 12) := box19941_12_gram52_leftRows.map Grid.ofRows
private theorem box19941_12_gram52_left_eq : splitChild? row19941Orientation.signs box19941_12_gram52_run0 0 0 4 11 (43329746641927) false = box19941_12_gram52_left := by decide +kernel

private def box19941_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram52_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram52_right : Option (Grid 12) := box19941_12_gram52_rightRows.map Grid.ofRows
private theorem box19941_12_gram52_right_eq : splitChild? row19941Orientation.signs box19941_12_gram52_run0 0 0 4 11 (43329746641927) true = box19941_12_gram52_right := by decide +kernel

private theorem box19941_12_gram53_run : box19941_12_gram52_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram52_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram52_left

private def box19941_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram52_left 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram53_left : Option (Grid 12) := box19941_12_gram53_leftRows.map Grid.ofRows
private theorem box19941_12_gram53_left_eq : splitChild? row19941Orientation.signs box19941_12_gram52_left 0 0 3 11 (-124759481587752) false = box19941_12_gram53_left := by decide +kernel

private def box19941_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram52_left 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram53_right : Option (Grid 12) := box19941_12_gram53_rightRows.map Grid.ofRows
private theorem box19941_12_gram53_right_eq : splitChild? row19941Orientation.signs box19941_12_gram52_left 0 0 3 11 (-124759481587752) true = box19941_12_gram53_right := by decide +kernel

private def box19941_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram53_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box19941_12_gram54_run0 : Option (Grid 12) := box19941_12_gram54_run0Rows.map Grid.ofRows
private theorem box19941_12_gram54_run0_eq : (box19941_12_gram53_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_12_gram54_run0 := by decide +kernel

private theorem box19941_12_gram54_run : box19941_12_gram53_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_12_gram54_run0 :=
  box19941_12_gram54_run0_eq

private def box19941_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram54_run0 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram54_left : Option (Grid 12) := box19941_12_gram54_leftRows.map Grid.ofRows
private theorem box19941_12_gram54_left_eq : splitChild? row19941Orientation.signs box19941_12_gram54_run0 0 0 1 11 (31696927363952) false = box19941_12_gram54_left := by decide +kernel

private def box19941_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram54_run0 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram54_right : Option (Grid 12) := box19941_12_gram54_rightRows.map Grid.ofRows
private theorem box19941_12_gram54_right_eq : splitChild? row19941Orientation.signs box19941_12_gram54_run0 0 0 1 11 (31696927363952) true = box19941_12_gram54_right := by decide +kernel

private def box19941_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram54_left.bind (run row19941Orientation.signs 25 0x62909260609490439062903164b093b8b94392439143b652605293b850b44253b94354b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram55_run0 : Option (Grid 12) := box19941_12_gram55_run0Rows.map Grid.ofRows
private theorem box19941_12_gram55_run0_eq : (box19941_12_gram54_left.bind (run row19941Orientation.signs 25 0x62909260609490439062903164b093b8b94392439143b652605293b850b44253b94354b143b142b140b1b671b251b731b031)) = box19941_12_gram55_run0 := by decide +kernel

private theorem box19941_12_gram55_run : box19941_12_gram54_left.bind (run row19941Orientation.signs 25 0x62909260609490439062903164b093b8b94392439143b652605293b850b44253b94354b143b142b140b1b671b251b731b031) = box19941_12_gram55_run0 :=
  box19941_12_gram55_run0_eq

def box19941_12_gram55 : Tree 12 := .close 25 0x62909260609490439062903164b093b8b94392439143b652605293b850b44253b94354b143b142b140b1b671b251b731b031
private theorem box19941_12_gram55_checked : box19941_12_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram55_run (by decide +kernel)

private def box19941_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram54_right.bind (run row19941Orientation.signs 32 0x90439362906260526532603263b1903161b0b640321093b82153b94392439143b6526052653250b165205310b21093b850b44253b94354b143b140b1b671b051b731))).map Grid.toRows)
private def box19941_12_gram56_run0 : Option (Grid 12) := box19941_12_gram56_run0Rows.map Grid.ofRows
private theorem box19941_12_gram56_run0_eq : (box19941_12_gram54_right.bind (run row19941Orientation.signs 32 0x90439362906260526532603263b1903161b0b640321093b82153b94392439143b6526052653250b165205310b21093b850b44253b94354b143b140b1b671b051b731)) = box19941_12_gram56_run0 := by decide +kernel

private def box19941_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram56_run0.bind (run row19941Orientation.signs 1 0x9043))).map Grid.toRows)
private def box19941_12_gram56_run32 : Option (Grid 12) := box19941_12_gram56_run32Rows.map Grid.ofRows
private theorem box19941_12_gram56_run32_eq : (box19941_12_gram56_run0.bind (run row19941Orientation.signs 1 0x9043)) = box19941_12_gram56_run32 := by decide +kernel

private theorem box19941_12_gram56_run : box19941_12_gram54_right.bind (run row19941Orientation.signs 33 0x90439362906260526532603263b1903161b0b640321093b82153b94392439143b6526052653250b165205310b21093b850b44253b94354b143b140b1b671b051b731) = box19941_12_gram56_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x90439362906260526532603263b1903161b0b640321093b82153b94392439143b6526052653250b165205310b21093b850b44253b94354b143b140b1b671b051b731 box19941_12_gram56_run0_eq (box19941_12_gram56_run32_eq)

def box19941_12_gram56 : Tree 12 := .close 33 0x90439362906260526532603263b1903161b0b640321093b82153b94392439143b6526052653250b165205310b21093b850b44253b94354b143b140b1b671b051b731
private theorem box19941_12_gram56_checked : box19941_12_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram56_run (by decide +kernel)

def box19941_12_gram54 : Tree 12 := .split 1 0x93b8 1 11 (31696927363952) box19941_12_gram55 box19941_12_gram56
private theorem box19941_12_gram54_checked : box19941_12_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram54_run box19941_12_gram54_left_eq box19941_12_gram54_right_eq box19941_12_gram55_checked box19941_12_gram56_checked

private def box19941_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram53_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram57_run0 : Option (Grid 12) := box19941_12_gram57_run0Rows.map Grid.ofRows
private theorem box19941_12_gram57_run0_eq : (box19941_12_gram53_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram57_run0 := by decide +kernel

private theorem box19941_12_gram57_run : box19941_12_gram53_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram57_run0 :=
  box19941_12_gram57_run0_eq

private def box19941_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram57_run0 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram57_left : Option (Grid 12) := box19941_12_gram57_leftRows.map Grid.ofRows
private theorem box19941_12_gram57_left_eq : splitChild? row19941Orientation.signs box19941_12_gram57_run0 0 0 1 11 (31696927363952) false = box19941_12_gram57_left := by decide +kernel

private def box19941_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram57_run0 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram57_right : Option (Grid 12) := box19941_12_gram57_rightRows.map Grid.ofRows
private theorem box19941_12_gram57_right_eq : splitChild? row19941Orientation.signs box19941_12_gram57_run0 0 0 1 11 (31696927363952) true = box19941_12_gram57_right := by decide +kernel

private def box19941_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram57_left.bind (run row19941Orientation.signs 31 0x409390439062605265329032603240b1502121b06320321093b82153b9439243b0526052653242b1534121b093b850b4b253b943b05254b143b1b031b210))).map Grid.toRows)
private def box19941_12_gram58_run0 : Option (Grid 12) := box19941_12_gram58_run0Rows.map Grid.ofRows
private theorem box19941_12_gram58_run0_eq : (box19941_12_gram57_left.bind (run row19941Orientation.signs 31 0x409390439062605265329032603240b1502121b06320321093b82153b9439243b0526052653242b1534121b093b850b4b253b943b05254b143b1b031b210)) = box19941_12_gram58_run0 := by decide +kernel

private theorem box19941_12_gram58_run : box19941_12_gram57_left.bind (run row19941Orientation.signs 31 0x409390439062605265329032603240b1502121b06320321093b82153b9439243b0526052653242b1534121b093b850b4b253b943b05254b143b1b031b210) = box19941_12_gram58_run0 :=
  box19941_12_gram58_run0_eq

def box19941_12_gram58 : Tree 12 := .close 31 0x409390439062605265329032603240b1502121b06320321093b82153b9439243b0526052653242b1534121b093b850b4b253b943b05254b143b1b031b210
private theorem box19941_12_gram58_checked : box19941_12_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram58_run (by decide +kernel)

private def box19941_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram57_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_12_gram59_run0 : Option (Grid 12) := box19941_12_gram59_run0Rows.map Grid.ofRows
private theorem box19941_12_gram59_run0_eq : (box19941_12_gram57_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_12_gram59_run0 := by decide +kernel

private theorem box19941_12_gram59_run : box19941_12_gram57_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_12_gram59_run0 :=
  box19941_12_gram59_run0_eq

def box19941_12_gram59 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_12_gram59_checked : box19941_12_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram59_run (by decide +kernel)

def box19941_12_gram57 : Tree 12 := .split 1 0xb031 1 11 (31696927363952) box19941_12_gram58 box19941_12_gram59
private theorem box19941_12_gram57_checked : box19941_12_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram57_run box19941_12_gram57_left_eq box19941_12_gram57_right_eq box19941_12_gram58_checked box19941_12_gram59_checked

def box19941_12_gram53 : Tree 12 := .split 0 0x0 3 11 (-124759481587752) box19941_12_gram54 box19941_12_gram57
private theorem box19941_12_gram53_checked : box19941_12_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram53_run box19941_12_gram53_left_eq box19941_12_gram53_right_eq box19941_12_gram54_checked box19941_12_gram57_checked

private def box19941_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram52_right.bind (run row19941Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box19941_12_gram60_run0 : Option (Grid 12) := box19941_12_gram60_run0Rows.map Grid.ofRows
private theorem box19941_12_gram60_run0_eq : (box19941_12_gram52_right.bind (run row19941Orientation.signs 2 0x405154b1)) = box19941_12_gram60_run0 := by decide +kernel

private theorem box19941_12_gram60_run : box19941_12_gram52_right.bind (run row19941Orientation.signs 2 0x405154b1) = box19941_12_gram60_run0 :=
  box19941_12_gram60_run0_eq

private def box19941_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram60_run0 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram60_left : Option (Grid 12) := box19941_12_gram60_leftRows.map Grid.ofRows
private theorem box19941_12_gram60_left_eq : splitChild? row19941Orientation.signs box19941_12_gram60_run0 0 0 3 11 (-124759481587752) false = box19941_12_gram60_left := by decide +kernel

private def box19941_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram60_run0 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram60_right : Option (Grid 12) := box19941_12_gram60_rightRows.map Grid.ofRows
private theorem box19941_12_gram60_right_eq : splitChild? row19941Orientation.signs box19941_12_gram60_run0 0 0 3 11 (-124759481587752) true = box19941_12_gram60_right := by decide +kernel

private def box19941_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram60_left.bind (run row19941Orientation.signs 6 0x74ba81b340b1b731b03143b0))).map Grid.toRows)
private def box19941_12_gram61_run0 : Option (Grid 12) := box19941_12_gram61_run0Rows.map Grid.ofRows
private theorem box19941_12_gram61_run0_eq : (box19941_12_gram60_left.bind (run row19941Orientation.signs 6 0x74ba81b340b1b731b03143b0)) = box19941_12_gram61_run0 := by decide +kernel

private theorem box19941_12_gram61_run : box19941_12_gram60_left.bind (run row19941Orientation.signs 6 0x74ba81b340b1b731b03143b0) = box19941_12_gram61_run0 :=
  box19941_12_gram61_run0_eq

private def box19941_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram61_run0 0 0 4 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram61_left : Option (Grid 12) := box19941_12_gram61_leftRows.map Grid.ofRows
private theorem box19941_12_gram61_left_eq : splitChild? row19941Orientation.signs box19941_12_gram61_run0 0 0 4 11 (54962565919902) false = box19941_12_gram61_left := by decide +kernel

private def box19941_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram61_run0 0 0 4 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram61_right : Option (Grid 12) := box19941_12_gram61_rightRows.map Grid.ofRows
private theorem box19941_12_gram61_right_eq : splitChild? row19941Orientation.signs box19941_12_gram61_run0 0 0 4 11 (54962565919902) true = box19941_12_gram61_right := by decide +kernel

private def box19941_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram61_left.bind (run row19941Orientation.signs 32 0x63756153615265326375653263756532637565326375653263756532637565326375653263756532632075ba605250b4b07370b1b7a1a5b4a1b4b7a474b154b140b1))).map Grid.toRows)
private def box19941_12_gram62_run0 : Option (Grid 12) := box19941_12_gram62_run0Rows.map Grid.ofRows
private theorem box19941_12_gram62_run0_eq : (box19941_12_gram61_left.bind (run row19941Orientation.signs 32 0x63756153615265326375653263756532637565326375653263756532637565326375653263756532632075ba605250b4b07370b1b7a1a5b4a1b4b7a474b154b140b1)) = box19941_12_gram62_run0 := by decide +kernel

private def box19941_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram62_run0.bind (run row19941Orientation.signs 1 0x6375))).map Grid.toRows)
private def box19941_12_gram62_run32 : Option (Grid 12) := box19941_12_gram62_run32Rows.map Grid.ofRows
private theorem box19941_12_gram62_run32_eq : (box19941_12_gram62_run0.bind (run row19941Orientation.signs 1 0x6375)) = box19941_12_gram62_run32 := by decide +kernel

private theorem box19941_12_gram62_run : box19941_12_gram61_left.bind (run row19941Orientation.signs 33 0x63756153615265326375653263756532637565326375653263756532637565326375653263756532632075ba605250b4b07370b1b7a1a5b4a1b4b7a474b154b140b1) = box19941_12_gram62_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x63756153615265326375653263756532637565326375653263756532637565326375653263756532632075ba605250b4b07370b1b7a1a5b4a1b4b7a474b154b140b1 box19941_12_gram62_run0_eq (box19941_12_gram62_run32_eq)

private def box19941_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram62_run32 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram62_left : Option (Grid 12) := box19941_12_gram62_leftRows.map Grid.ofRows
private theorem box19941_12_gram62_left_eq : splitChild? row19941Orientation.signs box19941_12_gram62_run32 0 0 1 11 (31696927363952) false = box19941_12_gram62_left := by decide +kernel

private def box19941_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram62_run32 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram62_right : Option (Grid 12) := box19941_12_gram62_rightRows.map Grid.ofRows
private theorem box19941_12_gram62_right_eq : splitChild? row19941Orientation.signs box19941_12_gram62_run32 0 0 1 11 (31696927363952) true = box19941_12_gram62_right := by decide +kernel

private def box19941_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram62_left.bind (run row19941Orientation.signs 32 0x63406498849686756375869487b360436052653285b164b1b7a175ba649886756375a1b450b4869487b384b381b3b652653285b164b154b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_12_gram63_run0 : Option (Grid 12) := box19941_12_gram63_run0Rows.map Grid.ofRows
private theorem box19941_12_gram63_run0_eq : (box19941_12_gram62_left.bind (run row19941Orientation.signs 32 0x63406498849686756375869487b360436052653285b164b1b7a175ba649886756375a1b450b4869487b384b381b3b652653285b164b154b143b140b1b671b731b031)) = box19941_12_gram63_run0 := by decide +kernel

private def box19941_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram63_run0.bind (run row19941Orientation.signs 1 0x6340))).map Grid.toRows)
private def box19941_12_gram63_run32 : Option (Grid 12) := box19941_12_gram63_run32Rows.map Grid.ofRows
private theorem box19941_12_gram63_run32_eq : (box19941_12_gram63_run0.bind (run row19941Orientation.signs 1 0x6340)) = box19941_12_gram63_run32 := by decide +kernel

private theorem box19941_12_gram63_run : box19941_12_gram62_left.bind (run row19941Orientation.signs 33 0x63406498849686756375869487b360436052653285b164b1b7a175ba649886756375a1b450b4869487b384b381b3b652653285b164b154b143b140b1b671b731b031) = box19941_12_gram63_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x63406498849686756375869487b360436052653285b164b1b7a175ba649886756375a1b450b4869487b384b381b3b652653285b164b154b143b140b1b671b731b031 box19941_12_gram63_run0_eq (box19941_12_gram63_run32_eq)

def box19941_12_gram63 : Tree 12 := .close 33 0x63406498849686756375869487b360436052653285b164b1b7a175ba649886756375a1b450b4869487b384b381b3b652653285b164b154b143b140b1b671b731b031
private theorem box19941_12_gram63_checked : box19941_12_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram63_run (by decide +kernel)

private def box19941_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram62_right.bind (run row19941Orientation.signs 23 0x436263b1b64064988496867575b4869487b384b374b364534253b652653285b174b154b143b140b1b7a1b051b731))).map Grid.toRows)
private def box19941_12_gram64_run0 : Option (Grid 12) := box19941_12_gram64_run0Rows.map Grid.ofRows
private theorem box19941_12_gram64_run0_eq : (box19941_12_gram62_right.bind (run row19941Orientation.signs 23 0x436263b1b64064988496867575b4869487b384b374b364534253b652653285b174b154b143b140b1b7a1b051b731)) = box19941_12_gram64_run0 := by decide +kernel

private theorem box19941_12_gram64_run : box19941_12_gram62_right.bind (run row19941Orientation.signs 23 0x436263b1b64064988496867575b4869487b384b374b364534253b652653285b174b154b143b140b1b7a1b051b731) = box19941_12_gram64_run0 :=
  box19941_12_gram64_run0_eq

def box19941_12_gram64 : Tree 12 := .close 23 0x436263b1b64064988496867575b4869487b384b374b364534253b652653285b174b154b143b140b1b7a1b051b731
private theorem box19941_12_gram64_checked : box19941_12_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram64_run (by decide +kernel)

def box19941_12_gram62 : Tree 12 := .split 33 0x63756153615265326375653263756532637565326375653263756532637565326375653263756532632075ba605250b4b07370b1b7a1a5b4a1b4b7a474b154b140b1 1 11 (31696927363952) box19941_12_gram63 box19941_12_gram64
private theorem box19941_12_gram62_checked : box19941_12_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram62_run box19941_12_gram62_left_eq box19941_12_gram62_right_eq box19941_12_gram63_checked box19941_12_gram64_checked

private def box19941_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram61_right.bind (run row19941Orientation.signs 32 0xb431436063406498849686758694645360436532649885b7849686756375869487b364536052653275ba64988675637550b48694b07364536532b7a185b7637587b371b365326375653275ba63756532b7a16571703175ba71b370b1b7a1a5b4a1b484b354b143b1))).map Grid.toRows)
private def box19941_12_gram65_run0 : Option (Grid 12) := box19941_12_gram65_run0Rows.map Grid.ofRows
private theorem box19941_12_gram65_run0_eq : (box19941_12_gram61_right.bind (run row19941Orientation.signs 32 0xb431436063406498849686758694645360436532649885b7849686756375869487b364536052653275ba64988675637550b48694b07364536532b7a185b7637587b371b365326375653275ba63756532b7a16571703175ba71b370b1b7a1a5b4a1b484b354b143b1)) = box19941_12_gram65_run0 := by decide +kernel

private def box19941_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram65_run0.bind (run row19941Orientation.signs 20 0xb431436063406498849686758694645360436532649885b7849686756375869487b3645360526532))).map Grid.toRows)
private def box19941_12_gram65_run32 : Option (Grid 12) := box19941_12_gram65_run32Rows.map Grid.ofRows
private theorem box19941_12_gram65_run32_eq : (box19941_12_gram65_run0.bind (run row19941Orientation.signs 20 0xb431436063406498849686758694645360436532649885b7849686756375869487b3645360526532)) = box19941_12_gram65_run32 := by decide +kernel

private theorem box19941_12_gram65_run : box19941_12_gram61_right.bind (run row19941Orientation.signs 52 0xb431436063406498849686758694645360436532649885b7849686756375869487b364536052653275ba64988675637550b48694b07364536532b7a185b7637587b371b365326375653275ba63756532b7a16571703175ba71b370b1b7a1a5b4a1b484b354b143b1) = box19941_12_gram65_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb431436063406498849686758694645360436532649885b7849686756375869487b364536052653275ba64988675637550b48694b07364536532b7a185b7637587b371b365326375653275ba63756532b7a16571703175ba71b370b1b7a1a5b4a1b484b354b143b1 box19941_12_gram65_run0_eq (box19941_12_gram65_run32_eq)

def box19941_12_gram65 : Tree 12 := .close 52 0xb431436063406498849686758694645360436532649885b7849686756375869487b364536052653275ba64988675637550b48694b07364536532b7a185b7637587b371b365326375653275ba63756532b7a16571703175ba71b370b1b7a1a5b4a1b484b354b143b1
private theorem box19941_12_gram65_checked : box19941_12_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram65_run (by decide +kernel)

def box19941_12_gram61 : Tree 12 := .split 6 0x74ba81b340b1b731b03143b0 4 11 (54962565919902) box19941_12_gram62 box19941_12_gram65
private theorem box19941_12_gram61_checked : box19941_12_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram61_run box19941_12_gram61_left_eq box19941_12_gram61_right_eq box19941_12_gram62_checked box19941_12_gram65_checked

private def box19941_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram60_right.bind (run row19941Orientation.signs 5 0xb052b210b052b210b031))).map Grid.toRows)
private def box19941_12_gram66_run0 : Option (Grid 12) := box19941_12_gram66_run0Rows.map Grid.ofRows
private theorem box19941_12_gram66_run0_eq : (box19941_12_gram60_right.bind (run row19941Orientation.signs 5 0xb052b210b052b210b031)) = box19941_12_gram66_run0 := by decide +kernel

private theorem box19941_12_gram66_run : box19941_12_gram60_right.bind (run row19941Orientation.signs 5 0xb052b210b052b210b031) = box19941_12_gram66_run0 :=
  box19941_12_gram66_run0_eq

private def box19941_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram66_run0 0 0 4 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram66_left : Option (Grid 12) := box19941_12_gram66_leftRows.map Grid.ofRows
private theorem box19941_12_gram66_left_eq : splitChild? row19941Orientation.signs box19941_12_gram66_run0 0 0 4 11 (54962565919902) false = box19941_12_gram66_left := by decide +kernel

private def box19941_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram66_run0 0 0 4 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram66_right : Option (Grid 12) := box19941_12_gram66_rightRows.map Grid.ofRows
private theorem box19941_12_gram66_right_eq : splitChild? row19941Orientation.signs box19941_12_gram66_run0 0 0 4 11 (54962565919902) true = box19941_12_gram66_right := by decide +kernel

private def box19941_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram66_left.bind (run row19941Orientation.signs 16 0x6152632060526532632050b440b1b7a1b7a360525431a3b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_12_gram67_run0 : Option (Grid 12) := box19941_12_gram67_run0Rows.map Grid.ofRows
private theorem box19941_12_gram67_run0_eq : (box19941_12_gram66_left.bind (run row19941Orientation.signs 16 0x6152632060526532632050b440b1b7a1b7a360525431a3b4a1b450b454b143b1)) = box19941_12_gram67_run0 := by decide +kernel

private theorem box19941_12_gram67_run : box19941_12_gram66_left.bind (run row19941Orientation.signs 16 0x6152632060526532632050b440b1b7a1b7a360525431a3b4a1b450b454b143b1) = box19941_12_gram67_run0 :=
  box19941_12_gram67_run0_eq

private def box19941_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram67_run0 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram67_left : Option (Grid 12) := box19941_12_gram67_leftRows.map Grid.ofRows
private theorem box19941_12_gram67_left_eq : splitChild? row19941Orientation.signs box19941_12_gram67_run0 0 0 1 11 (31696927363952) false = box19941_12_gram67_left := by decide +kernel

private def box19941_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram67_run0 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram67_right : Option (Grid 12) := box19941_12_gram67_rightRows.map Grid.ofRows
private theorem box19941_12_gram67_right_eq : splitChild? row19941Orientation.signs box19941_12_gram67_run0 0 0 1 11 (31696927363952) true = box19941_12_gram67_right := by decide +kernel

private def box19941_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram67_left.bind (run row19941Orientation.signs 32 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b0526052653272b142b140b1b7a18541534154318231502164b021b0324075baa1b495a4938484b381b3b2534253b652b052a5b154b143b140b1b671b731b031b210))).map Grid.toRows)
private def box19941_12_gram68_run0 : Option (Grid 12) := box19941_12_gram68_run0Rows.map Grid.ofRows
private theorem box19941_12_gram68_run0_eq : (box19941_12_gram67_left.bind (run row19941Orientation.signs 32 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b0526052653272b142b140b1b7a18541534154318231502164b021b0324075baa1b495a4938484b381b3b2534253b652b052a5b154b143b140b1b671b731b031b210)) = box19941_12_gram68_run0 := by decide +kernel

private def box19941_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram68_run0.bind (run row19941Orientation.signs 18 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b052))).map Grid.toRows)
private def box19941_12_gram68_run32 : Option (Grid 12) := box19941_12_gram68_run32Rows.map Grid.ofRows
private theorem box19941_12_gram68_run32_eq : (box19941_12_gram68_run0.bind (run row19941Orientation.signs 18 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b052)) = box19941_12_gram68_run32 := by decide +kernel

private theorem box19941_12_gram68_run : box19941_12_gram67_left.bind (run row19941Orientation.signs 50 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b0526052653272b142b140b1b7a18541534154318231502164b021b0324075baa1b495a4938484b381b3b2534253b652b052a5b154b143b140b1b671b731b031b210) = box19941_12_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b0526052653272b142b140b1b7a18541534154318231502164b021b0324075baa1b495a4938484b381b3b2534253b652b052a5b154b143b140b1b671b731b031b210 box19941_12_gram68_run0_eq (box19941_12_gram68_run32_eq)

def box19941_12_gram68 : Tree 12 := .close 50 0x30626342604242b140b121b0b24032406498429692768695978587b3954392438652b0526052653272b142b140b1b7a18541534154318231502164b021b0324075baa1b495a4938484b381b3b2534253b652b052a5b154b143b140b1b671b731b031b210
private theorem box19941_12_gram68_checked : box19941_12_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram68_run (by decide +kernel)

private def box19941_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram67_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_12_gram69_run0 : Option (Grid 12) := box19941_12_gram69_run0Rows.map Grid.ofRows
private theorem box19941_12_gram69_run0_eq : (box19941_12_gram67_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_12_gram69_run0 := by decide +kernel

private theorem box19941_12_gram69_run : box19941_12_gram67_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_12_gram69_run0 :=
  box19941_12_gram69_run0_eq

def box19941_12_gram69 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_12_gram69_checked : box19941_12_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram69_run (by decide +kernel)

def box19941_12_gram67 : Tree 12 := .split 16 0x6152632060526532632050b440b1b7a1b7a360525431a3b4a1b450b454b143b1 1 11 (31696927363952) box19941_12_gram68 box19941_12_gram69
private theorem box19941_12_gram67_checked : box19941_12_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram67_run box19941_12_gram67_left_eq box19941_12_gram67_right_eq box19941_12_gram68_checked box19941_12_gram69_checked

private def box19941_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram66_right.bind (run row19941Orientation.signs 10 0xb652b0526052b253b210b07370b1b7a1a1b450b4))).map Grid.toRows)
private def box19941_12_gram70_run0 : Option (Grid 12) := box19941_12_gram70_run0Rows.map Grid.ofRows
private theorem box19941_12_gram70_run0_eq : (box19941_12_gram66_right.bind (run row19941Orientation.signs 10 0xb652b0526052b253b210b07370b1b7a1a1b450b4)) = box19941_12_gram70_run0 := by decide +kernel

private theorem box19941_12_gram70_run : box19941_12_gram66_right.bind (run row19941Orientation.signs 10 0xb652b0526052b253b210b07370b1b7a1a1b450b4) = box19941_12_gram70_run0 :=
  box19941_12_gram70_run0_eq

private def box19941_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram70_run0 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram70_left : Option (Grid 12) := box19941_12_gram70_leftRows.map Grid.ofRows
private theorem box19941_12_gram70_left_eq : splitChild? row19941Orientation.signs box19941_12_gram70_run0 0 0 1 11 (31696927363952) false = box19941_12_gram70_left := by decide +kernel

private def box19941_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram70_run0 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram70_right : Option (Grid 12) := box19941_12_gram70_rightRows.map Grid.ofRows
private theorem box19941_12_gram70_right_eq : splitChild? row19941Orientation.signs box19941_12_gram70_run0 0 0 1 11 (31696927363952) true = box19941_12_gram70_right := by decide +kernel

private def box19941_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram70_left.bind (run row19941Orientation.signs 32 0x9432324093b842969276978587b3b94395439243643263b172b1b7a18541543142b061b021b075baa1b495a4938484b381b3a5b154b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_12_gram71_run0 : Option (Grid 12) := box19941_12_gram71_run0Rows.map Grid.ofRows
private theorem box19941_12_gram71_run0_eq : (box19941_12_gram70_left.bind (run row19941Orientation.signs 32 0x9432324093b842969276978587b3b94395439243643263b172b1b7a18541543142b061b021b075baa1b495a4938484b381b3a5b154b143b142b140b1b671b731b031)) = box19941_12_gram71_run0 := by decide +kernel

private def box19941_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram71_run0.bind (run row19941Orientation.signs 1 0x9432))).map Grid.toRows)
private def box19941_12_gram71_run32 : Option (Grid 12) := box19941_12_gram71_run32Rows.map Grid.ofRows
private theorem box19941_12_gram71_run32_eq : (box19941_12_gram71_run0.bind (run row19941Orientation.signs 1 0x9432)) = box19941_12_gram71_run32 := by decide +kernel

private theorem box19941_12_gram71_run : box19941_12_gram70_left.bind (run row19941Orientation.signs 33 0x9432324093b842969276978587b3b94395439243643263b172b1b7a18541543142b061b021b075baa1b495a4938484b381b3a5b154b143b142b140b1b671b731b031) = box19941_12_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x9432324093b842969276978587b3b94395439243643263b172b1b7a18541543142b061b021b075baa1b495a4938484b381b3a5b154b143b142b140b1b671b731b031 box19941_12_gram71_run0_eq (box19941_12_gram71_run32_eq)

def box19941_12_gram71 : Tree 12 := .close 33 0x9432324093b842969276978587b3b94395439243643263b172b1b7a18541543142b061b021b075baa1b495a4938484b381b3a5b154b143b142b140b1b671b731b031
private theorem box19941_12_gram71_checked : box19941_12_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram71_run (by decide +kernel)

private def box19941_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram70_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_12_gram72_run0 : Option (Grid 12) := box19941_12_gram72_run0Rows.map Grid.ofRows
private theorem box19941_12_gram72_run0_eq : (box19941_12_gram70_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_12_gram72_run0 := by decide +kernel

private theorem box19941_12_gram72_run : box19941_12_gram70_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_12_gram72_run0 :=
  box19941_12_gram72_run0_eq

def box19941_12_gram72 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_12_gram72_checked : box19941_12_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram72_run (by decide +kernel)

def box19941_12_gram70 : Tree 12 := .split 10 0xb652b0526052b253b210b07370b1b7a1a1b450b4 1 11 (31696927363952) box19941_12_gram71 box19941_12_gram72
private theorem box19941_12_gram70_checked : box19941_12_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram70_run box19941_12_gram70_left_eq box19941_12_gram70_right_eq box19941_12_gram71_checked box19941_12_gram72_checked

def box19941_12_gram66 : Tree 12 := .split 5 0xb052b210b052b210b031 4 11 (54962565919902) box19941_12_gram67 box19941_12_gram70
private theorem box19941_12_gram66_checked : box19941_12_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram66_run box19941_12_gram66_left_eq box19941_12_gram66_right_eq box19941_12_gram67_checked box19941_12_gram70_checked

def box19941_12_gram60 : Tree 12 := .split 2 0x405154b1 3 11 (-124759481587752) box19941_12_gram61 box19941_12_gram66
private theorem box19941_12_gram60_checked : box19941_12_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram60_run box19941_12_gram60_left_eq box19941_12_gram60_right_eq box19941_12_gram61_checked box19941_12_gram66_checked

def box19941_12_gram52 : Tree 12 := .split 7 0x81b04371b031b05274b1b251b731 4 11 (43329746641927) box19941_12_gram53 box19941_12_gram60
private theorem box19941_12_gram52_checked : box19941_12_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram52_run box19941_12_gram52_left_eq box19941_12_gram52_right_eq box19941_12_gram53_checked box19941_12_gram60_checked

private theorem box19941_12_gram73_run : box19941_12_gram51_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram51_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram51_right

private def box19941_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram51_right 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram73_left : Option (Grid 12) := box19941_12_gram73_leftRows.map Grid.ofRows
private theorem box19941_12_gram73_left_eq : splitChild? row19941Orientation.signs box19941_12_gram51_right 0 0 4 11 (43329746641927) false = box19941_12_gram73_left := by decide +kernel

private def box19941_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram51_right 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram73_right : Option (Grid 12) := box19941_12_gram73_rightRows.map Grid.ofRows
private theorem box19941_12_gram73_right_eq : splitChild? row19941Orientation.signs box19941_12_gram51_right 0 0 4 11 (43329746641927) true = box19941_12_gram73_right := by decide +kernel

private theorem box19941_12_gram74_run : box19941_12_gram73_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram73_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram73_left

private def box19941_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram73_left 0 0 1 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram74_left : Option (Grid 12) := box19941_12_gram74_leftRows.map Grid.ofRows
private theorem box19941_12_gram74_left_eq : splitChild? row19941Orientation.signs box19941_12_gram73_left 0 0 1 11 (54962565919902) false = box19941_12_gram74_left := by decide +kernel

private def box19941_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram73_left 0 0 1 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram74_right : Option (Grid 12) := box19941_12_gram74_rightRows.map Grid.ofRows
private theorem box19941_12_gram74_right_eq : splitChild? row19941Orientation.signs box19941_12_gram73_left 0 0 1 11 (54962565919902) true = box19941_12_gram74_right := by decide +kernel

private def box19941_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram74_left.bind (run row19941Orientation.signs 3 0xb652b251b051))).map Grid.toRows)
private def box19941_12_gram75_run0 : Option (Grid 12) := box19941_12_gram75_run0Rows.map Grid.ofRows
private theorem box19941_12_gram75_run0_eq : (box19941_12_gram74_left.bind (run row19941Orientation.signs 3 0xb652b251b051)) = box19941_12_gram75_run0 := by decide +kernel

private theorem box19941_12_gram75_run : box19941_12_gram74_left.bind (run row19941Orientation.signs 3 0xb652b251b051) = box19941_12_gram75_run0 :=
  box19941_12_gram75_run0_eq

private def box19941_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram75_run0 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram75_left : Option (Grid 12) := box19941_12_gram75_leftRows.map Grid.ofRows
private theorem box19941_12_gram75_left_eq : splitChild? row19941Orientation.signs box19941_12_gram75_run0 0 0 3 11 (-124759481587752) false = box19941_12_gram75_left := by decide +kernel

private def box19941_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram75_run0 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram75_right : Option (Grid 12) := box19941_12_gram75_rightRows.map Grid.ofRows
private theorem box19941_12_gram75_right_eq : splitChild? row19941Orientation.signs box19941_12_gram75_run0 0 0 3 11 (-124759481587752) true = box19941_12_gram75_right := by decide +kernel

private def box19941_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram75_left.bind (run row19941Orientation.signs 21 0xb680b6408694b65260526532b671635184b064b061b0b210605250b140b1b031b073708181b3b671b731))).map Grid.toRows)
private def box19941_12_gram76_run0 : Option (Grid 12) := box19941_12_gram76_run0Rows.map Grid.ofRows
private theorem box19941_12_gram76_run0_eq : (box19941_12_gram75_left.bind (run row19941Orientation.signs 21 0xb680b6408694b65260526532b671635184b064b061b0b210605250b140b1b031b073708181b3b671b731)) = box19941_12_gram76_run0 := by decide +kernel

private theorem box19941_12_gram76_run : box19941_12_gram75_left.bind (run row19941Orientation.signs 21 0xb680b6408694b65260526532b671635184b064b061b0b210605250b140b1b031b073708181b3b671b731) = box19941_12_gram76_run0 :=
  box19941_12_gram76_run0_eq

def box19941_12_gram76 : Tree 12 := .close 21 0xb680b6408694b65260526532b671635184b064b061b0b210605250b140b1b031b073708181b3b671b731
private theorem box19941_12_gram76_checked : box19941_12_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram76_run (by decide +kernel)

private def box19941_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram75_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_12_gram77_run0 : Option (Grid 12) := box19941_12_gram77_run0Rows.map Grid.ofRows
private theorem box19941_12_gram77_run0_eq : (box19941_12_gram75_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_12_gram77_run0 := by decide +kernel

private theorem box19941_12_gram77_run : box19941_12_gram75_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_12_gram77_run0 :=
  box19941_12_gram77_run0_eq

def box19941_12_gram77 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_12_gram77_checked : box19941_12_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram77_run (by decide +kernel)

def box19941_12_gram75 : Tree 12 := .split 3 0xb652b251b051 3 11 (-124759481587752) box19941_12_gram76 box19941_12_gram77
private theorem box19941_12_gram75_checked : box19941_12_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram75_run box19941_12_gram75_left_eq box19941_12_gram75_right_eq box19941_12_gram76_checked box19941_12_gram77_checked

private def box19941_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram74_right.bind (run row19941Orientation.signs 9 0x4351705175baa5b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_12_gram78_run0 : Option (Grid 12) := box19941_12_gram78_run0Rows.map Grid.ofRows
private theorem box19941_12_gram78_run0_eq : (box19941_12_gram74_right.bind (run row19941Orientation.signs 9 0x4351705175baa5b4b65254b1b251b051b731)) = box19941_12_gram78_run0 := by decide +kernel

private theorem box19941_12_gram78_run : box19941_12_gram74_right.bind (run row19941Orientation.signs 9 0x4351705175baa5b4b65254b1b251b051b731) = box19941_12_gram78_run0 :=
  box19941_12_gram78_run0_eq

private def box19941_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram78_run0 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram78_left : Option (Grid 12) := box19941_12_gram78_leftRows.map Grid.ofRows
private theorem box19941_12_gram78_left_eq : splitChild? row19941Orientation.signs box19941_12_gram78_run0 0 0 3 11 (-124759481587752) false = box19941_12_gram78_left := by decide +kernel

private def box19941_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram78_run0 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram78_right : Option (Grid 12) := box19941_12_gram78_rightRows.map Grid.ofRows
private theorem box19941_12_gram78_right_eq : splitChild? row19941Orientation.signs box19941_12_gram78_run0 0 0 3 11 (-124759481587752) true = box19941_12_gram78_right := by decide +kernel

private def box19941_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram78_left.bind (run row19941Orientation.signs 19 0x6532b671632061206052653250b140b16520b07370b150b171838173b073708187b381b3b731))).map Grid.toRows)
private def box19941_12_gram79_run0 : Option (Grid 12) := box19941_12_gram79_run0Rows.map Grid.ofRows
private theorem box19941_12_gram79_run0_eq : (box19941_12_gram78_left.bind (run row19941Orientation.signs 19 0x6532b671632061206052653250b140b16520b07370b150b171838173b073708187b381b3b731)) = box19941_12_gram79_run0 := by decide +kernel

private theorem box19941_12_gram79_run : box19941_12_gram78_left.bind (run row19941Orientation.signs 19 0x6532b671632061206052653250b140b16520b07370b150b171838173b073708187b381b3b731) = box19941_12_gram79_run0 :=
  box19941_12_gram79_run0_eq

private def box19941_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram79_run0 0 0 4 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram79_left : Option (Grid 12) := box19941_12_gram79_leftRows.map Grid.ofRows
private theorem box19941_12_gram79_left_eq : splitChild? row19941Orientation.signs box19941_12_gram79_run0 0 0 4 11 (31696927363952) false = box19941_12_gram79_left := by decide +kernel

private def box19941_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram79_run0 0 0 4 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram79_right : Option (Grid 12) := box19941_12_gram79_rightRows.map Grid.ofRows
private theorem box19941_12_gram79_right_eq : splitChild? row19941Orientation.signs box19941_12_gram79_run0 0 0 4 11 (31696927363952) true = box19941_12_gram79_right := by decide +kernel

private def box19941_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram79_left.bind (run row19941Orientation.signs 7 0x64b0612060b4b671612060b484b0))).map Grid.toRows)
private def box19941_12_gram80_run0 : Option (Grid 12) := box19941_12_gram80_run0Rows.map Grid.ofRows
private theorem box19941_12_gram80_run0_eq : (box19941_12_gram79_left.bind (run row19941Orientation.signs 7 0x64b0612060b4b671612060b484b0)) = box19941_12_gram80_run0 := by decide +kernel

private theorem box19941_12_gram80_run : box19941_12_gram79_left.bind (run row19941Orientation.signs 7 0x64b0612060b4b671612060b484b0) = box19941_12_gram80_run0 :=
  box19941_12_gram80_run0_eq

private def box19941_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram80_run0 0 0 1 11 (60778975558889) false).map Grid.toRows)
private def box19941_12_gram80_left : Option (Grid 12) := box19941_12_gram80_leftRows.map Grid.ofRows
private theorem box19941_12_gram80_left_eq : splitChild? row19941Orientation.signs box19941_12_gram80_run0 0 0 1 11 (60778975558889) false = box19941_12_gram80_left := by decide +kernel

private def box19941_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram80_run0 0 0 1 11 (60778975558889) true).map Grid.toRows)
private def box19941_12_gram80_right : Option (Grid 12) := box19941_12_gram80_rightRows.map Grid.ofRows
private theorem box19941_12_gram80_right_eq : splitChild? row19941Orientation.signs box19941_12_gram80_run0 0 0 1 11 (60778975558889) true = box19941_12_gram80_right := by decide +kernel

private def box19941_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram80_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031))).map Grid.toRows)
private def box19941_12_gram81_run0 : Option (Grid 12) := box19941_12_gram81_run0Rows.map Grid.ofRows
private theorem box19941_12_gram81_run0_eq : (box19941_12_gram80_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031)) = box19941_12_gram81_run0 := by decide +kernel

private theorem box19941_12_gram81_run : box19941_12_gram80_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031) = box19941_12_gram81_run0 :=
  box19941_12_gram81_run0_eq

def box19941_12_gram81 : Tree 12 := .close 7 0x6540652060b4605250b140b1b031
private theorem box19941_12_gram81_checked : box19941_12_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram81_run (by decide +kernel)

private def box19941_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram80_right.bind (run row19941Orientation.signs 23 0x908490649062605265b192b1b961904164b061b0b260b64061b460b49184b654605254b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_12_gram82_run0 : Option (Grid 12) := box19941_12_gram82_run0Rows.map Grid.ofRows
private theorem box19941_12_gram82_run0_eq : (box19941_12_gram80_right.bind (run row19941Orientation.signs 23 0x908490649062605265b192b1b961904164b061b0b260b64061b460b49184b654605254b150b140b1b671b731b031)) = box19941_12_gram82_run0 := by decide +kernel

private theorem box19941_12_gram82_run : box19941_12_gram80_right.bind (run row19941Orientation.signs 23 0x908490649062605265b192b1b961904164b061b0b260b64061b460b49184b654605254b150b140b1b671b731b031) = box19941_12_gram82_run0 :=
  box19941_12_gram82_run0_eq

def box19941_12_gram82 : Tree 12 := .close 23 0x908490649062605265b192b1b961904164b061b0b260b64061b460b49184b654605254b150b140b1b671b731b031
private theorem box19941_12_gram82_checked : box19941_12_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram82_run (by decide +kernel)

def box19941_12_gram80 : Tree 12 := .split 7 0x64b0612060b4b671612060b484b0 1 11 (60778975558889) box19941_12_gram81 box19941_12_gram82
private theorem box19941_12_gram80_checked : box19941_12_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram80_run box19941_12_gram80_left_eq box19941_12_gram80_right_eq box19941_12_gram81_checked box19941_12_gram82_checked

private def box19941_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram79_right.bind (run row19941Orientation.signs 32 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680a680b6a7869464b0a680b6a78694a8b364b1a341a680612061b4a0b460b486949184a8b3a0b1b6714351a341a04184b064b0612074baa1b460b474b154b140b1))).map Grid.toRows)
private def box19941_12_gram83_run0 : Option (Grid 12) := box19941_12_gram83_run0Rows.map Grid.ofRows
private theorem box19941_12_gram83_run0_eq : (box19941_12_gram79_right.bind (run row19941Orientation.signs 32 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680a680b6a7869464b0a680b6a78694a8b364b1a341a680612061b4a0b460b486949184a8b3a0b1b6714351a341a04184b064b0612074baa1b460b474b154b140b1)) = box19941_12_gram83_run0 := by decide +kernel

private def box19941_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram83_run0.bind (run row19941Orientation.signs 23 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680))).map Grid.toRows)
private def box19941_12_gram83_run32 : Option (Grid 12) := box19941_12_gram83_run32Rows.map Grid.ofRows
private theorem box19941_12_gram83_run32_eq : (box19941_12_gram83_run0.bind (run row19941Orientation.signs 23 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680)) = box19941_12_gram83_run32 := by decide +kernel

private theorem box19941_12_gram83_run : box19941_12_gram79_right.bind (run row19941Orientation.signs 55 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680a680b6a7869464b0a680b6a78694a8b364b1a341a680612061b4a0b460b486949184a8b3a0b1b6714351a341a04184b064b0612074baa1b460b474b154b140b1) = box19941_12_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680a680b6a7869464b0a680b6a78694a8b364b1a341a680612061b4a0b460b486949184a8b3a0b1b6714351a341a04184b064b0612074baa1b460b474b154b140b1 box19941_12_gram83_run0_eq (box19941_12_gram83_run32_eq)

def box19941_12_gram83 : Tree 12 := .close 55 0x908480b3b07390629271b7619761726184b061b0b640b63061b49764b054506264b0b680b6a760b4869464b0b680a680b6a7869464b0a680b6a78694a8b364b1a341a680612061b4a0b460b486949184a8b3a0b1b6714351a341a04184b064b0612074baa1b460b474b154b140b1
private theorem box19941_12_gram83_checked : box19941_12_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram83_run (by decide +kernel)

def box19941_12_gram79 : Tree 12 := .split 19 0x6532b671632061206052653250b140b16520b07370b150b171838173b073708187b381b3b731 4 11 (31696927363952) box19941_12_gram80 box19941_12_gram83
private theorem box19941_12_gram79_checked : box19941_12_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram79_run box19941_12_gram79_left_eq box19941_12_gram79_right_eq box19941_12_gram80_checked box19941_12_gram83_checked

private def box19941_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram78_right.bind (run row19941Orientation.signs 8 0x5362653253b13250531050b1b031b073))).map Grid.toRows)
private def box19941_12_gram84_run0 : Option (Grid 12) := box19941_12_gram84_run0Rows.map Grid.ofRows
private theorem box19941_12_gram84_run0_eq : (box19941_12_gram78_right.bind (run row19941Orientation.signs 8 0x5362653253b13250531050b1b031b073)) = box19941_12_gram84_run0 := by decide +kernel

private theorem box19941_12_gram84_run : box19941_12_gram78_right.bind (run row19941Orientation.signs 8 0x5362653253b13250531050b1b031b073) = box19941_12_gram84_run0 :=
  box19941_12_gram84_run0_eq

def box19941_12_gram84 : Tree 12 := .close 8 0x5362653253b13250531050b1b031b073
private theorem box19941_12_gram84_checked : box19941_12_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram84_run (by decide +kernel)

def box19941_12_gram78 : Tree 12 := .split 9 0x4351705175baa5b4b65254b1b251b051b731 3 11 (-124759481587752) box19941_12_gram79 box19941_12_gram84
private theorem box19941_12_gram78_checked : box19941_12_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram78_run box19941_12_gram78_left_eq box19941_12_gram78_right_eq box19941_12_gram79_checked box19941_12_gram84_checked

def box19941_12_gram74 : Tree 12 := .split 0 0x0 1 11 (54962565919902) box19941_12_gram75 box19941_12_gram78
private theorem box19941_12_gram74_checked : box19941_12_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram74_run box19941_12_gram74_left_eq box19941_12_gram74_right_eq box19941_12_gram75_checked box19941_12_gram78_checked

private def box19941_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram73_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram85_run0 : Option (Grid 12) := box19941_12_gram85_run0Rows.map Grid.ofRows
private theorem box19941_12_gram85_run0_eq : (box19941_12_gram73_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram85_run0 := by decide +kernel

private theorem box19941_12_gram85_run : box19941_12_gram73_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram85_run0 :=
  box19941_12_gram85_run0_eq

private def box19941_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram85_run0 0 0 1 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram85_left : Option (Grid 12) := box19941_12_gram85_leftRows.map Grid.ofRows
private theorem box19941_12_gram85_left_eq : splitChild? row19941Orientation.signs box19941_12_gram85_run0 0 0 1 11 (54962565919902) false = box19941_12_gram85_left := by decide +kernel

private def box19941_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram85_run0 0 0 1 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram85_right : Option (Grid 12) := box19941_12_gram85_rightRows.map Grid.ofRows
private theorem box19941_12_gram85_right_eq : splitChild? row19941Orientation.signs box19941_12_gram85_run0 0 0 1 11 (54962565919902) true = box19941_12_gram85_right := by decide +kernel

private def box19941_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram85_left.bind (run row19941Orientation.signs 32 0xb096b986b086869460949084b671904186b084b064b061b0b640918481b380439062b6526052653243b1b671b73184b064b061b06320b3104310b210605250b140b1b031b0734351705175bab652a5b154b1b671b251b051b731))).map Grid.toRows)
private def box19941_12_gram86_run0 : Option (Grid 12) := box19941_12_gram86_run0Rows.map Grid.ofRows
private theorem box19941_12_gram86_run0_eq : (box19941_12_gram85_left.bind (run row19941Orientation.signs 32 0xb096b986b086869460949084b671904186b084b064b061b0b640918481b380439062b6526052653243b1b671b73184b064b061b06320b3104310b210605250b140b1b031b0734351705175bab652a5b154b1b671b251b051b731)) = box19941_12_gram86_run0 := by decide +kernel

private def box19941_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram86_run0.bind (run row19941Orientation.signs 13 0xb096b986b086869460949084b671904186b084b064b061b0b640))).map Grid.toRows)
private def box19941_12_gram86_run32 : Option (Grid 12) := box19941_12_gram86_run32Rows.map Grid.ofRows
private theorem box19941_12_gram86_run32_eq : (box19941_12_gram86_run0.bind (run row19941Orientation.signs 13 0xb096b986b086869460949084b671904186b084b064b061b0b640)) = box19941_12_gram86_run32 := by decide +kernel

private theorem box19941_12_gram86_run : box19941_12_gram85_left.bind (run row19941Orientation.signs 45 0xb096b986b086869460949084b671904186b084b064b061b0b640918481b380439062b6526052653243b1b671b73184b064b061b06320b3104310b210605250b140b1b031b0734351705175bab652a5b154b1b671b251b051b731) = box19941_12_gram86_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb096b986b086869460949084b671904186b084b064b061b0b640918481b380439062b6526052653243b1b671b73184b064b061b06320b3104310b210605250b140b1b031b0734351705175bab652a5b154b1b671b251b051b731 box19941_12_gram86_run0_eq (box19941_12_gram86_run32_eq)

def box19941_12_gram86 : Tree 12 := .close 45 0xb096b986b086869460949084b671904186b084b064b061b0b640918481b380439062b6526052653243b1b671b73184b064b061b06320b3104310b210605250b140b1b031b0734351705175bab652a5b154b1b671b251b051b731
private theorem box19941_12_gram86_checked : box19941_12_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram86_run (by decide +kernel)

private def box19941_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram85_right.bind (run row19941Orientation.signs 24 0x6152653263206052653250b1703184b06320b073605270b150b140b1b073705175ba71bab652a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_12_gram87_run0 : Option (Grid 12) := box19941_12_gram87_run0Rows.map Grid.ofRows
private theorem box19941_12_gram87_run0_eq : (box19941_12_gram85_right.bind (run row19941Orientation.signs 24 0x6152653263206052653250b1703184b06320b073605270b150b140b1b073705175ba71bab652a5b154b1b251b051b731)) = box19941_12_gram87_run0 := by decide +kernel

private theorem box19941_12_gram87_run : box19941_12_gram85_right.bind (run row19941Orientation.signs 24 0x6152653263206052653250b1703184b06320b073605270b150b140b1b073705175ba71bab652a5b154b1b251b051b731) = box19941_12_gram87_run0 :=
  box19941_12_gram87_run0_eq

private def box19941_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram87_run0 0 0 3 11 (-124759481587752) false).map Grid.toRows)
private def box19941_12_gram87_left : Option (Grid 12) := box19941_12_gram87_leftRows.map Grid.ofRows
private theorem box19941_12_gram87_left_eq : splitChild? row19941Orientation.signs box19941_12_gram87_run0 0 0 3 11 (-124759481587752) false = box19941_12_gram87_left := by decide +kernel

private def box19941_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram87_run0 0 0 3 11 (-124759481587752) true).map Grid.toRows)
private def box19941_12_gram87_right : Option (Grid 12) := box19941_12_gram87_rightRows.map Grid.ofRows
private theorem box19941_12_gram87_right_eq : splitChild? row19941Orientation.signs box19941_12_gram87_run0 0 0 3 11 (-124759481587752) true = box19941_12_gram87_right := by decide +kernel

private def box19941_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram87_left.bind (run row19941Orientation.signs 8 0x60b4605250b140b1b67171bab073b731))).map Grid.toRows)
private def box19941_12_gram88_run0 : Option (Grid 12) := box19941_12_gram88_run0Rows.map Grid.ofRows
private theorem box19941_12_gram88_run0_eq : (box19941_12_gram87_left.bind (run row19941Orientation.signs 8 0x60b4605250b140b1b67171bab073b731)) = box19941_12_gram88_run0 := by decide +kernel

private theorem box19941_12_gram88_run : box19941_12_gram87_left.bind (run row19941Orientation.signs 8 0x60b4605250b140b1b67171bab073b731) = box19941_12_gram88_run0 :=
  box19941_12_gram88_run0_eq

private def box19941_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram88_run0 0 0 4 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram88_left : Option (Grid 12) := box19941_12_gram88_leftRows.map Grid.ofRows
private theorem box19941_12_gram88_left_eq : splitChild? row19941Orientation.signs box19941_12_gram88_run0 0 0 4 11 (54962565919902) false = box19941_12_gram88_left := by decide +kernel

private def box19941_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram88_run0 0 0 4 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram88_right : Option (Grid 12) := box19941_12_gram88_rightRows.map Grid.ofRows
private theorem box19941_12_gram88_right_eq : splitChild? row19941Orientation.signs box19941_12_gram88_run0 0 0 4 11 (54962565919902) true = box19941_12_gram88_right := by decide +kernel

private def box19941_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram88_left.bind (run row19941Orientation.signs 32 0x605265b1b6a1a671613061b460b4b654b0545062653264b1b6a16370612061b460b4a6b1703164b0b68071baa1b461b460b4869454b140b1b67184b064b06120))).map Grid.toRows)
private def box19941_12_gram89_run0 : Option (Grid 12) := box19941_12_gram89_run0Rows.map Grid.ofRows
private theorem box19941_12_gram89_run0_eq : (box19941_12_gram88_left.bind (run row19941Orientation.signs 32 0x605265b1b6a1a671613061b460b4b654b0545062653264b1b6a16370612061b460b4a6b1703164b0b68071baa1b461b460b4869454b140b1b67184b064b06120)) = box19941_12_gram89_run0 := by decide +kernel

private theorem box19941_12_gram89_run : box19941_12_gram88_left.bind (run row19941Orientation.signs 32 0x605265b1b6a1a671613061b460b4b654b0545062653264b1b6a16370612061b460b4a6b1703164b0b68071baa1b461b460b4869454b140b1b67184b064b06120) = box19941_12_gram89_run0 :=
  box19941_12_gram89_run0_eq

def box19941_12_gram89 : Tree 12 := .close 32 0x605265b1b6a1a671613061b460b4b654b0545062653264b1b6a16370612061b460b4a6b1703164b0b68071baa1b461b460b4869454b140b1b67184b064b06120
private theorem box19941_12_gram89_checked : box19941_12_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram89_run (by decide +kernel)

private def box19941_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram88_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_12_gram90_run0 : Option (Grid 12) := box19941_12_gram90_run0Rows.map Grid.ofRows
private theorem box19941_12_gram90_run0_eq : (box19941_12_gram88_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_12_gram90_run0 := by decide +kernel

private theorem box19941_12_gram90_run : box19941_12_gram88_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_12_gram90_run0 :=
  box19941_12_gram90_run0_eq

def box19941_12_gram90 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_12_gram90_checked : box19941_12_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram90_run (by decide +kernel)

def box19941_12_gram88 : Tree 12 := .split 8 0x60b4605250b140b1b67171bab073b731 4 11 (54962565919902) box19941_12_gram89 box19941_12_gram90
private theorem box19941_12_gram88_checked : box19941_12_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram88_run box19941_12_gram88_left_eq box19941_12_gram88_right_eq box19941_12_gram89_checked box19941_12_gram90_checked

private def box19941_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram87_right.bind (run row19941Orientation.signs 21 0x605265326032635161b0b68032506540b6205310b21060b4869480b3605264b150b140b1b671b031b730))).map Grid.toRows)
private def box19941_12_gram91_run0 : Option (Grid 12) := box19941_12_gram91_run0Rows.map Grid.ofRows
private theorem box19941_12_gram91_run0_eq : (box19941_12_gram87_right.bind (run row19941Orientation.signs 21 0x605265326032635161b0b68032506540b6205310b21060b4869480b3605264b150b140b1b671b031b730)) = box19941_12_gram91_run0 := by decide +kernel

private theorem box19941_12_gram91_run : box19941_12_gram87_right.bind (run row19941Orientation.signs 21 0x605265326032635161b0b68032506540b6205310b21060b4869480b3605264b150b140b1b671b031b730) = box19941_12_gram91_run0 :=
  box19941_12_gram91_run0_eq

def box19941_12_gram91 : Tree 12 := .close 21 0x605265326032635161b0b68032506540b6205310b21060b4869480b3605264b150b140b1b671b031b730
private theorem box19941_12_gram91_checked : box19941_12_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram91_run (by decide +kernel)

def box19941_12_gram87 : Tree 12 := .split 24 0x6152653263206052653250b1703184b06320b073605270b150b140b1b073705175ba71bab652a5b154b1b251b051b731 3 11 (-124759481587752) box19941_12_gram88 box19941_12_gram91
private theorem box19941_12_gram87_checked : box19941_12_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram87_run box19941_12_gram87_left_eq box19941_12_gram87_right_eq box19941_12_gram88_checked box19941_12_gram91_checked

def box19941_12_gram85 : Tree 12 := .split 1 0xa1b4 1 11 (54962565919902) box19941_12_gram86 box19941_12_gram87
private theorem box19941_12_gram85_checked : box19941_12_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram85_run box19941_12_gram85_left_eq box19941_12_gram85_right_eq box19941_12_gram86_checked box19941_12_gram87_checked

def box19941_12_gram73 : Tree 12 := .split 0 0x0 4 11 (43329746641927) box19941_12_gram74 box19941_12_gram85
private theorem box19941_12_gram73_checked : box19941_12_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram73_run box19941_12_gram73_left_eq box19941_12_gram73_right_eq box19941_12_gram74_checked box19941_12_gram85_checked

def box19941_12_gram51 : Tree 12 := .split 2 0x817387b3 1 11 (43329746641927) box19941_12_gram52 box19941_12_gram73
theorem box19941_12_gram51_checked : box19941_12_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram51_run box19941_12_gram51_left_eq box19941_12_gram51_right_eq box19941_12_gram52_checked box19941_12_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
