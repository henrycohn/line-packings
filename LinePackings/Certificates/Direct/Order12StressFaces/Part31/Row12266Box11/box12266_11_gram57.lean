module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.Bounds

/-! # Gram checks for row 12266 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12266_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram1_right.bind (run row12266Orientation.signs 1 0x7496))).map Grid.toRows)
private def box12266_11_gram57_run0 : Option (Grid 12) := box12266_11_gram57_run0Rows.map Grid.ofRows
private theorem box12266_11_gram57_run0_eq : (box12266_11_gram1_right.bind (run row12266Orientation.signs 1 0x7496)) = box12266_11_gram57_run0 := by decide +kernel

private theorem box12266_11_gram57_run : box12266_11_gram1_right.bind (run row12266Orientation.signs 1 0x7496) = box12266_11_gram57_run0 :=
  box12266_11_gram57_run0_eq

private def box12266_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram57_run0 0 0 3 6 (115052523533644) false).map Grid.toRows)
private def box12266_11_gram57_left : Option (Grid 12) := box12266_11_gram57_leftRows.map Grid.ofRows
private theorem box12266_11_gram57_left_eq : splitChild? row12266Orientation.signs box12266_11_gram57_run0 0 0 3 6 (115052523533644) false = box12266_11_gram57_left := by decide +kernel

private def box12266_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram57_run0 0 0 3 6 (115052523533644) true).map Grid.toRows)
private def box12266_11_gram57_right : Option (Grid 12) := box12266_11_gram57_rightRows.map Grid.ofRows
private theorem box12266_11_gram57_right_eq : splitChild? row12266Orientation.signs box12266_11_gram57_run0 0 0 3 6 (115052523533644) true = box12266_11_gram57_right := by decide +kernel

private theorem box12266_11_gram58_run : box12266_11_gram57_left.bind (run row12266Orientation.signs 0 0x0) = box12266_11_gram57_left :=
  run_from_zero row12266Orientation.signs 0 box12266_11_gram57_left

private def box12266_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram57_left 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box12266_11_gram58_left : Option (Grid 12) := box12266_11_gram58_leftRows.map Grid.ofRows
private theorem box12266_11_gram58_left_eq : splitChild? row12266Orientation.signs box12266_11_gram57_left 0 0 4 6 (-71177256309251) false = box12266_11_gram58_left := by decide +kernel

private def box12266_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram57_left 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box12266_11_gram58_right : Option (Grid 12) := box12266_11_gram58_rightRows.map Grid.ofRows
private theorem box12266_11_gram58_right_eq : splitChild? row12266Orientation.signs box12266_11_gram57_left 0 0 4 6 (-71177256309251) true = box12266_11_gram58_right := by decide +kernel

private def box12266_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram58_left.bind (run row12266Orientation.signs 3 0x42a691a4a964))).map Grid.toRows)
private def box12266_11_gram59_run0 : Option (Grid 12) := box12266_11_gram59_run0Rows.map Grid.ofRows
private theorem box12266_11_gram59_run0_eq : (box12266_11_gram58_left.bind (run row12266Orientation.signs 3 0x42a691a4a964)) = box12266_11_gram59_run0 := by decide +kernel

private theorem box12266_11_gram59_run : box12266_11_gram58_left.bind (run row12266Orientation.signs 3 0x42a691a4a964) = box12266_11_gram59_run0 :=
  box12266_11_gram59_run0_eq

private def box12266_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram59_run0 0 0 3 4 (71177256309250) false).map Grid.toRows)
private def box12266_11_gram59_left : Option (Grid 12) := box12266_11_gram59_leftRows.map Grid.ofRows
private theorem box12266_11_gram59_left_eq : splitChild? row12266Orientation.signs box12266_11_gram59_run0 0 0 3 4 (71177256309250) false = box12266_11_gram59_left := by decide +kernel

private def box12266_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram59_run0 0 0 3 4 (71177256309250) true).map Grid.toRows)
private def box12266_11_gram59_right : Option (Grid 12) := box12266_11_gram59_rightRows.map Grid.ofRows
private theorem box12266_11_gram59_right_eq : splitChild? row12266Orientation.signs box12266_11_gram59_run0 0 0 3 4 (71177256309250) true = box12266_11_gram59_right := by decide +kernel

private def box12266_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram59_left.bind (run row12266Orientation.signs 7 0x749343919341917474a6a7947431))).map Grid.toRows)
private def box12266_11_gram60_run0 : Option (Grid 12) := box12266_11_gram60_run0Rows.map Grid.ofRows
private theorem box12266_11_gram60_run0_eq : (box12266_11_gram59_left.bind (run row12266Orientation.signs 7 0x749343919341917474a6a7947431)) = box12266_11_gram60_run0 := by decide +kernel

private theorem box12266_11_gram60_run : box12266_11_gram59_left.bind (run row12266Orientation.signs 7 0x749343919341917474a6a7947431) = box12266_11_gram60_run0 :=
  box12266_11_gram60_run0_eq

def box12266_11_gram60 : Tree 12 := .close 7 0x749343919341917474a6a7947431
private theorem box12266_11_gram60_checked : box12266_11_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram60_run (by decide +kernel)

private def box12266_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram59_right.bind (run row12266Orientation.signs 6 0x324042102130324042104031))).map Grid.toRows)
private def box12266_11_gram61_run0 : Option (Grid 12) := box12266_11_gram61_run0Rows.map Grid.ofRows
private theorem box12266_11_gram61_run0_eq : (box12266_11_gram59_right.bind (run row12266Orientation.signs 6 0x324042102130324042104031)) = box12266_11_gram61_run0 := by decide +kernel

private theorem box12266_11_gram61_run : box12266_11_gram59_right.bind (run row12266Orientation.signs 6 0x324042102130324042104031) = box12266_11_gram61_run0 :=
  box12266_11_gram61_run0_eq

private def box12266_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram61_run0 0 0 3 6 (70274246969371) false).map Grid.toRows)
private def box12266_11_gram61_left : Option (Grid 12) := box12266_11_gram61_leftRows.map Grid.ofRows
private theorem box12266_11_gram61_left_eq : splitChild? row12266Orientation.signs box12266_11_gram61_run0 0 0 3 6 (70274246969371) false = box12266_11_gram61_left := by decide +kernel

private def box12266_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram61_run0 0 0 3 6 (70274246969371) true).map Grid.toRows)
private def box12266_11_gram61_right : Option (Grid 12) := box12266_11_gram61_rightRows.map Grid.ofRows
private theorem box12266_11_gram61_right_eq : splitChild? row12266Orientation.signs box12266_11_gram61_run0 0 0 3 6 (70274246969371) true = box12266_11_gram61_right := by decide +kernel

private def box12266_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram61_left.bind (run row12266Orientation.signs 2 0x43204263))).map Grid.toRows)
private def box12266_11_gram62_run0 : Option (Grid 12) := box12266_11_gram62_run0Rows.map Grid.ofRows
private theorem box12266_11_gram62_run0_eq : (box12266_11_gram61_left.bind (run row12266Orientation.signs 2 0x43204263)) = box12266_11_gram62_run0 := by decide +kernel

private theorem box12266_11_gram62_run : box12266_11_gram61_left.bind (run row12266Orientation.signs 2 0x43204263) = box12266_11_gram62_run0 :=
  box12266_11_gram62_run0_eq

def box12266_11_gram62 : Tree 12 := .close 2 0x43204263
private theorem box12266_11_gram62_checked : box12266_11_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram62_run (by decide +kernel)

private def box12266_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram61_right.bind (run row12266Orientation.signs 10 0x6432423143606340324064304320426360432130))).map Grid.toRows)
private def box12266_11_gram63_run0 : Option (Grid 12) := box12266_11_gram63_run0Rows.map Grid.ofRows
private theorem box12266_11_gram63_run0_eq : (box12266_11_gram61_right.bind (run row12266Orientation.signs 10 0x6432423143606340324064304320426360432130)) = box12266_11_gram63_run0 := by decide +kernel

private theorem box12266_11_gram63_run : box12266_11_gram61_right.bind (run row12266Orientation.signs 10 0x6432423143606340324064304320426360432130) = box12266_11_gram63_run0 :=
  box12266_11_gram63_run0_eq

def box12266_11_gram63 : Tree 12 := .close 10 0x6432423143606340324064304320426360432130
private theorem box12266_11_gram63_checked : box12266_11_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram63_run (by decide +kernel)

def box12266_11_gram61 : Tree 12 := .split 6 0x324042102130324042104031 3 6 (70274246969371) box12266_11_gram62 box12266_11_gram63
private theorem box12266_11_gram61_checked : box12266_11_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram61_run box12266_11_gram61_left_eq box12266_11_gram61_right_eq box12266_11_gram62_checked box12266_11_gram63_checked

def box12266_11_gram59 : Tree 12 := .split 3 0x42a691a4a964 3 4 (71177256309250) box12266_11_gram60 box12266_11_gram61
private theorem box12266_11_gram59_checked : box12266_11_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram59_run box12266_11_gram59_left_eq box12266_11_gram59_right_eq box12266_11_gram60_checked box12266_11_gram61_checked

private def box12266_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram58_right.bind (run row12266Orientation.signs 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12266_11_gram64_run0 : Option (Grid 12) := box12266_11_gram64_run0Rows.map Grid.ofRows
private theorem box12266_11_gram64_run0_eq : (box12266_11_gram58_right.bind (run row12266Orientation.signs 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964)) = box12266_11_gram64_run0 := by decide +kernel

private theorem box12266_11_gram64_run : box12266_11_gram58_right.bind (run row12266Orientation.signs 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964) = box12266_11_gram64_run0 :=
  box12266_11_gram64_run0_eq

def box12266_11_gram64 : Tree 12 := .close 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964
private theorem box12266_11_gram64_checked : box12266_11_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram64_run (by decide +kernel)

def box12266_11_gram58 : Tree 12 := .split 0 0x0 4 6 (-71177256309251) box12266_11_gram59 box12266_11_gram64
private theorem box12266_11_gram58_checked : box12266_11_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram58_run box12266_11_gram58_left_eq box12266_11_gram58_right_eq box12266_11_gram59_checked box12266_11_gram64_checked

private def box12266_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram57_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_11_gram65_run0 : Option (Grid 12) := box12266_11_gram65_run0Rows.map Grid.ofRows
private theorem box12266_11_gram65_run0_eq : (box12266_11_gram57_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_11_gram65_run0 := by decide +kernel

private theorem box12266_11_gram65_run : box12266_11_gram57_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_11_gram65_run0 :=
  box12266_11_gram65_run0_eq

private def box12266_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram65_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box12266_11_gram65_left : Option (Grid 12) := box12266_11_gram65_leftRows.map Grid.ofRows
private theorem box12266_11_gram65_left_eq : splitChild? row12266Orientation.signs box12266_11_gram65_run0 0 0 4 6 (-71177256309251) false = box12266_11_gram65_left := by decide +kernel

private def box12266_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram65_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box12266_11_gram65_right : Option (Grid 12) := box12266_11_gram65_rightRows.map Grid.ofRows
private theorem box12266_11_gram65_right_eq : splitChild? row12266Orientation.signs box12266_11_gram65_run0 0 0 4 6 (-71177256309251) true = box12266_11_gram65_right := by decide +kernel

private def box12266_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram65_left.bind (run row12266Orientation.signs 3 0x42a691a4a964))).map Grid.toRows)
private def box12266_11_gram66_run0 : Option (Grid 12) := box12266_11_gram66_run0Rows.map Grid.ofRows
private theorem box12266_11_gram66_run0_eq : (box12266_11_gram65_left.bind (run row12266Orientation.signs 3 0x42a691a4a964)) = box12266_11_gram66_run0 := by decide +kernel

private theorem box12266_11_gram66_run : box12266_11_gram65_left.bind (run row12266Orientation.signs 3 0x42a691a4a964) = box12266_11_gram66_run0 :=
  box12266_11_gram66_run0_eq

private def box12266_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram66_run0 0 0 3 4 (71177256309250) false).map Grid.toRows)
private def box12266_11_gram66_left : Option (Grid 12) := box12266_11_gram66_leftRows.map Grid.ofRows
private theorem box12266_11_gram66_left_eq : splitChild? row12266Orientation.signs box12266_11_gram66_run0 0 0 3 4 (71177256309250) false = box12266_11_gram66_left := by decide +kernel

private def box12266_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram66_run0 0 0 3 4 (71177256309250) true).map Grid.toRows)
private def box12266_11_gram66_right : Option (Grid 12) := box12266_11_gram66_rightRows.map Grid.ofRows
private theorem box12266_11_gram66_right_eq : splitChild? row12266Orientation.signs box12266_11_gram66_run0 0 0 3 4 (71177256309250) true = box12266_11_gram66_right := by decide +kernel

private def box12266_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram66_left.bind (run row12266Orientation.signs 7 0x749343919341917474a6a7947431))).map Grid.toRows)
private def box12266_11_gram67_run0 : Option (Grid 12) := box12266_11_gram67_run0Rows.map Grid.ofRows
private theorem box12266_11_gram67_run0_eq : (box12266_11_gram66_left.bind (run row12266Orientation.signs 7 0x749343919341917474a6a7947431)) = box12266_11_gram67_run0 := by decide +kernel

private theorem box12266_11_gram67_run : box12266_11_gram66_left.bind (run row12266Orientation.signs 7 0x749343919341917474a6a7947431) = box12266_11_gram67_run0 :=
  box12266_11_gram67_run0_eq

def box12266_11_gram67 : Tree 12 := .close 7 0x749343919341917474a6a7947431
private theorem box12266_11_gram67_checked : box12266_11_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram67_run (by decide +kernel)

private def box12266_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram66_right.bind (run row12266Orientation.signs 7 0x32404210213032404210a3944031))).map Grid.toRows)
private def box12266_11_gram68_run0 : Option (Grid 12) := box12266_11_gram68_run0Rows.map Grid.ofRows
private theorem box12266_11_gram68_run0_eq : (box12266_11_gram66_right.bind (run row12266Orientation.signs 7 0x32404210213032404210a3944031)) = box12266_11_gram68_run0 := by decide +kernel

private theorem box12266_11_gram68_run : box12266_11_gram66_right.bind (run row12266Orientation.signs 7 0x32404210213032404210a3944031) = box12266_11_gram68_run0 :=
  box12266_11_gram68_run0_eq

private def box12266_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram68_run0 0 0 3 6 (159830800097917) false).map Grid.toRows)
private def box12266_11_gram68_left : Option (Grid 12) := box12266_11_gram68_leftRows.map Grid.ofRows
private theorem box12266_11_gram68_left_eq : splitChild? row12266Orientation.signs box12266_11_gram68_run0 0 0 3 6 (159830800097917) false = box12266_11_gram68_left := by decide +kernel

private def box12266_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram68_run0 0 0 3 6 (159830800097917) true).map Grid.toRows)
private def box12266_11_gram68_right : Option (Grid 12) := box12266_11_gram68_rightRows.map Grid.ofRows
private theorem box12266_11_gram68_right_eq : splitChild? row12266Orientation.signs box12266_11_gram68_run0 0 0 3 6 (159830800097917) true = box12266_11_gram68_right := by decide +kernel

private def box12266_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram68_left.bind (run row12266Orientation.signs 29 0x742042967263704370429271217032407420421074a64296927691a47043a732a1322130742074a6a3767263a73232404296a376927672637063))).map Grid.toRows)
private def box12266_11_gram69_run0 : Option (Grid 12) := box12266_11_gram69_run0Rows.map Grid.ofRows
private theorem box12266_11_gram69_run0_eq : (box12266_11_gram68_left.bind (run row12266Orientation.signs 29 0x742042967263704370429271217032407420421074a64296927691a47043a732a1322130742074a6a3767263a73232404296a376927672637063)) = box12266_11_gram69_run0 := by decide +kernel

private theorem box12266_11_gram69_run : box12266_11_gram68_left.bind (run row12266Orientation.signs 29 0x742042967263704370429271217032407420421074a64296927691a47043a732a1322130742074a6a3767263a73232404296a376927672637063) = box12266_11_gram69_run0 :=
  box12266_11_gram69_run0_eq

def box12266_11_gram69 : Tree 12 := .close 29 0x742042967263704370429271217032407420421074a64296927691a47043a732a1322130742074a6a3767263a73232404296a376927672637063
private theorem box12266_11_gram69_checked : box12266_11_gram69.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram69_run (by decide +kernel)

private def box12266_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram68_right.bind (run row12266Orientation.signs 5 0x43204296327692639362))).map Grid.toRows)
private def box12266_11_gram70_run0 : Option (Grid 12) := box12266_11_gram70_run0Rows.map Grid.ofRows
private theorem box12266_11_gram70_run0_eq : (box12266_11_gram68_right.bind (run row12266Orientation.signs 5 0x43204296327692639362)) = box12266_11_gram70_run0 := by decide +kernel

private theorem box12266_11_gram70_run : box12266_11_gram68_right.bind (run row12266Orientation.signs 5 0x43204296327692639362) = box12266_11_gram70_run0 :=
  box12266_11_gram70_run0_eq

def box12266_11_gram70 : Tree 12 := .close 5 0x43204296327692639362
private theorem box12266_11_gram70_checked : box12266_11_gram70.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram70_run (by decide +kernel)

def box12266_11_gram68 : Tree 12 := .split 7 0x32404210213032404210a3944031 3 6 (159830800097917) box12266_11_gram69 box12266_11_gram70
private theorem box12266_11_gram68_checked : box12266_11_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram68_run box12266_11_gram68_left_eq box12266_11_gram68_right_eq box12266_11_gram69_checked box12266_11_gram70_checked

def box12266_11_gram66 : Tree 12 := .split 3 0x42a691a4a964 3 4 (71177256309250) box12266_11_gram67 box12266_11_gram68
private theorem box12266_11_gram66_checked : box12266_11_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram66_run box12266_11_gram66_left_eq box12266_11_gram66_right_eq box12266_11_gram67_checked box12266_11_gram68_checked

private def box12266_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram65_right.bind (run row12266Orientation.signs 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12266_11_gram71_run0 : Option (Grid 12) := box12266_11_gram71_run0Rows.map Grid.ofRows
private theorem box12266_11_gram71_run0_eq : (box12266_11_gram65_right.bind (run row12266Orientation.signs 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964)) = box12266_11_gram71_run0 := by decide +kernel

private theorem box12266_11_gram71_run : box12266_11_gram65_right.bind (run row12266Orientation.signs 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964) = box12266_11_gram71_run0 :=
  box12266_11_gram71_run0_eq

def box12266_11_gram71 : Tree 12 := .close 17 0xa96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a964
private theorem box12266_11_gram71_checked : box12266_11_gram71.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram71_run (by decide +kernel)

def box12266_11_gram65 : Tree 12 := .split 1 0x9376 4 6 (-71177256309251) box12266_11_gram66 box12266_11_gram71
private theorem box12266_11_gram65_checked : box12266_11_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram65_run box12266_11_gram65_left_eq box12266_11_gram65_right_eq box12266_11_gram66_checked box12266_11_gram71_checked

def box12266_11_gram57 : Tree 12 := .split 1 0x7496 3 6 (115052523533644) box12266_11_gram58 box12266_11_gram65
theorem box12266_11_gram57_checked : box12266_11_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram57_run box12266_11_gram57_left_eq box12266_11_gram57_right_eq box12266_11_gram58_checked box12266_11_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
