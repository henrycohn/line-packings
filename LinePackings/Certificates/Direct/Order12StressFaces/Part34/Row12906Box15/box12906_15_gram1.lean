module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box15.Bounds

/-! # Gram checks for row 12906 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12906_15_gram1_run : box12906_15_gram0_left.bind (run row12906Orientation.signs 0 0x0) = box12906_15_gram0_left :=
  run_from_zero row12906Orientation.signs 0 box12906_15_gram0_left

private def box12906_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram0_left 0 0 0 4 (102191421351768) false).map Grid.toRows)
private def box12906_15_gram1_left : Option (Grid 12) := box12906_15_gram1_leftRows.map Grid.ofRows
private theorem box12906_15_gram1_left_eq : splitChild? row12906Orientation.signs box12906_15_gram0_left 0 0 0 4 (102191421351768) false = box12906_15_gram1_left := by decide +kernel

private def box12906_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram0_left 0 0 0 4 (102191421351768) true).map Grid.toRows)
private def box12906_15_gram1_right : Option (Grid 12) := box12906_15_gram1_rightRows.map Grid.ofRows
private theorem box12906_15_gram1_right_eq : splitChild? row12906Orientation.signs box12906_15_gram0_left 0 0 0 4 (102191421351768) true = box12906_15_gram1_right := by decide +kernel

private theorem box12906_15_gram2_run : box12906_15_gram1_left.bind (run row12906Orientation.signs 0 0x0) = box12906_15_gram1_left :=
  run_from_zero row12906Orientation.signs 0 box12906_15_gram1_left

private def box12906_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram1_left 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box12906_15_gram2_left : Option (Grid 12) := box12906_15_gram2_leftRows.map Grid.ofRows
private theorem box12906_15_gram2_left_eq : splitChild? row12906Orientation.signs box12906_15_gram1_left 0 0 0 6 (74831993377561) false = box12906_15_gram2_left := by decide +kernel

private def box12906_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram1_left 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box12906_15_gram2_right : Option (Grid 12) := box12906_15_gram2_rightRows.map Grid.ofRows
private theorem box12906_15_gram2_right_eq : splitChild? row12906Orientation.signs box12906_15_gram1_left 0 0 0 6 (74831993377561) true = box12906_15_gram2_right := by decide +kernel

private def box12906_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_15_gram2_left.bind (run row12906Orientation.signs 4 0x86a4869484608640))).map Grid.toRows)
private def box12906_15_gram3_run0 : Option (Grid 12) := box12906_15_gram3_run0Rows.map Grid.ofRows
private theorem box12906_15_gram3_run0_eq : (box12906_15_gram2_left.bind (run row12906Orientation.signs 4 0x86a4869484608640)) = box12906_15_gram3_run0 := by decide +kernel

private theorem box12906_15_gram3_run : box12906_15_gram2_left.bind (run row12906Orientation.signs 4 0x86a4869484608640) = box12906_15_gram3_run0 :=
  box12906_15_gram3_run0_eq

def box12906_15_gram3 : Tree 12 := .close 4 0x86a4869484608640
private theorem box12906_15_gram3_checked : box12906_15_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box12906_15_gram3_run (by decide +kernel)

private def box12906_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_15_gram2_right.bind (run row12906Orientation.signs 2 0x63806320))).map Grid.toRows)
private def box12906_15_gram4_run0 : Option (Grid 12) := box12906_15_gram4_run0Rows.map Grid.ofRows
private theorem box12906_15_gram4_run0_eq : (box12906_15_gram2_right.bind (run row12906Orientation.signs 2 0x63806320)) = box12906_15_gram4_run0 := by decide +kernel

private theorem box12906_15_gram4_run : box12906_15_gram2_right.bind (run row12906Orientation.signs 2 0x63806320) = box12906_15_gram4_run0 :=
  box12906_15_gram4_run0_eq

private def box12906_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram4_run0 0 0 0 4 (66033896652685) false).map Grid.toRows)
private def box12906_15_gram4_left : Option (Grid 12) := box12906_15_gram4_leftRows.map Grid.ofRows
private theorem box12906_15_gram4_left_eq : splitChild? row12906Orientation.signs box12906_15_gram4_run0 0 0 0 4 (66033896652685) false = box12906_15_gram4_left := by decide +kernel

private def box12906_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram4_run0 0 0 0 4 (66033896652685) true).map Grid.toRows)
private def box12906_15_gram4_right : Option (Grid 12) := box12906_15_gram4_rightRows.map Grid.ofRows
private theorem box12906_15_gram4_right_eq : splitChild? row12906Orientation.signs box12906_15_gram4_run0 0 0 0 4 (66033896652685) true = box12906_15_gram4_right := by decide +kernel

private def box12906_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_15_gram4_left.bind (run row12906Orientation.signs 17 0x613232a1a2613261213061203210639893a4a3649364a16461438640634021404320))).map Grid.toRows)
private def box12906_15_gram5_run0 : Option (Grid 12) := box12906_15_gram5_run0Rows.map Grid.ofRows
private theorem box12906_15_gram5_run0_eq : (box12906_15_gram4_left.bind (run row12906Orientation.signs 17 0x613232a1a2613261213061203210639893a4a3649364a16461438640634021404320)) = box12906_15_gram5_run0 := by decide +kernel

private theorem box12906_15_gram5_run : box12906_15_gram4_left.bind (run row12906Orientation.signs 17 0x613232a1a2613261213061203210639893a4a3649364a16461438640634021404320) = box12906_15_gram5_run0 :=
  box12906_15_gram5_run0_eq

def box12906_15_gram5 : Tree 12 := .close 17 0x613232a1a2613261213061203210639893a4a3649364a16461438640634021404320
private theorem box12906_15_gram5_checked : box12906_15_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box12906_15_gram5_run (by decide +kernel)

private def box12906_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_15_gram4_right.bind (run row12906Orientation.signs 21 0x4021426021606140213060949064406190416041324042a992a691a690a6a064a263a063614363404310))).map Grid.toRows)
private def box12906_15_gram6_run0 : Option (Grid 12) := box12906_15_gram6_run0Rows.map Grid.ofRows
private theorem box12906_15_gram6_run0_eq : (box12906_15_gram4_right.bind (run row12906Orientation.signs 21 0x4021426021606140213060949064406190416041324042a992a691a690a6a064a263a063614363404310)) = box12906_15_gram6_run0 := by decide +kernel

private theorem box12906_15_gram6_run : box12906_15_gram4_right.bind (run row12906Orientation.signs 21 0x4021426021606140213060949064406190416041324042a992a691a690a6a064a263a063614363404310) = box12906_15_gram6_run0 :=
  box12906_15_gram6_run0_eq

def box12906_15_gram6 : Tree 12 := .close 21 0x4021426021606140213060949064406190416041324042a992a691a690a6a064a263a063614363404310
private theorem box12906_15_gram6_checked : box12906_15_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_15_gram6_run (by decide +kernel)

def box12906_15_gram4 : Tree 12 := .split 2 0x63806320 0 4 (66033896652685) box12906_15_gram5 box12906_15_gram6
private theorem box12906_15_gram4_checked : box12906_15_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12906_15_gram4_run box12906_15_gram4_left_eq box12906_15_gram4_right_eq box12906_15_gram5_checked box12906_15_gram6_checked

def box12906_15_gram2 : Tree 12 := .split 0 0x0 0 6 (74831993377561) box12906_15_gram3 box12906_15_gram4
private theorem box12906_15_gram2_checked : box12906_15_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12906_15_gram2_run box12906_15_gram2_left_eq box12906_15_gram2_right_eq box12906_15_gram3_checked box12906_15_gram4_checked

private def box12906_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_15_gram1_right.bind (run row12906Orientation.signs 10 0x6431634061404031638086408430431040314310))).map Grid.toRows)
private def box12906_15_gram7_run0 : Option (Grid 12) := box12906_15_gram7_run0Rows.map Grid.ofRows
private theorem box12906_15_gram7_run0_eq : (box12906_15_gram1_right.bind (run row12906Orientation.signs 10 0x6431634061404031638086408430431040314310)) = box12906_15_gram7_run0 := by decide +kernel

private theorem box12906_15_gram7_run : box12906_15_gram1_right.bind (run row12906Orientation.signs 10 0x6431634061404031638086408430431040314310) = box12906_15_gram7_run0 :=
  box12906_15_gram7_run0_eq

def box12906_15_gram7 : Tree 12 := .close 10 0x6431634061404031638086408430431040314310
private theorem box12906_15_gram7_checked : box12906_15_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_15_gram7_run (by decide +kernel)

def box12906_15_gram1 : Tree 12 := .split 0 0x0 0 4 (102191421351768) box12906_15_gram2 box12906_15_gram7
theorem box12906_15_gram1_checked : box12906_15_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_15_gram1_run box12906_15_gram1_left_eq box12906_15_gram1_right_eq box12906_15_gram2_checked box12906_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
