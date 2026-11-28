module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

/-! # Gram checks for row 26365 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_6_gram30_run : box26365_6_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram2_right

private def box26365_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram2_right 0 0 2 4 (-145368973397308) false).map Grid.toRows)
private def box26365_6_gram30_left : Option (Grid 12) := box26365_6_gram30_leftRows.map Grid.ofRows
private theorem box26365_6_gram30_left_eq : splitChild? row26365Orientation.signs box26365_6_gram2_right 0 0 2 4 (-145368973397308) false = box26365_6_gram30_left := by decide +kernel

private def box26365_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram2_right 0 0 2 4 (-145368973397308) true).map Grid.toRows)
private def box26365_6_gram30_right : Option (Grid 12) := box26365_6_gram30_rightRows.map Grid.ofRows
private theorem box26365_6_gram30_right_eq : splitChild? row26365Orientation.signs box26365_6_gram2_right 0 0 2 4 (-145368973397308) true = box26365_6_gram30_right := by decide +kernel

private def box26365_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram30_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_6_gram31_run0 : Option (Grid 12) := box26365_6_gram31_run0Rows.map Grid.ofRows
private theorem box26365_6_gram31_run0_eq : (box26365_6_gram30_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_6_gram31_run0 := by decide +kernel

private theorem box26365_6_gram31_run : box26365_6_gram30_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_6_gram31_run0 :=
  box26365_6_gram31_run0_eq

def box26365_6_gram31 : Tree 12 := .close 1 0x4120
private theorem box26365_6_gram31_checked : box26365_6_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram31_run (by decide +kernel)

private def box26365_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram30_right.bind (run row26365Orientation.signs 9 0xa186a821a16565a1a261a186a821a165a261))).map Grid.toRows)
private def box26365_6_gram32_run0 : Option (Grid 12) := box26365_6_gram32_run0Rows.map Grid.ofRows
private theorem box26365_6_gram32_run0_eq : (box26365_6_gram30_right.bind (run row26365Orientation.signs 9 0xa186a821a16565a1a261a186a821a165a261)) = box26365_6_gram32_run0 := by decide +kernel

private theorem box26365_6_gram32_run : box26365_6_gram30_right.bind (run row26365Orientation.signs 9 0xa186a821a16565a1a261a186a821a165a261) = box26365_6_gram32_run0 :=
  box26365_6_gram32_run0_eq

private def box26365_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram32_run0 0 0 2 9 (-136507749586644) false).map Grid.toRows)
private def box26365_6_gram32_left : Option (Grid 12) := box26365_6_gram32_leftRows.map Grid.ofRows
private theorem box26365_6_gram32_left_eq : splitChild? row26365Orientation.signs box26365_6_gram32_run0 0 0 2 9 (-136507749586644) false = box26365_6_gram32_left := by decide +kernel

private def box26365_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram32_run0 0 0 2 9 (-136507749586644) true).map Grid.toRows)
private def box26365_6_gram32_right : Option (Grid 12) := box26365_6_gram32_rightRows.map Grid.ofRows
private theorem box26365_6_gram32_right_eq : splitChild? row26365Orientation.signs box26365_6_gram32_run0 0 0 2 9 (-136507749586644) true = box26365_6_gram32_right := by decide +kernel

private theorem box26365_6_gram33_run : box26365_6_gram32_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram32_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram32_left

private def box26365_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram32_left 0 0 2 4 (-127486090070164) false).map Grid.toRows)
private def box26365_6_gram33_left : Option (Grid 12) := box26365_6_gram33_leftRows.map Grid.ofRows
private theorem box26365_6_gram33_left_eq : splitChild? row26365Orientation.signs box26365_6_gram32_left 0 0 2 4 (-127486090070164) false = box26365_6_gram33_left := by decide +kernel

private def box26365_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram32_left 0 0 2 4 (-127486090070164) true).map Grid.toRows)
private def box26365_6_gram33_right : Option (Grid 12) := box26365_6_gram33_rightRows.map Grid.ofRows
private theorem box26365_6_gram33_right_eq : splitChild? row26365Orientation.signs box26365_6_gram32_left 0 0 2 4 (-127486090070164) true = box26365_6_gram33_right := by decide +kernel

private def box26365_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram33_left.bind (run row26365Orientation.signs 26 0xa742a251a297a1865293a951a82153219140a297a186a1659072704265a1a951a251a821a297a186529374929132a82132402140))).map Grid.toRows)
private def box26365_6_gram34_run0 : Option (Grid 12) := box26365_6_gram34_run0Rows.map Grid.ofRows
private theorem box26365_6_gram34_run0_eq : (box26365_6_gram33_left.bind (run row26365Orientation.signs 26 0xa742a251a297a1865293a951a82153219140a297a186a1659072704265a1a951a251a821a297a186529374929132a82132402140)) = box26365_6_gram34_run0 := by decide +kernel

private theorem box26365_6_gram34_run : box26365_6_gram33_left.bind (run row26365Orientation.signs 26 0xa742a251a297a1865293a951a82153219140a297a186a1659072704265a1a951a251a821a297a186529374929132a82132402140) = box26365_6_gram34_run0 :=
  box26365_6_gram34_run0_eq

private def box26365_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram34_run0 0 0 2 9 (-148152113736711) false).map Grid.toRows)
private def box26365_6_gram34_left : Option (Grid 12) := box26365_6_gram34_leftRows.map Grid.ofRows
private theorem box26365_6_gram34_left_eq : splitChild? row26365Orientation.signs box26365_6_gram34_run0 0 0 2 9 (-148152113736711) false = box26365_6_gram34_left := by decide +kernel

private def box26365_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram34_run0 0 0 2 9 (-148152113736711) true).map Grid.toRows)
private def box26365_6_gram34_right : Option (Grid 12) := box26365_6_gram34_rightRows.map Grid.ofRows
private theorem box26365_6_gram34_right_eq : splitChild? row26365Orientation.signs box26365_6_gram34_run0 0 0 2 9 (-148152113736711) true = box26365_6_gram34_right := by decide +kernel

private def box26365_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram34_left.bind (run row26365Orientation.signs 22 0xa195a194a96296a1a261a951a251914091a5a1955293a962a251904153219140a29791a552939072a9629642))).map Grid.toRows)
private def box26365_6_gram35_run0 : Option (Grid 12) := box26365_6_gram35_run0Rows.map Grid.ofRows
private theorem box26365_6_gram35_run0_eq : (box26365_6_gram34_left.bind (run row26365Orientation.signs 22 0xa195a194a96296a1a261a951a251914091a5a1955293a962a251904153219140a29791a552939072a9629642)) = box26365_6_gram35_run0 := by decide +kernel

private theorem box26365_6_gram35_run : box26365_6_gram34_left.bind (run row26365Orientation.signs 22 0xa195a194a96296a1a261a951a251914091a5a1955293a962a251904153219140a29791a552939072a9629642) = box26365_6_gram35_run0 :=
  box26365_6_gram35_run0_eq

def box26365_6_gram35 : Tree 12 := .close 22 0xa195a194a96296a1a261a951a251914091a5a1955293a962a251904153219140a29791a552939072a9629642
private theorem box26365_6_gram35_checked : box26365_6_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram35_run (by decide +kernel)

private def box26365_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram34_right.bind (run row26365Orientation.signs 5 0x904191a59072a9629642))).map Grid.toRows)
private def box26365_6_gram36_run0 : Option (Grid 12) := box26365_6_gram36_run0Rows.map Grid.ofRows
private theorem box26365_6_gram36_run0_eq : (box26365_6_gram34_right.bind (run row26365Orientation.signs 5 0x904191a59072a9629642)) = box26365_6_gram36_run0 := by decide +kernel

private theorem box26365_6_gram36_run : box26365_6_gram34_right.bind (run row26365Orientation.signs 5 0x904191a59072a9629642) = box26365_6_gram36_run0 :=
  box26365_6_gram36_run0_eq

def box26365_6_gram36 : Tree 12 := .close 5 0x904191a59072a9629642
private theorem box26365_6_gram36_checked : box26365_6_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram36_run (by decide +kernel)

def box26365_6_gram34 : Tree 12 := .split 26 0xa742a251a297a1865293a951a82153219140a297a186a1659072704265a1a951a251a821a297a186529374929132a82132402140 2 9 (-148152113736711) box26365_6_gram35 box26365_6_gram36
private theorem box26365_6_gram34_checked : box26365_6_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram34_run box26365_6_gram34_left_eq box26365_6_gram34_right_eq box26365_6_gram35_checked box26365_6_gram36_checked

private def box26365_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram33_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_6_gram37_run0 : Option (Grid 12) := box26365_6_gram37_run0Rows.map Grid.ofRows
private theorem box26365_6_gram37_run0_eq : (box26365_6_gram33_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_6_gram37_run0 := by decide +kernel

private theorem box26365_6_gram37_run : box26365_6_gram33_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_6_gram37_run0 :=
  box26365_6_gram37_run0_eq

private def box26365_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram37_run0 0 0 2 9 (-148152113736711) false).map Grid.toRows)
private def box26365_6_gram37_left : Option (Grid 12) := box26365_6_gram37_leftRows.map Grid.ofRows
private theorem box26365_6_gram37_left_eq : splitChild? row26365Orientation.signs box26365_6_gram37_run0 0 0 2 9 (-148152113736711) false = box26365_6_gram37_left := by decide +kernel

private def box26365_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram37_run0 0 0 2 9 (-148152113736711) true).map Grid.toRows)
private def box26365_6_gram37_right : Option (Grid 12) := box26365_6_gram37_rightRows.map Grid.ofRows
private theorem box26365_6_gram37_right_eq : splitChild? row26365Orientation.signs box26365_6_gram37_run0 0 0 2 9 (-148152113736711) true = box26365_6_gram37_right := by decide +kernel

private def box26365_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram37_left.bind (run row26365Orientation.signs 5 0x9130a29774929072a742))).map Grid.toRows)
private def box26365_6_gram38_run0 : Option (Grid 12) := box26365_6_gram38_run0Rows.map Grid.ofRows
private theorem box26365_6_gram38_run0_eq : (box26365_6_gram37_left.bind (run row26365Orientation.signs 5 0x9130a29774929072a742)) = box26365_6_gram38_run0 := by decide +kernel

private theorem box26365_6_gram38_run : box26365_6_gram37_left.bind (run row26365Orientation.signs 5 0x9130a29774929072a742) = box26365_6_gram38_run0 :=
  box26365_6_gram38_run0_eq

private def box26365_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram38_run0 0 0 2 4 (-118544648406592) false).map Grid.toRows)
private def box26365_6_gram38_left : Option (Grid 12) := box26365_6_gram38_leftRows.map Grid.ofRows
private theorem box26365_6_gram38_left_eq : splitChild? row26365Orientation.signs box26365_6_gram38_run0 0 0 2 4 (-118544648406592) false = box26365_6_gram38_left := by decide +kernel

private def box26365_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram38_run0 0 0 2 4 (-118544648406592) true).map Grid.toRows)
private def box26365_6_gram38_right : Option (Grid 12) := box26365_6_gram38_rightRows.map Grid.ofRows
private theorem box26365_6_gram38_right_eq : splitChild? row26365Orientation.signs box26365_6_gram38_run0 0 0 2 4 (-118544648406592) true = box26365_6_gram38_right := by decide +kernel

private def box26365_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram38_left.bind (run row26365Orientation.signs 29 0xa195a962a951a2519140a297a186a165619421945293a742904265a1a251a82153219140a297a186529374929072a74296427042a82132402140))).map Grid.toRows)
private def box26365_6_gram39_run0 : Option (Grid 12) := box26365_6_gram39_run0Rows.map Grid.ofRows
private theorem box26365_6_gram39_run0_eq : (box26365_6_gram38_left.bind (run row26365Orientation.signs 29 0xa195a962a951a2519140a297a186a165619421945293a742904265a1a251a82153219140a297a186529374929072a74296427042a82132402140)) = box26365_6_gram39_run0 := by decide +kernel

private theorem box26365_6_gram39_run : box26365_6_gram38_left.bind (run row26365Orientation.signs 29 0xa195a962a951a2519140a297a186a165619421945293a742904265a1a251a82153219140a297a186529374929072a74296427042a82132402140) = box26365_6_gram39_run0 :=
  box26365_6_gram39_run0_eq

def box26365_6_gram39 : Tree 12 := .close 29 0xa195a962a951a2519140a297a186a165619421945293a742904265a1a251a82153219140a297a186529374929072a74296427042a82132402140
private theorem box26365_6_gram39_checked : box26365_6_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram39_run (by decide +kernel)

private def box26365_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram38_right.bind (run row26365Orientation.signs 2 0x94209042))).map Grid.toRows)
private def box26365_6_gram40_run0 : Option (Grid 12) := box26365_6_gram40_run0Rows.map Grid.ofRows
private theorem box26365_6_gram40_run0_eq : (box26365_6_gram38_right.bind (run row26365Orientation.signs 2 0x94209042)) = box26365_6_gram40_run0 := by decide +kernel

private theorem box26365_6_gram40_run : box26365_6_gram38_right.bind (run row26365Orientation.signs 2 0x94209042) = box26365_6_gram40_run0 :=
  box26365_6_gram40_run0_eq

def box26365_6_gram40 : Tree 12 := .close 2 0x94209042
private theorem box26365_6_gram40_checked : box26365_6_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram40_run (by decide +kernel)

def box26365_6_gram38 : Tree 12 := .split 5 0x9130a29774929072a742 2 4 (-118544648406592) box26365_6_gram39 box26365_6_gram40
private theorem box26365_6_gram38_checked : box26365_6_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram38_run box26365_6_gram38_left_eq box26365_6_gram38_right_eq box26365_6_gram39_checked box26365_6_gram40_checked

private def box26365_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram37_right.bind (run row26365Orientation.signs 32 0xa297a186a951a821a297a186a16565a1a951a251a821a186a1656194219465a1a8219140a297a1652194907265a1a951a18670929041a82191409130a2977096529376927492609290729642))).map Grid.toRows)
private def box26365_6_gram41_run0 : Option (Grid 12) := box26365_6_gram41_run0Rows.map Grid.ofRows
private theorem box26365_6_gram41_run0_eq : (box26365_6_gram37_right.bind (run row26365Orientation.signs 32 0xa297a186a951a821a297a186a16565a1a951a251a821a186a1656194219465a1a8219140a297a1652194907265a1a951a18670929041a82191409130a2977096529376927492609290729642)) = box26365_6_gram41_run0 := by decide +kernel

private def box26365_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram41_run0.bind (run row26365Orientation.signs 6 0xa297a186a951a821a297a186))).map Grid.toRows)
private def box26365_6_gram41_run32 : Option (Grid 12) := box26365_6_gram41_run32Rows.map Grid.ofRows
private theorem box26365_6_gram41_run32_eq : (box26365_6_gram41_run0.bind (run row26365Orientation.signs 6 0xa297a186a951a821a297a186)) = box26365_6_gram41_run32 := by decide +kernel

private theorem box26365_6_gram41_run : box26365_6_gram37_right.bind (run row26365Orientation.signs 38 0xa297a186a951a821a297a186a16565a1a951a251a821a186a1656194219465a1a8219140a297a1652194907265a1a951a18670929041a82191409130a2977096529376927492609290729642) = box26365_6_gram41_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xa297a186a951a821a297a186a16565a1a951a251a821a186a1656194219465a1a8219140a297a1652194907265a1a951a18670929041a82191409130a2977096529376927492609290729642 box26365_6_gram41_run0_eq (box26365_6_gram41_run32_eq)

private def box26365_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram41_run32 0 0 2 4 (-118544648406592) false).map Grid.toRows)
private def box26365_6_gram41_left : Option (Grid 12) := box26365_6_gram41_leftRows.map Grid.ofRows
private theorem box26365_6_gram41_left_eq : splitChild? row26365Orientation.signs box26365_6_gram41_run32 0 0 2 4 (-118544648406592) false = box26365_6_gram41_left := by decide +kernel

private def box26365_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram41_run32 0 0 2 4 (-118544648406592) true).map Grid.toRows)
private def box26365_6_gram41_right : Option (Grid 12) := box26365_6_gram41_rightRows.map Grid.ofRows
private theorem box26365_6_gram41_right_eq : splitChild? row26365Orientation.signs box26365_6_gram41_run32 0 0 2 4 (-118544648406592) true = box26365_6_gram41_right := by decide +kernel

private def box26365_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram41_left.bind (run row26365Orientation.signs 6 0x904191a5a9629642a2512140))).map Grid.toRows)
private def box26365_6_gram42_run0 : Option (Grid 12) := box26365_6_gram42_run0Rows.map Grid.ofRows
private theorem box26365_6_gram42_run0_eq : (box26365_6_gram41_left.bind (run row26365Orientation.signs 6 0x904191a5a9629642a2512140)) = box26365_6_gram42_run0 := by decide +kernel

private theorem box26365_6_gram42_run : box26365_6_gram41_left.bind (run row26365Orientation.signs 6 0x904191a5a9629642a2512140) = box26365_6_gram42_run0 :=
  box26365_6_gram42_run0_eq

def box26365_6_gram42 : Tree 12 := .close 6 0x904191a5a9629642a2512140
private theorem box26365_6_gram42_checked : box26365_6_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram42_run (by decide +kernel)

private def box26365_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram41_right.bind (run row26365Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26365_6_gram43_run0 : Option (Grid 12) := box26365_6_gram43_run0Rows.map Grid.ofRows
private theorem box26365_6_gram43_run0_eq : (box26365_6_gram41_right.bind (run row26365Orientation.signs 1 0x7042)) = box26365_6_gram43_run0 := by decide +kernel

private theorem box26365_6_gram43_run : box26365_6_gram41_right.bind (run row26365Orientation.signs 1 0x7042) = box26365_6_gram43_run0 :=
  box26365_6_gram43_run0_eq

def box26365_6_gram43 : Tree 12 := .close 1 0x7042
private theorem box26365_6_gram43_checked : box26365_6_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram43_run (by decide +kernel)

def box26365_6_gram41 : Tree 12 := .split 38 0xa297a186a951a821a297a186a16565a1a951a251a821a186a1656194219465a1a8219140a297a1652194907265a1a951a18670929041a82191409130a2977096529376927492609290729642 2 4 (-118544648406592) box26365_6_gram42 box26365_6_gram43
private theorem box26365_6_gram41_checked : box26365_6_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram41_run box26365_6_gram41_left_eq box26365_6_gram41_right_eq box26365_6_gram42_checked box26365_6_gram43_checked

def box26365_6_gram37 : Tree 12 := .split 2 0x70427492 2 9 (-148152113736711) box26365_6_gram38 box26365_6_gram41
private theorem box26365_6_gram37_checked : box26365_6_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram37_run box26365_6_gram37_left_eq box26365_6_gram37_right_eq box26365_6_gram38_checked box26365_6_gram41_checked

def box26365_6_gram33 : Tree 12 := .split 0 0x0 2 4 (-127486090070164) box26365_6_gram34 box26365_6_gram37
private theorem box26365_6_gram33_checked : box26365_6_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram33_run box26365_6_gram33_left_eq box26365_6_gram33_right_eq box26365_6_gram34_checked box26365_6_gram37_checked

private def box26365_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram32_right.bind (run row26365Orientation.signs 2 0x52939042))).map Grid.toRows)
private def box26365_6_gram44_run0 : Option (Grid 12) := box26365_6_gram44_run0Rows.map Grid.ofRows
private theorem box26365_6_gram44_run0_eq : (box26365_6_gram32_right.bind (run row26365Orientation.signs 2 0x52939042)) = box26365_6_gram44_run0 := by decide +kernel

private theorem box26365_6_gram44_run : box26365_6_gram32_right.bind (run row26365Orientation.signs 2 0x52939042) = box26365_6_gram44_run0 :=
  box26365_6_gram44_run0_eq

private def box26365_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram44_run0 0 0 2 4 (-127486090070164) false).map Grid.toRows)
private def box26365_6_gram44_left : Option (Grid 12) := box26365_6_gram44_leftRows.map Grid.ofRows
private theorem box26365_6_gram44_left_eq : splitChild? row26365Orientation.signs box26365_6_gram44_run0 0 0 2 4 (-127486090070164) false = box26365_6_gram44_left := by decide +kernel

private def box26365_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram44_run0 0 0 2 4 (-127486090070164) true).map Grid.toRows)
private def box26365_6_gram44_right : Option (Grid 12) := box26365_6_gram44_rightRows.map Grid.ofRows
private theorem box26365_6_gram44_right_eq : splitChild? row26365Orientation.signs box26365_6_gram44_run0 0 0 2 4 (-127486090070164) true = box26365_6_gram44_right := by decide +kernel

private def box26365_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram44_left.bind (run row26365Orientation.signs 32 0xa195a962a261a2519140a18691a5a195a962a2519041a8219140a18691a5a1959072a962a951a2519041a82191407096a186609452937692964290429132a251a82132402140))).map Grid.toRows)
private def box26365_6_gram45_run0 : Option (Grid 12) := box26365_6_gram45_run0Rows.map Grid.ofRows
private theorem box26365_6_gram45_run0_eq : (box26365_6_gram44_left.bind (run row26365Orientation.signs 32 0xa195a962a261a2519140a18691a5a195a962a2519041a8219140a18691a5a1959072a962a951a2519041a82191407096a186609452937692964290429132a251a82132402140)) = box26365_6_gram45_run0 := by decide +kernel

private def box26365_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram45_run0.bind (run row26365Orientation.signs 3 0xa195a962a261))).map Grid.toRows)
private def box26365_6_gram45_run32 : Option (Grid 12) := box26365_6_gram45_run32Rows.map Grid.ofRows
private theorem box26365_6_gram45_run32_eq : (box26365_6_gram45_run0.bind (run row26365Orientation.signs 3 0xa195a962a261)) = box26365_6_gram45_run32 := by decide +kernel

private theorem box26365_6_gram45_run : box26365_6_gram44_left.bind (run row26365Orientation.signs 35 0xa195a962a261a2519140a18691a5a195a962a2519041a8219140a18691a5a1959072a962a951a2519041a82191407096a186609452937692964290429132a251a82132402140) = box26365_6_gram45_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa195a962a261a2519140a18691a5a195a962a2519041a8219140a18691a5a1959072a962a951a2519041a82191407096a186609452937692964290429132a251a82132402140 box26365_6_gram45_run0_eq (box26365_6_gram45_run32_eq)

def box26365_6_gram45 : Tree 12 := .close 35 0xa195a962a261a2519140a18691a5a195a962a2519041a8219140a18691a5a1959072a962a951a2519041a82191407096a186609452937692964290429132a251a82132402140
private theorem box26365_6_gram45_checked : box26365_6_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram45_run (by decide +kernel)

private def box26365_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram44_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a16565a1a821a251a1865293a82132909140a1652194907265a190419130a18670929072a8217096a264769260929642))).map Grid.toRows)
private def box26365_6_gram46_run0 : Option (Grid 12) := box26365_6_gram46_run0Rows.map Grid.ofRows
private theorem box26365_6_gram46_run0_eq : (box26365_6_gram44_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a16565a1a821a251a1865293a82132909140a1652194907265a190419130a18670929072a8217096a264769260929642)) = box26365_6_gram46_run0 := by decide +kernel

private def box26365_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram46_run0.bind (run row26365Orientation.signs 3 0xa186a16565a1))).map Grid.toRows)
private def box26365_6_gram46_run32 : Option (Grid 12) := box26365_6_gram46_run32Rows.map Grid.ofRows
private theorem box26365_6_gram46_run32_eq : (box26365_6_gram46_run0.bind (run row26365Orientation.signs 3 0xa186a16565a1)) = box26365_6_gram46_run32 := by decide +kernel

private theorem box26365_6_gram46_run : box26365_6_gram44_right.bind (run row26365Orientation.signs 35 0xa186a16565a1a251a821a186a16565a1a251a821a186a16565a1a821a251a1865293a82132909140a1652194907265a190419130a18670929072a8217096a264769260929642) = box26365_6_gram46_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa186a16565a1a251a821a186a16565a1a251a821a186a16565a1a821a251a1865293a82132909140a1652194907265a190419130a18670929072a8217096a264769260929642 box26365_6_gram46_run0_eq (box26365_6_gram46_run32_eq)

private def box26365_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram46_run32 0 0 2 9 (-124863385436578) false).map Grid.toRows)
private def box26365_6_gram46_left : Option (Grid 12) := box26365_6_gram46_leftRows.map Grid.ofRows
private theorem box26365_6_gram46_left_eq : splitChild? row26365Orientation.signs box26365_6_gram46_run32 0 0 2 9 (-124863385436578) false = box26365_6_gram46_left := by decide +kernel

private def box26365_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram46_run32 0 0 2 9 (-124863385436578) true).map Grid.toRows)
private def box26365_6_gram46_right : Option (Grid 12) := box26365_6_gram46_rightRows.map Grid.ofRows
private theorem box26365_6_gram46_right_eq : splitChild? row26365Orientation.signs box26365_6_gram46_run32 0 0 2 9 (-124863385436578) true = box26365_6_gram46_right := by decide +kernel

private def box26365_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram46_left.bind (run row26365Orientation.signs 32 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821a297a186a165529365a1a951a251a8213210a297a186a1652194529365a1a951a251a821934091403210a297a186a165219452939072964265a1a951a251a821))).map Grid.toRows)
private def box26365_6_gram47_run0 : Option (Grid 12) := box26365_6_gram47_run0Rows.map Grid.ofRows
private theorem box26365_6_gram47_run0_eq : (box26365_6_gram46_left.bind (run row26365Orientation.signs 32 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821a297a186a165529365a1a951a251a8213210a297a186a1652194529365a1a951a251a821934091403210a297a186a165219452939072964265a1a951a251a821)) = box26365_6_gram47_run0 := by decide +kernel

private def box26365_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram47_run0.bind (run row26365Orientation.signs 22 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821))).map Grid.toRows)
private def box26365_6_gram47_run32 : Option (Grid 12) := box26365_6_gram47_run32Rows.map Grid.ofRows
private theorem box26365_6_gram47_run32_eq : (box26365_6_gram47_run0.bind (run row26365Orientation.signs 22 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821)) = box26365_6_gram47_run32 := by decide +kernel

private theorem box26365_6_gram47_run : box26365_6_gram46_left.bind (run row26365Orientation.signs 54 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821a297a186a165529365a1a951a251a8213210a297a186a1652194529365a1a951a251a821934091403210a297a186a165219452939072964265a1a951a251a821) = box26365_6_gram47_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821a297a186a165529365a1a951a251a8213210a297a186a1652194529365a1a951a251a821934091403210a297a186a165219452939072964265a1a951a251a821 box26365_6_gram47_run0_eq (box26365_6_gram47_run32_eq)

def box26365_6_gram47 : Tree 12 := .close 54 0xa961a951964091406140a18691a5a1956092a9629042a2519041a821a297a18691a5a195a962a951a251a821a297a186a165529365a1a951a251a8213210a297a186a1652194529365a1a951a251a821934091403210a297a186a165219452939072964265a1a951a251a821
private theorem box26365_6_gram47_checked : box26365_6_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram47_run (by decide +kernel)

private def box26365_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram46_right.bind (run row26365Orientation.signs 19 0xa186a195a962a84284328132a951a25132909640934091406140529360929072964290423290))).map Grid.toRows)
private def box26365_6_gram48_run0 : Option (Grid 12) := box26365_6_gram48_run0Rows.map Grid.ofRows
private theorem box26365_6_gram48_run0_eq : (box26365_6_gram46_right.bind (run row26365Orientation.signs 19 0xa186a195a962a84284328132a951a25132909640934091406140529360929072964290423290)) = box26365_6_gram48_run0 := by decide +kernel

private theorem box26365_6_gram48_run : box26365_6_gram46_right.bind (run row26365Orientation.signs 19 0xa186a195a962a84284328132a951a25132909640934091406140529360929072964290423290) = box26365_6_gram48_run0 :=
  box26365_6_gram48_run0_eq

def box26365_6_gram48 : Tree 12 := .close 19 0xa186a195a962a84284328132a951a25132909640934091406140529360929072964290423290
private theorem box26365_6_gram48_checked : box26365_6_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram48_run (by decide +kernel)

def box26365_6_gram46 : Tree 12 := .split 35 0xa186a16565a1a251a821a186a16565a1a251a821a186a16565a1a821a251a1865293a82132909140a1652194907265a190419130a18670929072a8217096a264769260929642 2 9 (-124863385436578) box26365_6_gram47 box26365_6_gram48
private theorem box26365_6_gram46_checked : box26365_6_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram46_run box26365_6_gram46_left_eq box26365_6_gram46_right_eq box26365_6_gram47_checked box26365_6_gram48_checked

def box26365_6_gram44 : Tree 12 := .split 2 0x52939042 2 4 (-127486090070164) box26365_6_gram45 box26365_6_gram46
private theorem box26365_6_gram44_checked : box26365_6_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram44_run box26365_6_gram44_left_eq box26365_6_gram44_right_eq box26365_6_gram45_checked box26365_6_gram46_checked

def box26365_6_gram32 : Tree 12 := .split 9 0xa186a821a16565a1a261a186a821a165a261 2 9 (-136507749586644) box26365_6_gram33 box26365_6_gram44
private theorem box26365_6_gram32_checked : box26365_6_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram32_run box26365_6_gram32_left_eq box26365_6_gram32_right_eq box26365_6_gram33_checked box26365_6_gram44_checked

def box26365_6_gram30 : Tree 12 := .split 0 0x0 2 4 (-145368973397308) box26365_6_gram31 box26365_6_gram32
theorem box26365_6_gram30_checked : box26365_6_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram30_run box26365_6_gram30_left_eq box26365_6_gram30_right_eq box26365_6_gram31_checked box26365_6_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
