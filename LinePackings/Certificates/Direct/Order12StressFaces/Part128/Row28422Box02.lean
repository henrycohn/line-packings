module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28422_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box28422_2_start : Option (Grid 12) := box28422_2_startRows.map Grid.ofRows
private theorem box28422_2_start_eq : (some (angleStart row28422Pattern row28422Cuts (204526754952379, 204896190859312))) = box28422_2_start := by decide +kernel

private def box28422_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531))).map Grid.toRows)
private def box28422_2_gram0_run0 : Option (Grid 12) := box28422_2_gram0_run0Rows.map Grid.ofRows
private theorem box28422_2_gram0_run0_eq : (box28422_2_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531)) = box28422_2_gram0_run0 := by decide +kernel

private theorem box28422_2_gram0_run : box28422_2_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531) = box28422_2_gram0_run0 :=
  box28422_2_gram0_run0_eq

private def box28422_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box28422_2_gram0_left : Option (Grid 12) := box28422_2_gram0_leftRows.map Grid.ofRows
private theorem box28422_2_gram0_left_eq : splitChild? row28422Orientation.signs box28422_2_gram0_run0 0 0 0 7 (110324860391599) false = box28422_2_gram0_left := by decide +kernel

private def box28422_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box28422_2_gram0_right : Option (Grid 12) := box28422_2_gram0_rightRows.map Grid.ofRows
private theorem box28422_2_gram0_right_eq : splitChild? row28422Orientation.signs box28422_2_gram0_run0 0 0 0 7 (110324860391599) true = box28422_2_gram0_right := by decide +kernel

private def box28422_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram0_left.bind (run row28422Orientation.signs 5 0x97817190978197207120))).map Grid.toRows)
private def box28422_2_gram1_run0 : Option (Grid 12) := box28422_2_gram1_run0Rows.map Grid.ofRows
private theorem box28422_2_gram1_run0_eq : (box28422_2_gram0_left.bind (run row28422Orientation.signs 5 0x97817190978197207120)) = box28422_2_gram1_run0 := by decide +kernel

private theorem box28422_2_gram1_run : box28422_2_gram0_left.bind (run row28422Orientation.signs 5 0x97817190978197207120) = box28422_2_gram1_run0 :=
  box28422_2_gram1_run0_eq

private def box28422_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram1_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box28422_2_gram1_left : Option (Grid 12) := box28422_2_gram1_leftRows.map Grid.ofRows
private theorem box28422_2_gram1_left_eq : splitChild? row28422Orientation.signs box28422_2_gram1_run0 0 0 4 7 (-110324860391599) false = box28422_2_gram1_left := by decide +kernel

private def box28422_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram1_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box28422_2_gram1_right : Option (Grid 12) := box28422_2_gram1_rightRows.map Grid.ofRows
private theorem box28422_2_gram1_right_eq : splitChild? row28422Orientation.signs box28422_2_gram1_run0 0 0 4 7 (-110324860391599) true = box28422_2_gram1_right := by decide +kernel

private def box28422_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram1_left.bind (run row28422Orientation.signs 9 0x71a4a194a97474907190a97097a4a0949740))).map Grid.toRows)
private def box28422_2_gram2_run0 : Option (Grid 12) := box28422_2_gram2_run0Rows.map Grid.ofRows
private theorem box28422_2_gram2_run0_eq : (box28422_2_gram1_left.bind (run row28422Orientation.signs 9 0x71a4a194a97474907190a97097a4a0949740)) = box28422_2_gram2_run0 := by decide +kernel

private theorem box28422_2_gram2_run : box28422_2_gram1_left.bind (run row28422Orientation.signs 9 0x71a4a194a97474907190a97097a4a0949740) = box28422_2_gram2_run0 :=
  box28422_2_gram2_run0_eq

def box28422_2_gram2 : Tree 12 := .close 9 0x71a4a194a97474907190a97097a4a0949740
private theorem box28422_2_gram2_checked : box28422_2_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram2_run (by decide +kernel)

private def box28422_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram1_right.bind (run row28422Orientation.signs 12 0x20877084807282a7a893a29121909270a1947084a9749740))).map Grid.toRows)
private def box28422_2_gram3_run0 : Option (Grid 12) := box28422_2_gram3_run0Rows.map Grid.ofRows
private theorem box28422_2_gram3_run0_eq : (box28422_2_gram1_right.bind (run row28422Orientation.signs 12 0x20877084807282a7a893a29121909270a1947084a9749740)) = box28422_2_gram3_run0 := by decide +kernel

private theorem box28422_2_gram3_run : box28422_2_gram1_right.bind (run row28422Orientation.signs 12 0x20877084807282a7a893a29121909270a1947084a9749740) = box28422_2_gram3_run0 :=
  box28422_2_gram3_run0_eq

def box28422_2_gram3 : Tree 12 := .close 12 0x20877084807282a7a893a29121909270a1947084a9749740
private theorem box28422_2_gram3_checked : box28422_2_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box28422_2_gram3_run (by decide +kernel)

def box28422_2_gram1 : Tree 12 := .split 5 0x97817190978197207120 4 7 (-110324860391599) box28422_2_gram2 box28422_2_gram3
private theorem box28422_2_gram1_checked : box28422_2_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_2_gram1_run box28422_2_gram1_left_eq box28422_2_gram1_right_eq box28422_2_gram2_checked box28422_2_gram3_checked

private theorem box28422_2_gram4_run : box28422_2_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_2_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_2_gram0_right

private def box28422_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram0_right 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box28422_2_gram4_left : Option (Grid 12) := box28422_2_gram4_leftRows.map Grid.ofRows
private theorem box28422_2_gram4_left_eq : splitChild? row28422Orientation.signs box28422_2_gram0_right 0 0 4 7 (-110324860391599) false = box28422_2_gram4_left := by decide +kernel

private def box28422_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram0_right 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box28422_2_gram4_right : Option (Grid 12) := box28422_2_gram4_rightRows.map Grid.ofRows
private theorem box28422_2_gram4_right_eq : splitChild? row28422Orientation.signs box28422_2_gram0_right 0 0 4 7 (-110324860391599) true = box28422_2_gram4_right := by decide +kernel

private def box28422_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram4_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_2_gram5_run0 : Option (Grid 12) := box28422_2_gram5_run0Rows.map Grid.ofRows
private theorem box28422_2_gram5_run0_eq : (box28422_2_gram4_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_2_gram5_run0 := by decide +kernel

private theorem box28422_2_gram5_run : box28422_2_gram4_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_2_gram5_run0 :=
  box28422_2_gram5_run0_eq

private def box28422_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram5_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box28422_2_gram5_left : Option (Grid 12) := box28422_2_gram5_leftRows.map Grid.ofRows
private theorem box28422_2_gram5_left_eq : splitChild? row28422Orientation.signs box28422_2_gram5_run0 0 0 0 7 (157610525625455) false = box28422_2_gram5_left := by decide +kernel

private def box28422_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram5_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box28422_2_gram5_right : Option (Grid 12) := box28422_2_gram5_rightRows.map Grid.ofRows
private theorem box28422_2_gram5_right_eq : splitChild? row28422Orientation.signs box28422_2_gram5_run0 0 0 0 7 (157610525625455) true = box28422_2_gram5_right := by decide +kernel

private def box28422_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram5_left.bind (run row28422Orientation.signs 2 0x97817130))).map Grid.toRows)
private def box28422_2_gram6_run0 : Option (Grid 12) := box28422_2_gram6_run0Rows.map Grid.ofRows
private theorem box28422_2_gram6_run0_eq : (box28422_2_gram5_left.bind (run row28422Orientation.signs 2 0x97817130)) = box28422_2_gram6_run0 := by decide +kernel

private theorem box28422_2_gram6_run : box28422_2_gram5_left.bind (run row28422Orientation.signs 2 0x97817130) = box28422_2_gram6_run0 :=
  box28422_2_gram6_run0_eq

private def box28422_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram6_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box28422_2_gram6_left : Option (Grid 12) := box28422_2_gram6_leftRows.map Grid.ofRows
private theorem box28422_2_gram6_left_eq : splitChild? row28422Orientation.signs box28422_2_gram6_run0 0 0 4 7 (-157610525625456) false = box28422_2_gram6_left := by decide +kernel

private def box28422_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram6_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box28422_2_gram6_right : Option (Grid 12) := box28422_2_gram6_rightRows.map Grid.ofRows
private theorem box28422_2_gram6_right_eq : splitChild? row28422Orientation.signs box28422_2_gram6_run0 0 0 4 7 (-157610525625456) true = box28422_2_gram6_right := by decide +kernel

private def box28422_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram6_left.bind (run row28422Orientation.signs 28 0xb091b981b081b051b19898a7b1a5ba7575a3a89398735073739197a0a1907190a940a097a087a87597a4a97475a3b7819781719097407340))).map Grid.toRows)
private def box28422_2_gram7_run0 : Option (Grid 12) := box28422_2_gram7_run0Rows.map Grid.ofRows
private theorem box28422_2_gram7_run0_eq : (box28422_2_gram6_left.bind (run row28422Orientation.signs 28 0xb091b981b081b051b19898a7b1a5ba7575a3a89398735073739197a0a1907190a940a097a087a87597a4a97475a3b7819781719097407340)) = box28422_2_gram7_run0 := by decide +kernel

private theorem box28422_2_gram7_run : box28422_2_gram6_left.bind (run row28422Orientation.signs 28 0xb091b981b081b051b19898a7b1a5ba7575a3a89398735073739197a0a1907190a940a097a087a87597a4a97475a3b7819781719097407340) = box28422_2_gram7_run0 :=
  box28422_2_gram7_run0_eq

def box28422_2_gram7 : Tree 12 := .close 28 0xb091b981b081b051b19898a7b1a5ba7575a3a89398735073739197a0a1907190a940a097a087a87597a4a97475a3b7819781719097407340
private theorem box28422_2_gram7_checked : box28422_2_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram7_run (by decide +kernel)

private def box28422_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740))).map Grid.toRows)
private def box28422_2_gram8_run0 : Option (Grid 12) := box28422_2_gram8_run0Rows.map Grid.ofRows
private theorem box28422_2_gram8_run0_eq : (box28422_2_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740)) = box28422_2_gram8_run0 := by decide +kernel

private theorem box28422_2_gram8_run : box28422_2_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740) = box28422_2_gram8_run0 :=
  box28422_2_gram8_run0_eq

def box28422_2_gram8 : Tree 12 := .close 6 0x71a4a194a9747190a9709740
private theorem box28422_2_gram8_checked : box28422_2_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box28422_2_gram8_run (by decide +kernel)

def box28422_2_gram6 : Tree 12 := .split 2 0x97817130 4 7 (-157610525625456) box28422_2_gram7 box28422_2_gram8
private theorem box28422_2_gram6_checked : box28422_2_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box28422_2_gram6_run box28422_2_gram6_left_eq box28422_2_gram6_right_eq box28422_2_gram7_checked box28422_2_gram8_checked

private def box28422_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram5_right.bind (run row28422Orientation.signs 2 0x97817120))).map Grid.toRows)
private def box28422_2_gram9_run0 : Option (Grid 12) := box28422_2_gram9_run0Rows.map Grid.ofRows
private theorem box28422_2_gram9_run0_eq : (box28422_2_gram5_right.bind (run row28422Orientation.signs 2 0x97817120)) = box28422_2_gram9_run0 := by decide +kernel

private theorem box28422_2_gram9_run : box28422_2_gram5_right.bind (run row28422Orientation.signs 2 0x97817120) = box28422_2_gram9_run0 :=
  box28422_2_gram9_run0_eq

private def box28422_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram9_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box28422_2_gram9_left : Option (Grid 12) := box28422_2_gram9_leftRows.map Grid.ofRows
private theorem box28422_2_gram9_left_eq : splitChild? row28422Orientation.signs box28422_2_gram9_run0 0 0 4 7 (-157610525625456) false = box28422_2_gram9_left := by decide +kernel

private def box28422_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram9_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box28422_2_gram9_right : Option (Grid 12) := box28422_2_gram9_rightRows.map Grid.ofRows
private theorem box28422_2_gram9_right_eq : splitChild? row28422Orientation.signs box28422_2_gram9_run0 0 0 4 7 (-157610525625456) true = box28422_2_gram9_right := by decide +kernel

private def box28422_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram9_left.bind (run row28422Orientation.signs 32 0x71b5718475a3b781537171907340b19898a784a7b1a5ba7597a47094718475a3a89384938193b781978174817190a940734098308130a197a097a09470947184a974807484939781987171909740))).map Grid.toRows)
private def box28422_2_gram10_run0 : Option (Grid 12) := box28422_2_gram10_run0Rows.map Grid.ofRows
private theorem box28422_2_gram10_run0_eq : (box28422_2_gram9_left.bind (run row28422Orientation.signs 32 0x71b5718475a3b781537171907340b19898a784a7b1a5ba7597a47094718475a3a89384938193b781978174817190a940734098308130a197a097a09470947184a974807484939781987171909740)) = box28422_2_gram10_run0 := by decide +kernel

private def box28422_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram10_run0.bind (run row28422Orientation.signs 7 0x71b5718475a3b781537171907340))).map Grid.toRows)
private def box28422_2_gram10_run32 : Option (Grid 12) := box28422_2_gram10_run32Rows.map Grid.ofRows
private theorem box28422_2_gram10_run32_eq : (box28422_2_gram10_run0.bind (run row28422Orientation.signs 7 0x71b5718475a3b781537171907340)) = box28422_2_gram10_run32 := by decide +kernel

private theorem box28422_2_gram10_run : box28422_2_gram9_left.bind (run row28422Orientation.signs 39 0x71b5718475a3b781537171907340b19898a784a7b1a5ba7597a47094718475a3a89384938193b781978174817190a940734098308130a197a097a09470947184a974807484939781987171909740) = box28422_2_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 7 0x71b5718475a3b781537171907340b19898a784a7b1a5ba7597a47094718475a3a89384938193b781978174817190a940734098308130a197a097a09470947184a974807484939781987171909740 box28422_2_gram10_run0_eq (box28422_2_gram10_run32_eq)

def box28422_2_gram10 : Tree 12 := .close 39 0x71b5718475a3b781537171907340b19898a784a7b1a5ba7597a47094718475a3a89384938193b781978174817190a940734098308130a197a097a09470947184a974807484939781987171909740
private theorem box28422_2_gram10_checked : box28422_2_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram10_run (by decide +kernel)

private def box28422_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram9_right.bind (run row28422Orientation.signs 32 0xa19495a3a940a09797817190a940a09771a4a1949781a940a09771a4a19497817190a940a097a940a097a940a087a893a940a087a89397817190a940a087a893a974978171909781719097a4))).map Grid.toRows)
private def box28422_2_gram11_run0 : Option (Grid 12) := box28422_2_gram11_run0Rows.map Grid.ofRows
private theorem box28422_2_gram11_run0_eq : (box28422_2_gram9_right.bind (run row28422Orientation.signs 32 0xa19495a3a940a09797817190a940a09771a4a1949781a940a09771a4a19497817190a940a097a940a097a940a087a893a940a087a89397817190a940a087a893a974978171909781719097a4)) = box28422_2_gram11_run0 := by decide +kernel

private def box28422_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram11_run0.bind (run row28422Orientation.signs 6 0xa19495a3a940a09797817190))).map Grid.toRows)
private def box28422_2_gram11_run32 : Option (Grid 12) := box28422_2_gram11_run32Rows.map Grid.ofRows
private theorem box28422_2_gram11_run32_eq : (box28422_2_gram11_run0.bind (run row28422Orientation.signs 6 0xa19495a3a940a09797817190)) = box28422_2_gram11_run32 := by decide +kernel

private theorem box28422_2_gram11_run : box28422_2_gram9_right.bind (run row28422Orientation.signs 38 0xa19495a3a940a09797817190a940a09771a4a1949781a940a09771a4a19497817190a940a097a940a097a940a087a893a940a087a89397817190a940a087a893a974978171909781719097a4) = box28422_2_gram11_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0xa19495a3a940a09797817190a940a09771a4a1949781a940a09771a4a19497817190a940a097a940a097a940a087a893a940a087a89397817190a940a087a893a974978171909781719097a4 box28422_2_gram11_run0_eq (box28422_2_gram11_run32_eq)

private def box28422_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram11_run32 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box28422_2_gram11_left : Option (Grid 12) := box28422_2_gram11_leftRows.map Grid.ofRows
private theorem box28422_2_gram11_left_eq : splitChild? row28422Orientation.signs box28422_2_gram11_run32 0 0 0 7 (181253358242383) false = box28422_2_gram11_left := by decide +kernel

private def box28422_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram11_run32 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box28422_2_gram11_right : Option (Grid 12) := box28422_2_gram11_rightRows.map Grid.ofRows
private theorem box28422_2_gram11_right_eq : splitChild? row28422Orientation.signs box28422_2_gram11_run32 0 0 0 7 (181253358242383) true = box28422_2_gram11_right := by decide +kernel

private def box28422_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram11_left.bind (run row28422Orientation.signs 24 0x98b1b981b971b1a5ba91ba51a190a097b1a5ba90a940a097b084b451b051a940a097b1a5a17454915091b48171909740))).map Grid.toRows)
private def box28422_2_gram12_run0 : Option (Grid 12) := box28422_2_gram12_run0Rows.map Grid.ofRows
private theorem box28422_2_gram12_run0_eq : (box28422_2_gram11_left.bind (run row28422Orientation.signs 24 0x98b1b981b971b1a5ba91ba51a190a097b1a5ba90a940a097b084b451b051a940a097b1a5a17454915091b48171909740)) = box28422_2_gram12_run0 := by decide +kernel

private theorem box28422_2_gram12_run : box28422_2_gram11_left.bind (run row28422Orientation.signs 24 0x98b1b981b971b1a5ba91ba51a190a097b1a5ba90a940a097b084b451b051a940a097b1a5a17454915091b48171909740) = box28422_2_gram12_run0 :=
  box28422_2_gram12_run0_eq

def box28422_2_gram12 : Tree 12 := .close 24 0x98b1b981b971b1a5ba91ba51a190a097b1a5ba90a940a097b084b451b051a940a097b1a5a17454915091b48171909740
private theorem box28422_2_gram12_checked : box28422_2_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram12_run (by decide +kernel)

private def box28422_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram11_right.bind (run row28422Orientation.signs 24 0xb051b1a554915091a190a940a08795a3a893a940a087a893a940a087a89397817190a940a087a8939781719097407320))).map Grid.toRows)
private def box28422_2_gram13_run0 : Option (Grid 12) := box28422_2_gram13_run0Rows.map Grid.ofRows
private theorem box28422_2_gram13_run0_eq : (box28422_2_gram11_right.bind (run row28422Orientation.signs 24 0xb051b1a554915091a190a940a08795a3a893a940a087a893a940a087a89397817190a940a087a8939781719097407320)) = box28422_2_gram13_run0 := by decide +kernel

private theorem box28422_2_gram13_run : box28422_2_gram11_right.bind (run row28422Orientation.signs 24 0xb051b1a554915091a190a940a08795a3a893a940a087a893a940a087a89397817190a940a087a8939781719097407320) = box28422_2_gram13_run0 :=
  box28422_2_gram13_run0_eq

private def box28422_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram13_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box28422_2_gram13_left : Option (Grid 12) := box28422_2_gram13_leftRows.map Grid.ofRows
private theorem box28422_2_gram13_left_eq : splitChild? row28422Orientation.signs box28422_2_gram13_run0 0 0 4 7 (-133967693008528) false = box28422_2_gram13_left := by decide +kernel

private def box28422_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram13_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box28422_2_gram13_right : Option (Grid 12) := box28422_2_gram13_rightRows.map Grid.ofRows
private theorem box28422_2_gram13_right_eq : splitChild? row28422Orientation.signs box28422_2_gram13_run0 0 0 4 7 (-133967693008528) true = box28422_2_gram13_right := by decide +kernel

private def box28422_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram13_left.bind (run row28422Orientation.signs 32 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087b1a57184a89384935491a0915091978198719571ba90a1907190a940a0877184b084807475a3a8938493a273217397819871b471b45175907190327097407340))).map Grid.toRows)
private def box28422_2_gram14_run0 : Option (Grid 12) := box28422_2_gram14_run0Rows.map Grid.ofRows
private theorem box28422_2_gram14_run0_eq : (box28422_2_gram13_left.bind (run row28422Orientation.signs 32 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087b1a57184a89384935491a0915091978198719571ba90a1907190a940a0877184b084807475a3a8938493a273217397819871b471b45175907190327097407340)) = box28422_2_gram14_run0 := by decide +kernel

private def box28422_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram14_run0.bind (run row28422Orientation.signs 32 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087))).map Grid.toRows)
private def box28422_2_gram14_run32 : Option (Grid 12) := box28422_2_gram14_run32Rows.map Grid.ofRows
private theorem box28422_2_gram14_run32_eq : (box28422_2_gram14_run0.bind (run row28422Orientation.signs 32 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087)) = box28422_2_gram14_run32 := by decide +kernel

private def box28422_2_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram14_run32.bind (run row28422Orientation.signs 1 0xb962))).map Grid.toRows)
private def box28422_2_gram14_run64 : Option (Grid 12) := box28422_2_gram14_run64Rows.map Grid.ofRows
private theorem box28422_2_gram14_run64_eq : (box28422_2_gram14_run32.bind (run row28422Orientation.signs 1 0xb962)) = box28422_2_gram14_run64 := by decide +kernel

private theorem box28422_2_gram14_run : box28422_2_gram13_left.bind (run row28422Orientation.signs 65 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087b1a57184a89384935491a0915091978198719571ba90a1907190a940a0877184b084807475a3a8938493a273217397819871b471b45175907190327097407340) = box28422_2_gram14_run64 :=
  run_from_eq row28422Orientation.signs 32 33 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087b1a57184a89384935491a0915091978198719571ba90a1907190a940a0877184b084807475a3a8938493a273217397819871b471b45175907190327097407340 box28422_2_gram14_run0_eq (run_from_eq row28422Orientation.signs 32 1 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087 box28422_2_gram14_run32_eq (box28422_2_gram14_run64_eq))

def box28422_2_gram14 : Tree 12 := .close 65 0xb962b981b281b296b975b175b983b781b3a5b1a571848193928392a0ba907190a940a087b084a8938493a09197819871b4718271b451b051a1907190a9402130a087b1a57184a89384935491a0915091978198719571ba90a1907190a940a0877184b084807475a3a8938493a273217397819871b471b45175907190327097407340
private theorem box28422_2_gram14_checked : box28422_2_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram14_run (by decide +kernel)

private def box28422_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram13_right.bind (run row28422Orientation.signs 27 0xb1a5ba90b084b451b1a5ba90b084b451b1a5b051ba90b08454915091b471b451b1a595a35491a940a07495a3a940a140a09771909740))).map Grid.toRows)
private def box28422_2_gram15_run0 : Option (Grid 12) := box28422_2_gram15_run0Rows.map Grid.ofRows
private theorem box28422_2_gram15_run0_eq : (box28422_2_gram13_right.bind (run row28422Orientation.signs 27 0xb1a5ba90b084b451b1a5ba90b084b451b1a5b051ba90b08454915091b471b451b1a595a35491a940a07495a3a940a140a09771909740)) = box28422_2_gram15_run0 := by decide +kernel

private theorem box28422_2_gram15_run : box28422_2_gram13_right.bind (run row28422Orientation.signs 27 0xb1a5ba90b084b451b1a5ba90b084b451b1a5b051ba90b08454915091b471b451b1a595a35491a940a07495a3a940a140a09771909740) = box28422_2_gram15_run0 :=
  box28422_2_gram15_run0_eq

private def box28422_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram15_run0 0 0 0 7 (193074774550847) false).map Grid.toRows)
private def box28422_2_gram15_left : Option (Grid 12) := box28422_2_gram15_leftRows.map Grid.ofRows
private theorem box28422_2_gram15_left_eq : splitChild? row28422Orientation.signs box28422_2_gram15_run0 0 0 0 7 (193074774550847) false = box28422_2_gram15_left := by decide +kernel

private def box28422_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram15_run0 0 0 0 7 (193074774550847) true).map Grid.toRows)
private def box28422_2_gram15_right : Option (Grid 12) := box28422_2_gram15_rightRows.map Grid.ofRows
private theorem box28422_2_gram15_right_eq : splitChild? row28422Orientation.signs box28422_2_gram15_run0 0 0 0 7 (193074774550847) true = box28422_2_gram15_right := by decide +kernel

private def box28422_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram15_left.bind (run row28422Orientation.signs 20 0xa1b5b1828271ba90a190a9402130a097b2969276b08421737692b971b45171909270327097407340))).map Grid.toRows)
private def box28422_2_gram16_run0 : Option (Grid 12) := box28422_2_gram16_run0Rows.map Grid.ofRows
private theorem box28422_2_gram16_run0_eq : (box28422_2_gram15_left.bind (run row28422Orientation.signs 20 0xa1b5b1828271ba90a190a9402130a097b2969276b08421737692b971b45171909270327097407340)) = box28422_2_gram16_run0 := by decide +kernel

private theorem box28422_2_gram16_run : box28422_2_gram15_left.bind (run row28422Orientation.signs 20 0xa1b5b1828271ba90a190a9402130a097b2969276b08421737692b971b45171909270327097407340) = box28422_2_gram16_run0 :=
  box28422_2_gram16_run0_eq

def box28422_2_gram16 : Tree 12 := .close 20 0xa1b5b1828271ba90a190a9402130a097b2969276b08421737692b971b45171909270327097407340
private theorem box28422_2_gram16_checked : box28422_2_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram16_run (by decide +kernel)

private def box28422_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram15_right.bind (run row28422Orientation.signs 32 0xb1a5b162ba91b2816197b1a561947642ba916490b1a5607282714231ba90a190a940713021306497a097b0848493217376929871b471b4517190927042703270974073407320))).map Grid.toRows)
private def box28422_2_gram17_run0 : Option (Grid 12) := box28422_2_gram17_run0Rows.map Grid.ofRows
private theorem box28422_2_gram17_run0_eq : (box28422_2_gram15_right.bind (run row28422Orientation.signs 32 0xb1a5b162ba91b2816197b1a561947642ba916490b1a5607282714231ba90a190a940713021306497a097b0848493217376929871b471b4517190927042703270974073407320)) = box28422_2_gram17_run0 := by decide +kernel

private def box28422_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram17_run0.bind (run row28422Orientation.signs 3 0xb1a5b162ba91))).map Grid.toRows)
private def box28422_2_gram17_run32 : Option (Grid 12) := box28422_2_gram17_run32Rows.map Grid.ofRows
private theorem box28422_2_gram17_run32_eq : (box28422_2_gram17_run0.bind (run row28422Orientation.signs 3 0xb1a5b162ba91)) = box28422_2_gram17_run32 := by decide +kernel

private theorem box28422_2_gram17_run : box28422_2_gram15_right.bind (run row28422Orientation.signs 35 0xb1a5b162ba91b2816197b1a561947642ba916490b1a5607282714231ba90a190a940713021306497a097b0848493217376929871b471b4517190927042703270974073407320) = box28422_2_gram17_run32 :=
  run_from_eq row28422Orientation.signs 32 3 0xb1a5b162ba91b2816197b1a561947642ba916490b1a5607282714231ba90a190a940713021306497a097b0848493217376929871b471b4517190927042703270974073407320 box28422_2_gram17_run0_eq (box28422_2_gram17_run32_eq)

def box28422_2_gram17 : Tree 12 := .close 35 0xb1a5b162ba91b2816197b1a561947642ba916490b1a5607282714231ba90a190a940713021306497a097b0848493217376929871b471b4517190927042703270974073407320
private theorem box28422_2_gram17_checked : box28422_2_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_2_gram17_run (by decide +kernel)

def box28422_2_gram15 : Tree 12 := .split 27 0xb1a5ba90b084b451b1a5ba90b084b451b1a5b051ba90b08454915091b471b451b1a595a35491a940a07495a3a940a140a09771909740 0 7 (193074774550847) box28422_2_gram16 box28422_2_gram17
private theorem box28422_2_gram15_checked : box28422_2_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_2_gram15_run box28422_2_gram15_left_eq box28422_2_gram15_right_eq box28422_2_gram16_checked box28422_2_gram17_checked

def box28422_2_gram13 : Tree 12 := .split 24 0xb051b1a554915091a190a940a08795a3a893a940a087a893a940a087a89397817190a940a087a8939781719097407320 4 7 (-133967693008528) box28422_2_gram14 box28422_2_gram15
private theorem box28422_2_gram13_checked : box28422_2_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_2_gram13_run box28422_2_gram13_left_eq box28422_2_gram13_right_eq box28422_2_gram14_checked box28422_2_gram15_checked

def box28422_2_gram11 : Tree 12 := .split 38 0xa19495a3a940a09797817190a940a09771a4a1949781a940a09771a4a19497817190a940a097a940a097a940a087a893a940a087a89397817190a940a087a893a974978171909781719097a4 0 7 (181253358242383) box28422_2_gram12 box28422_2_gram13
private theorem box28422_2_gram11_checked : box28422_2_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box28422_2_gram11_run box28422_2_gram11_left_eq box28422_2_gram11_right_eq box28422_2_gram12_checked box28422_2_gram13_checked

def box28422_2_gram9 : Tree 12 := .split 2 0x97817120 4 7 (-157610525625456) box28422_2_gram10 box28422_2_gram11
private theorem box28422_2_gram9_checked : box28422_2_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box28422_2_gram9_run box28422_2_gram9_left_eq box28422_2_gram9_right_eq box28422_2_gram10_checked box28422_2_gram11_checked

def box28422_2_gram5 : Tree 12 := .split 1 0x97a4 0 7 (157610525625455) box28422_2_gram6 box28422_2_gram9
private theorem box28422_2_gram5_checked : box28422_2_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box28422_2_gram5_run box28422_2_gram5_left_eq box28422_2_gram5_right_eq box28422_2_gram6_checked box28422_2_gram9_checked

private def box28422_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram4_right.bind (run row28422Orientation.signs 2 0x71207084))).map Grid.toRows)
private def box28422_2_gram18_run0 : Option (Grid 12) := box28422_2_gram18_run0Rows.map Grid.ofRows
private theorem box28422_2_gram18_run0_eq : (box28422_2_gram4_right.bind (run row28422Orientation.signs 2 0x71207084)) = box28422_2_gram18_run0 := by decide +kernel

private theorem box28422_2_gram18_run : box28422_2_gram4_right.bind (run row28422Orientation.signs 2 0x71207084) = box28422_2_gram18_run0 :=
  box28422_2_gram18_run0_eq

private def box28422_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram18_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box28422_2_gram18_left : Option (Grid 12) := box28422_2_gram18_leftRows.map Grid.ofRows
private theorem box28422_2_gram18_left_eq : splitChild? row28422Orientation.signs box28422_2_gram18_run0 0 0 4 7 (-63039195157743) false = box28422_2_gram18_left := by decide +kernel

private def box28422_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_2_gram18_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box28422_2_gram18_right : Option (Grid 12) := box28422_2_gram18_rightRows.map Grid.ofRows
private theorem box28422_2_gram18_right_eq : splitChild? row28422Orientation.signs box28422_2_gram18_run0 0 0 4 7 (-63039195157743) true = box28422_2_gram18_right := by decide +kernel

private def box28422_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram18_left.bind (run row28422Orientation.signs 32 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390a1909270a9409740a09795a3607270917190a9409740a097a094a97476927091978171909276718471a4a194a974769297409781719097a47184708497817140))).map Grid.toRows)
private def box28422_2_gram19_run0 : Option (Grid 12) := box28422_2_gram19_run0Rows.map Grid.ofRows
private theorem box28422_2_gram19_run0_eq : (box28422_2_gram18_left.bind (run row28422Orientation.signs 32 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390a1909270a9409740a09795a3607270917190a9409740a097a094a97476927091978171909276718471a4a194a974769297409781719097a47184708497817140)) = box28422_2_gram19_run0 := by decide +kernel

private def box28422_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram19_run0.bind (run row28422Orientation.signs 32 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390))).map Grid.toRows)
private def box28422_2_gram19_run32 : Option (Grid 12) := box28422_2_gram19_run32Rows.map Grid.ofRows
private theorem box28422_2_gram19_run32_eq : (box28422_2_gram19_run0.bind (run row28422Orientation.signs 32 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390)) = box28422_2_gram19_run32 := by decide +kernel

private def box28422_2_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram19_run32.bind (run row28422Orientation.signs 25 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084))).map Grid.toRows)
private def box28422_2_gram19_run64 : Option (Grid 12) := box28422_2_gram19_run64Rows.map Grid.ofRows
private theorem box28422_2_gram19_run64_eq : (box28422_2_gram19_run32.bind (run row28422Orientation.signs 25 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084)) = box28422_2_gram19_run64 := by decide +kernel

private theorem box28422_2_gram19_run : box28422_2_gram18_left.bind (run row28422Orientation.signs 89 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390a1909270a9409740a09795a3607270917190a9409740a097a094a97476927091978171909276718471a4a194a974769297409781719097a47184708497817140) = box28422_2_gram19_run64 :=
  run_from_eq row28422Orientation.signs 32 57 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390a1909270a9409740a09795a3607270917190a9409740a097a094a97476927091978171909276718471a4a194a974769297409781719097a47184708497817140 box28422_2_gram19_run0_eq (run_from_eq row28422Orientation.signs 32 25 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390 box28422_2_gram19_run32_eq (box28422_2_gram19_run64_eq))

def box28422_2_gram19 : Tree 12 := .close 89 0x50a9a09795b6b9a565a3a653ba91539150919781b971a940951050a995b6b1a565a3b971ba90a69063a9a097b1a5a694b084b451b0515041ba906490a1907190a940a097b08450a36493607254a19781b4819871b451b051a190a94063a9a697a097b1a576925491a0915091978198716390a1909270a9409740a09795a3607270917190a9409740a097a094a97476927091978171909276718471a4a194a974769297409781719097a47184708497817140
private theorem box28422_2_gram19_checked : box28422_2_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box28422_2_gram19_run (by decide +kernel)

private def box28422_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_2_gram18_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_2_gram20_run0 : Option (Grid 12) := box28422_2_gram20_run0Rows.map Grid.ofRows
private theorem box28422_2_gram20_run0_eq : (box28422_2_gram18_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_2_gram20_run0 := by decide +kernel

private theorem box28422_2_gram20_run : box28422_2_gram18_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_2_gram20_run0 :=
  box28422_2_gram20_run0_eq

def box28422_2_gram20 : Tree 12 := .close 2 0x70848074
private theorem box28422_2_gram20_checked : box28422_2_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box28422_2_gram20_run (by decide +kernel)

def box28422_2_gram18 : Tree 12 := .split 2 0x71207084 4 7 (-63039195157743) box28422_2_gram19 box28422_2_gram20
private theorem box28422_2_gram18_checked : box28422_2_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box28422_2_gram18_run box28422_2_gram18_left_eq box28422_2_gram18_right_eq box28422_2_gram19_checked box28422_2_gram20_checked

def box28422_2_gram4 : Tree 12 := .split 0 0x0 4 7 (-110324860391599) box28422_2_gram5 box28422_2_gram18
private theorem box28422_2_gram4_checked : box28422_2_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_2_gram4_run box28422_2_gram4_left_eq box28422_2_gram4_right_eq box28422_2_gram5_checked box28422_2_gram18_checked

def box28422_2_gram0 : Tree 12 := .split 6 0x2130854154a3a04390439531 0 7 (110324860391599) box28422_2_gram1 box28422_2_gram4
private theorem box28422_2_gram0_checked : box28422_2_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_2_start = true :=
  Tree.checkToFrom_split_eq box28422_2_gram0_run box28422_2_gram0_left_eq box28422_2_gram0_right_eq box28422_2_gram1_checked box28422_2_gram4_checked

def box28422_2 : CoherenceTree 12 := .box box28422_2_gram0

theorem box28422_2_checked : box28422_2.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box28422_2_gram0)
    box28422_2_start_eq box28422_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
