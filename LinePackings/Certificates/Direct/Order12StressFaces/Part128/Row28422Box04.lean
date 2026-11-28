module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28422_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box28422_4_start : Option (Grid 12) := box28422_4_startRows.map Grid.ofRows
private theorem box28422_4_start_eq : (some (angleStart row28422Pattern row28422Cuts (205265626766245, 205635062673177))) = box28422_4_start := by decide +kernel

private def box28422_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531))).map Grid.toRows)
private def box28422_4_gram0_run0 : Option (Grid 12) := box28422_4_gram0_run0Rows.map Grid.ofRows
private theorem box28422_4_gram0_run0_eq : (box28422_4_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531)) = box28422_4_gram0_run0 := by decide +kernel

private theorem box28422_4_gram0_run : box28422_4_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531) = box28422_4_gram0_run0 :=
  box28422_4_gram0_run0_eq

private def box28422_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
private def box28422_4_gram0_left : Option (Grid 12) := box28422_4_gram0_leftRows.map Grid.ofRows
private theorem box28422_4_gram0_left_eq : splitChild? row28422Orientation.signs box28422_4_gram0_run0 0 0 0 7 (111770001300543) false = box28422_4_gram0_left := by decide +kernel

private def box28422_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
private def box28422_4_gram0_right : Option (Grid 12) := box28422_4_gram0_rightRows.map Grid.ofRows
private theorem box28422_4_gram0_right_eq : splitChild? row28422Orientation.signs box28422_4_gram0_run0 0 0 0 7 (111770001300543) true = box28422_4_gram0_right := by decide +kernel

private def box28422_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120))).map Grid.toRows)
private def box28422_4_gram1_run0 : Option (Grid 12) := box28422_4_gram1_run0Rows.map Grid.ofRows
private theorem box28422_4_gram1_run0_eq : (box28422_4_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120)) = box28422_4_gram1_run0 := by decide +kernel

private theorem box28422_4_gram1_run : box28422_4_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120) = box28422_4_gram1_run0 :=
  box28422_4_gram1_run0_eq

private def box28422_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram1_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box28422_4_gram1_left : Option (Grid 12) := box28422_4_gram1_leftRows.map Grid.ofRows
private theorem box28422_4_gram1_left_eq : splitChild? row28422Orientation.signs box28422_4_gram1_run0 0 0 4 7 (-111770001300544) false = box28422_4_gram1_left := by decide +kernel

private def box28422_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram1_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box28422_4_gram1_right : Option (Grid 12) := box28422_4_gram1_rightRows.map Grid.ofRows
private theorem box28422_4_gram1_right_eq : splitChild? row28422Orientation.signs box28422_4_gram1_run0 0 0 4 7 (-111770001300544) true = box28422_4_gram1_right := by decide +kernel

private def box28422_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram1_left.bind (run row28422Orientation.signs 9 0x71a4a194a974973174907190a97097a49740))).map Grid.toRows)
private def box28422_4_gram2_run0 : Option (Grid 12) := box28422_4_gram2_run0Rows.map Grid.ofRows
private theorem box28422_4_gram2_run0_eq : (box28422_4_gram1_left.bind (run row28422Orientation.signs 9 0x71a4a194a974973174907190a97097a49740)) = box28422_4_gram2_run0 := by decide +kernel

private theorem box28422_4_gram2_run : box28422_4_gram1_left.bind (run row28422Orientation.signs 9 0x71a4a194a974973174907190a97097a49740) = box28422_4_gram2_run0 :=
  box28422_4_gram2_run0_eq

def box28422_4_gram2 : Tree 12 := .close 9 0x71a4a194a974973174907190a97097a49740
private theorem box28422_4_gram2_checked : box28422_4_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram2_run (by decide +kernel)

private def box28422_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram1_right.bind (run row28422Orientation.signs 31 0x9072928197a0a94082a77084a893a092a0728072a290a94082a7a287a893a072a29182912190a2879276a194a974a89376929270827097407084a9749740))).map Grid.toRows)
private def box28422_4_gram3_run0 : Option (Grid 12) := box28422_4_gram3_run0Rows.map Grid.ofRows
private theorem box28422_4_gram3_run0_eq : (box28422_4_gram1_right.bind (run row28422Orientation.signs 31 0x9072928197a0a94082a77084a893a092a0728072a290a94082a7a287a893a072a29182912190a2879276a194a974a89376929270827097407084a9749740)) = box28422_4_gram3_run0 := by decide +kernel

private theorem box28422_4_gram3_run : box28422_4_gram1_right.bind (run row28422Orientation.signs 31 0x9072928197a0a94082a77084a893a092a0728072a290a94082a7a287a893a072a29182912190a2879276a194a974a89376929270827097407084a9749740) = box28422_4_gram3_run0 :=
  box28422_4_gram3_run0_eq

def box28422_4_gram3 : Tree 12 := .close 31 0x9072928197a0a94082a77084a893a092a0728072a290a94082a7a287a893a072a29182912190a2879276a194a974a89376929270827097407084a9749740
private theorem box28422_4_gram3_checked : box28422_4_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box28422_4_gram3_run (by decide +kernel)

def box28422_4_gram1 : Tree 12 := .split 7 0x97817190a0729781713097207120 4 7 (-111770001300544) box28422_4_gram2 box28422_4_gram3
private theorem box28422_4_gram1_checked : box28422_4_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_4_gram1_run box28422_4_gram1_left_eq box28422_4_gram1_right_eq box28422_4_gram2_checked box28422_4_gram3_checked

private theorem box28422_4_gram4_run : box28422_4_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_4_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_4_gram0_right

private def box28422_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram0_right 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box28422_4_gram4_left : Option (Grid 12) := box28422_4_gram4_leftRows.map Grid.ofRows
private theorem box28422_4_gram4_left_eq : splitChild? row28422Orientation.signs box28422_4_gram0_right 0 0 4 7 (-111770001300544) false = box28422_4_gram4_left := by decide +kernel

private def box28422_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram0_right 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box28422_4_gram4_right : Option (Grid 12) := box28422_4_gram4_rightRows.map Grid.ofRows
private theorem box28422_4_gram4_right_eq : splitChild? row28422Orientation.signs box28422_4_gram0_right 0 0 4 7 (-111770001300544) true = box28422_4_gram4_right := by decide +kernel

private def box28422_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram4_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_4_gram5_run0 : Option (Grid 12) := box28422_4_gram5_run0Rows.map Grid.ofRows
private theorem box28422_4_gram5_run0_eq : (box28422_4_gram4_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_4_gram5_run0 := by decide +kernel

private theorem box28422_4_gram5_run : box28422_4_gram4_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_4_gram5_run0 :=
  box28422_4_gram5_run0_eq

private def box28422_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram5_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box28422_4_gram5_left : Option (Grid 12) := box28422_4_gram5_leftRows.map Grid.ofRows
private theorem box28422_4_gram5_left_eq : splitChild? row28422Orientation.signs box28422_4_gram5_run0 0 0 0 7 (158702531986860) false = box28422_4_gram5_left := by decide +kernel

private def box28422_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram5_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box28422_4_gram5_right : Option (Grid 12) := box28422_4_gram5_rightRows.map Grid.ofRows
private theorem box28422_4_gram5_right_eq : splitChild? row28422Orientation.signs box28422_4_gram5_run0 0 0 0 7 (158702531986860) true = box28422_4_gram5_right := by decide +kernel

private def box28422_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130))).map Grid.toRows)
private def box28422_4_gram6_run0 : Option (Grid 12) := box28422_4_gram6_run0Rows.map Grid.ofRows
private theorem box28422_4_gram6_run0_eq : (box28422_4_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130)) = box28422_4_gram6_run0 := by decide +kernel

private theorem box28422_4_gram6_run : box28422_4_gram5_left.bind (run row28422Orientation.signs 4 0x9781719097817130) = box28422_4_gram6_run0 :=
  box28422_4_gram6_run0_eq

private def box28422_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram6_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box28422_4_gram6_left : Option (Grid 12) := box28422_4_gram6_leftRows.map Grid.ofRows
private theorem box28422_4_gram6_left_eq : splitChild? row28422Orientation.signs box28422_4_gram6_run0 0 0 4 7 (-158702531986861) false = box28422_4_gram6_left := by decide +kernel

private def box28422_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram6_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box28422_4_gram6_right : Option (Grid 12) := box28422_4_gram6_rightRows.map Grid.ofRows
private theorem box28422_4_gram6_right_eq : splitChild? row28422Orientation.signs box28422_4_gram6_run0 0 0 4 7 (-158702531986861) true = box28422_4_gram6_right := by decide +kernel

private def box28422_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram6_left.bind (run row28422Orientation.signs 30 0xb1a5ba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a097a087a87597a4a97475a3978171907340))).map Grid.toRows)
private def box28422_4_gram7_run0 : Option (Grid 12) := box28422_4_gram7_run0Rows.map Grid.ofRows
private theorem box28422_4_gram7_run0_eq : (box28422_4_gram6_left.bind (run row28422Orientation.signs 30 0xb1a5ba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a097a087a87597a4a97475a3978171907340)) = box28422_4_gram7_run0 := by decide +kernel

private theorem box28422_4_gram7_run : box28422_4_gram6_left.bind (run row28422Orientation.signs 30 0xb1a5ba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a097a087a87597a4a97475a3978171907340) = box28422_4_gram7_run0 :=
  box28422_4_gram7_run0_eq

def box28422_4_gram7 : Tree 12 := .close 30 0xb1a5ba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391b781978197a0a1907190a940a097a087a87597a4a97475a3978171907340
private theorem box28422_4_gram7_checked : box28422_4_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram7_run (by decide +kernel)

private def box28422_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740))).map Grid.toRows)
private def box28422_4_gram8_run0 : Option (Grid 12) := box28422_4_gram8_run0Rows.map Grid.ofRows
private theorem box28422_4_gram8_run0_eq : (box28422_4_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740)) = box28422_4_gram8_run0 := by decide +kernel

private theorem box28422_4_gram8_run : box28422_4_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740) = box28422_4_gram8_run0 :=
  box28422_4_gram8_run0_eq

def box28422_4_gram8 : Tree 12 := .close 6 0x71a4a194a9747190a9709740
private theorem box28422_4_gram8_checked : box28422_4_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box28422_4_gram8_run (by decide +kernel)

def box28422_4_gram6 : Tree 12 := .split 4 0x9781719097817130 4 7 (-158702531986861) box28422_4_gram7 box28422_4_gram8
private theorem box28422_4_gram6_checked : box28422_4_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box28422_4_gram6_run box28422_4_gram6_left_eq box28422_4_gram6_right_eq box28422_4_gram7_checked box28422_4_gram8_checked

private theorem box28422_4_gram9_run : box28422_4_gram5_right.bind (run row28422Orientation.signs 0 0x0) = box28422_4_gram5_right :=
  run_from_zero row28422Orientation.signs 0 box28422_4_gram5_right

private def box28422_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram5_right 0 0 4 7 (-158464692791691) false).map Grid.toRows)
private def box28422_4_gram9_left : Option (Grid 12) := box28422_4_gram9_leftRows.map Grid.ofRows
private theorem box28422_4_gram9_left_eq : splitChild? row28422Orientation.signs box28422_4_gram5_right 0 0 4 7 (-158464692791691) false = box28422_4_gram9_left := by decide +kernel

private def box28422_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram5_right 0 0 4 7 (-158464692791691) true).map Grid.toRows)
private def box28422_4_gram9_right : Option (Grid 12) := box28422_4_gram9_rightRows.map Grid.ofRows
private theorem box28422_4_gram9_right_eq : splitChild? row28422Orientation.signs box28422_4_gram5_right 0 0 4 7 (-158464692791691) true = box28422_4_gram9_right := by decide +kernel

private def box28422_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram9_left.bind (run row28422Orientation.signs 25 0x71b575a3b7817340b198b1a5ba757094718475a38493b78197817481719098308130a19773947184a9748074978171909740))).map Grid.toRows)
private def box28422_4_gram10_run0 : Option (Grid 12) := box28422_4_gram10_run0Rows.map Grid.ofRows
private theorem box28422_4_gram10_run0_eq : (box28422_4_gram9_left.bind (run row28422Orientation.signs 25 0x71b575a3b7817340b198b1a5ba757094718475a38493b78197817481719098308130a19773947184a9748074978171909740)) = box28422_4_gram10_run0 := by decide +kernel

private theorem box28422_4_gram10_run : box28422_4_gram9_left.bind (run row28422Orientation.signs 25 0x71b575a3b7817340b198b1a5ba757094718475a38493b78197817481719098308130a19773947184a9748074978171909740) = box28422_4_gram10_run0 :=
  box28422_4_gram10_run0_eq

def box28422_4_gram10 : Tree 12 := .close 25 0x71b575a3b7817340b198b1a5ba757094718475a38493b78197817481719098308130a19773947184a9748074978171909740
private theorem box28422_4_gram10_checked : box28422_4_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram10_run (by decide +kernel)

private def box28422_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram9_right.bind (run row28422Orientation.signs 4 0xa0949781719097a4))).map Grid.toRows)
private def box28422_4_gram11_run0 : Option (Grid 12) := box28422_4_gram11_run0Rows.map Grid.ofRows
private theorem box28422_4_gram11_run0_eq : (box28422_4_gram9_right.bind (run row28422Orientation.signs 4 0xa0949781719097a4)) = box28422_4_gram11_run0 := by decide +kernel

private theorem box28422_4_gram11_run : box28422_4_gram9_right.bind (run row28422Orientation.signs 4 0xa0949781719097a4) = box28422_4_gram11_run0 :=
  box28422_4_gram11_run0_eq

private def box28422_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram11_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box28422_4_gram11_left : Option (Grid 12) := box28422_4_gram11_leftRows.map Grid.ofRows
private theorem box28422_4_gram11_left_eq : splitChild? row28422Orientation.signs box28422_4_gram11_run0 0 0 0 7 (182168797330018) false = box28422_4_gram11_left := by decide +kernel

private def box28422_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram11_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box28422_4_gram11_right : Option (Grid 12) := box28422_4_gram11_rightRows.map Grid.ofRows
private theorem box28422_4_gram11_right_eq : splitChild? row28422Orientation.signs box28422_4_gram11_run0 0 0 0 7 (182168797330018) true = box28422_4_gram11_right := by decide +kernel

private def box28422_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram11_left.bind (run row28422Orientation.signs 31 0x98b1b981b1a5b983ba91ba51b3a5b1a5ba91b1a5ba90a190a940a097b084b451b05150a354a1b481a190a940a097a940a097b1a5a190a940a097a9749740))).map Grid.toRows)
private def box28422_4_gram12_run0 : Option (Grid 12) := box28422_4_gram12_run0Rows.map Grid.ofRows
private theorem box28422_4_gram12_run0_eq : (box28422_4_gram11_left.bind (run row28422Orientation.signs 31 0x98b1b981b1a5b983ba91ba51b3a5b1a5ba91b1a5ba90a190a940a097b084b451b05150a354a1b481a190a940a097a940a097b1a5a190a940a097a9749740)) = box28422_4_gram12_run0 := by decide +kernel

private theorem box28422_4_gram12_run : box28422_4_gram11_left.bind (run row28422Orientation.signs 31 0x98b1b981b1a5b983ba91ba51b3a5b1a5ba91b1a5ba90a190a940a097b084b451b05150a354a1b481a190a940a097a940a097b1a5a190a940a097a9749740) = box28422_4_gram12_run0 :=
  box28422_4_gram12_run0_eq

def box28422_4_gram12 : Tree 12 := .close 31 0x98b1b981b1a5b983ba91ba51b3a5b1a5ba91b1a5ba90a190a940a097b084b451b05150a354a1b481a190a940a097a940a097b1a5a190a940a097a9749740
private theorem box28422_4_gram12_checked : box28422_4_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram12_run (by decide +kernel)

private def box28422_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram11_right.bind (run row28422Orientation.signs 18 0xa087a893a940a08795a3a893a9402130a097a97497817190827032709740734071307320))).map Grid.toRows)
private def box28422_4_gram13_run0 : Option (Grid 12) := box28422_4_gram13_run0Rows.map Grid.ofRows
private theorem box28422_4_gram13_run0_eq : (box28422_4_gram11_right.bind (run row28422Orientation.signs 18 0xa087a893a940a08795a3a893a9402130a097a97497817190827032709740734071307320)) = box28422_4_gram13_run0 := by decide +kernel

private theorem box28422_4_gram13_run : box28422_4_gram11_right.bind (run row28422Orientation.signs 18 0xa087a893a940a08795a3a893a9402130a097a97497817190827032709740734071307320) = box28422_4_gram13_run0 :=
  box28422_4_gram13_run0_eq

private def box28422_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram13_run0 0 0 4 7 (-135117347046118) false).map Grid.toRows)
private def box28422_4_gram13_left : Option (Grid 12) := box28422_4_gram13_leftRows.map Grid.ofRows
private theorem box28422_4_gram13_left_eq : splitChild? row28422Orientation.signs box28422_4_gram13_run0 0 0 4 7 (-135117347046118) false = box28422_4_gram13_left := by decide +kernel

private def box28422_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram13_run0 0 0 4 7 (-135117347046118) true).map Grid.toRows)
private def box28422_4_gram13_right : Option (Grid 12) := box28422_4_gram13_rightRows.map Grid.ofRows
private theorem box28422_4_gram13_right_eq : splitChild? row28422Orientation.signs box28422_4_gram13_run0 0 0 4 7 (-135117347046118) true = box28422_4_gram13_right := by decide +kernel

private def box28422_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram13_left.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a893849397832173769270325491957153719271a1907190a940974073402130321098a7a0877184807475a3a893849397839283217370329871759071903270a94097407340))).map Grid.toRows)
private def box28422_4_gram14_run0 : Option (Grid 12) := box28422_4_gram14_run0Rows.map Grid.ofRows
private theorem box28422_4_gram14_run0_eq : (box28422_4_gram13_left.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a893849397832173769270325491957153719271a1907190a940974073402130321098a7a0877184807475a3a893849397839283217370329871759071903270a94097407340)) = box28422_4_gram14_run0 := by decide +kernel

private def box28422_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram14_run0.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a89384939783))).map Grid.toRows)
private def box28422_4_gram14_run32 : Option (Grid 12) := box28422_4_gram14_run32Rows.map Grid.ofRows
private theorem box28422_4_gram14_run32_eq : (box28422_4_gram14_run0.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a89384939783)) = box28422_4_gram14_run32 := by decide +kernel

private def box28422_4_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram14_run32.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3))).map Grid.toRows)
private def box28422_4_gram14_run64 : Option (Grid 12) := box28422_4_gram14_run64Rows.map Grid.ofRows
private theorem box28422_4_gram14_run64_eq : (box28422_4_gram14_run32.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3)) = box28422_4_gram14_run64 := by decide +kernel

private def box28422_4_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram14_run64.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a893849381939783))).map Grid.toRows)
private def box28422_4_gram14_run96 : Option (Grid 12) := box28422_4_gram14_run96Rows.map Grid.ofRows
private theorem box28422_4_gram14_run96_eq : (box28422_4_gram14_run64.bind (run row28422Orientation.signs 32 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a893849381939783)) = box28422_4_gram14_run96 := by decide +kernel

private def box28422_4_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram14_run96.bind (run row28422Orientation.signs 7 0xb084b064b4938493809360b2b072))).map Grid.toRows)
private def box28422_4_gram14_run128 : Option (Grid 12) := box28422_4_gram14_run128Rows.map Grid.ofRows
private theorem box28422_4_gram14_run128_eq : (box28422_4_gram14_run96.bind (run row28422Orientation.signs 7 0xb084b064b4938493809360b2b072)) = box28422_4_gram14_run128 := by decide +kernel

private theorem box28422_4_gram14_run : box28422_4_gram13_left.bind (run row28422Orientation.signs 135 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a893849397832173769270325491957153719271a1907190a940974073402130321098a7a0877184807475a3a893849397839283217370329871759071903270a94097407340) = box28422_4_gram14_run128 :=
  run_from_eq row28422Orientation.signs 32 103 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a893849397832173769270325491957153719271a1907190a940974073402130321098a7a0877184807475a3a893849397839283217370329871759071903270a94097407340 box28422_4_gram14_run0_eq (run_from_eq row28422Orientation.signs 32 71 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a89384939783 box28422_4_gram14_run32_eq (run_from_eq row28422Orientation.signs 32 39 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3 box28422_4_gram14_run64_eq (run_from_eq row28422Orientation.signs 32 7 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a893849381939783 box28422_4_gram14_run96_eq (box28422_4_gram14_run128_eq))))

def box28422_4_gram14 : Tree 12 := .close 135 0xb084b064b4938493809360b2b072b962b732703298b1b391b091b981b781b481b2818271b45192a064907190a9409740734021303210b39898a76097a087b296b3a5b1a5b084a8938493819397839283a27382732173607276427032a091428192718271b4514231b9a0ba9064907190b940a9409740734021304210321064a998a7a087b1a5ba757184b08475a3a8938493819397832173607270325491a0919571b4715371b451b0515041a1907190a940974073402130321098a7a697a087b1a5ba75718475a3a893849397832173769270325491957153719271a1907190a940974073402130321098a7a0877184807475a3a893849397839283217370329871759071903270a94097407340
private theorem box28422_4_gram14_checked : box28422_4_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram14_run (by decide +kernel)

private def box28422_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram13_right.bind (run row28422Orientation.signs 7 0xb0515091a94075a495a342814270))).map Grid.toRows)
private def box28422_4_gram15_run0 : Option (Grid 12) := box28422_4_gram15_run0Rows.map Grid.ofRows
private theorem box28422_4_gram15_run0_eq : (box28422_4_gram13_right.bind (run row28422Orientation.signs 7 0xb0515091a94075a495a342814270)) = box28422_4_gram15_run0 := by decide +kernel

private theorem box28422_4_gram15_run : box28422_4_gram13_right.bind (run row28422Orientation.signs 7 0xb0515091a94075a495a342814270) = box28422_4_gram15_run0 :=
  box28422_4_gram15_run0_eq

private def box28422_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram15_run0 0 0 0 7 (193901930001597) false).map Grid.toRows)
private def box28422_4_gram15_left : Option (Grid 12) := box28422_4_gram15_leftRows.map Grid.ofRows
private theorem box28422_4_gram15_left_eq : splitChild? row28422Orientation.signs box28422_4_gram15_run0 0 0 0 7 (193901930001597) false = box28422_4_gram15_left := by decide +kernel

private def box28422_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram15_run0 0 0 0 7 (193901930001597) true).map Grid.toRows)
private def box28422_4_gram15_right : Option (Grid 12) := box28422_4_gram15_rightRows.map Grid.ofRows
private theorem box28422_4_gram15_right_eq : splitChild? row28422Orientation.signs box28422_4_gram15_run0 0 0 0 7 (193901930001597) true = box28422_4_gram15_right := by decide +kernel

private def box28422_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram15_left.bind (run row28422Orientation.signs 32 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91b971ba90a690a1906190a940a34063a9a697a097b1a560727642a091ba906390a190a940a3406497a0976097b0847692b432b471719092704270327097407340))).map Grid.toRows)
private def box28422_4_gram16_run0 : Option (Grid 12) := box28422_4_gram16_run0Rows.map Grid.ofRows
private theorem box28422_4_gram16_run0_eq : (box28422_4_gram15_left.bind (run row28422Orientation.signs 32 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91b971ba90a690a1906190a940a34063a9a697a097b1a560727642a091ba906390a190a940a3406497a0976097b0847692b432b471719092704270327097407340)) = box28422_4_gram16_run0 := by decide +kernel

private def box28422_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram16_run0.bind (run row28422Orientation.signs 15 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91))).map Grid.toRows)
private def box28422_4_gram16_run32 : Option (Grid 12) := box28422_4_gram16_run32Rows.map Grid.ofRows
private theorem box28422_4_gram16_run32_eq : (box28422_4_gram16_run0.bind (run row28422Orientation.signs 15 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91)) = box28422_4_gram16_run32 := by decide +kernel

private theorem box28422_4_gram16_run : box28422_4_gram15_left.bind (run row28422Orientation.signs 47 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91b971ba90a690a1906190a940a34063a9a697a097b1a560727642a091ba906390a190a940a3406497a0976097b0847692b432b471719092704270327097407340) = box28422_4_gram16_run32 :=
  run_from_eq row28422Orientation.signs 32 15 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91b971ba90a690a1906190a940a34063a9a697a097b1a560727642a091ba906390a190a940a3406497a0976097b0847692b432b471719092704270327097407340 box28422_4_gram16_run0_eq (box28422_4_gram16_run32_eq)

def box28422_4_gram16 : Tree 12 := .close 47 0x706276516051619075a960a950a96197a09795b6a6b565a360727632ba91b971ba90a690a1906190a940a34063a9a697a097b1a560727642a091ba906390a190a940a3406497a0976097b0847692b432b471719092704270327097407340
private theorem box28422_4_gram16_checked : box28422_4_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram16_run (by decide +kernel)

private def box28422_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram15_right.bind (run row28422Orientation.signs 32 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a8932173769260725491987195719731a19071909270a94071302130a087a07475a3a893928380737692987182719731759071909270427032709740734071307320))).map Grid.toRows)
private def box28422_4_gram17_run0 : Option (Grid 12) := box28422_4_gram17_run0Rows.map Grid.ofRows
private theorem box28422_4_gram17_run0_eq : (box28422_4_gram15_right.bind (run row28422Orientation.signs 32 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a8932173769260725491987195719731a19071909270a94071302130a087a07475a3a893928380737692987182719731759071909270427032709740734071307320)) = box28422_4_gram17_run0 := by decide +kernel

private def box28422_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram17_run0.bind (run row28422Orientation.signs 32 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a893))).map Grid.toRows)
private def box28422_4_gram17_run32 : Option (Grid 12) := box28422_4_gram17_run32Rows.map Grid.ofRows
private theorem box28422_4_gram17_run32_eq : (box28422_4_gram17_run0.bind (run row28422Orientation.signs 32 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a893)) = box28422_4_gram17_run32 := by decide +kernel

private def box28422_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram17_run32.bind (run row28422Orientation.signs 32 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b0619731))).map Grid.toRows)
private def box28422_4_gram17_run64 : Option (Grid 12) := box28422_4_gram17_run64Rows.map Grid.ofRows
private theorem box28422_4_gram17_run64_eq : (box28422_4_gram17_run32.bind (run row28422Orientation.signs 32 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b0619731)) = box28422_4_gram17_run64 := by decide +kernel

private def box28422_4_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram17_run64.bind (run row28422Orientation.signs 22 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490))).map Grid.toRows)
private def box28422_4_gram17_run96 : Option (Grid 12) := box28422_4_gram17_run96Rows.map Grid.ofRows
private theorem box28422_4_gram17_run96_eq : (box28422_4_gram17_run64.bind (run row28422Orientation.signs 22 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490)) = box28422_4_gram17_run96 := by decide +kernel

private theorem box28422_4_gram17_run : box28422_4_gram15_right.bind (run row28422Orientation.signs 118 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a8932173769260725491987195719731a19071909270a94071302130a087a07475a3a893928380737692987182719731759071909270427032709740734071307320) = box28422_4_gram17_run96 :=
  run_from_eq row28422Orientation.signs 32 86 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a8932173769260725491987195719731a19071909270a94071302130a087a07475a3a893928380737692987182719731759071909270427032709740734071307320 box28422_4_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 54 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a893 box28422_4_gram17_run32_eq (run_from_eq row28422Orientation.signs 32 22 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b0619731 box28422_4_gram17_run64_eq (box28422_4_gram17_run96_eq)))

def box28422_4_gram17 : Tree 12 := .close 118 0xa1b5b162b281ba90a190b9406197a087b296b1a5a893b462b0627632ba91b0916371b061b4514231b9a06490a190a94061976097a087b296b1a5a893928321736072b0627632637192718271b061b9a0ba907190a94061976097a087a8936072b062763254916371b061973161976097b1a5607276326371ba907190a9406197a087b084a8938493764298719571b471b451b05150419731423164907190a940612064976097a087b1a5a8932173769260725491987195719731a19071909270a94071302130a087a07475a3a893928380737692987182719731759071909270427032709740734071307320
private theorem box28422_4_gram17_checked : box28422_4_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_4_gram17_run (by decide +kernel)

def box28422_4_gram15 : Tree 12 := .split 7 0xb0515091a94075a495a342814270 0 7 (193901930001597) box28422_4_gram16 box28422_4_gram17
private theorem box28422_4_gram15_checked : box28422_4_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram15_run box28422_4_gram15_left_eq box28422_4_gram15_right_eq box28422_4_gram16_checked box28422_4_gram17_checked

def box28422_4_gram13 : Tree 12 := .split 18 0xa087a893a940a08795a3a893a9402130a097a97497817190827032709740734071307320 4 7 (-135117347046118) box28422_4_gram14 box28422_4_gram15
private theorem box28422_4_gram13_checked : box28422_4_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram13_run box28422_4_gram13_left_eq box28422_4_gram13_right_eq box28422_4_gram14_checked box28422_4_gram15_checked

def box28422_4_gram11 : Tree 12 := .split 4 0xa0949781719097a4 0 7 (182168797330018) box28422_4_gram12 box28422_4_gram13
private theorem box28422_4_gram11_checked : box28422_4_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram11_run box28422_4_gram11_left_eq box28422_4_gram11_right_eq box28422_4_gram12_checked box28422_4_gram13_checked

def box28422_4_gram9 : Tree 12 := .split 0 0x0 4 7 (-158464692791691) box28422_4_gram10 box28422_4_gram11
private theorem box28422_4_gram9_checked : box28422_4_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram9_run box28422_4_gram9_left_eq box28422_4_gram9_right_eq box28422_4_gram10_checked box28422_4_gram11_checked

def box28422_4_gram5 : Tree 12 := .split 1 0x97a4 0 7 (158702531986860) box28422_4_gram6 box28422_4_gram9
private theorem box28422_4_gram5_checked : box28422_4_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box28422_4_gram5_run box28422_4_gram5_left_eq box28422_4_gram5_right_eq box28422_4_gram6_checked box28422_4_gram9_checked

private def box28422_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram4_right.bind (run row28422Orientation.signs 1 0x7084))).map Grid.toRows)
private def box28422_4_gram18_run0 : Option (Grid 12) := box28422_4_gram18_run0Rows.map Grid.ofRows
private theorem box28422_4_gram18_run0_eq : (box28422_4_gram4_right.bind (run row28422Orientation.signs 1 0x7084)) = box28422_4_gram18_run0 := by decide +kernel

private theorem box28422_4_gram18_run : box28422_4_gram4_right.bind (run row28422Orientation.signs 1 0x7084) = box28422_4_gram18_run0 :=
  box28422_4_gram18_run0_eq

private def box28422_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram18_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box28422_4_gram18_left : Option (Grid 12) := box28422_4_gram18_leftRows.map Grid.ofRows
private theorem box28422_4_gram18_left_eq : splitChild? row28422Orientation.signs box28422_4_gram18_run0 0 0 4 7 (-64837470614227) false = box28422_4_gram18_left := by decide +kernel

private def box28422_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram18_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box28422_4_gram18_right : Option (Grid 12) := box28422_4_gram18_rightRows.map Grid.ofRows
private theorem box28422_4_gram18_right_eq : splitChild? row28422Orientation.signs box28422_4_gram18_run0 0 0 4 7 (-64837470614227) true = box28422_4_gram18_right := by decide +kernel

private def box28422_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram18_left.bind (run row28422Orientation.signs 6 0x978171907184978197407140))).map Grid.toRows)
private def box28422_4_gram19_run0 : Option (Grid 12) := box28422_4_gram19_run0Rows.map Grid.ofRows
private theorem box28422_4_gram19_run0_eq : (box28422_4_gram18_left.bind (run row28422Orientation.signs 6 0x978171907184978197407140)) = box28422_4_gram19_run0 := by decide +kernel

private theorem box28422_4_gram19_run : box28422_4_gram18_left.bind (run row28422Orientation.signs 6 0x978171907184978197407140) = box28422_4_gram19_run0 :=
  box28422_4_gram19_run0_eq

private def box28422_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram19_run0 0 0 0 7 (162786208039456) false).map Grid.toRows)
private def box28422_4_gram19_left : Option (Grid 12) := box28422_4_gram19_leftRows.map Grid.ofRows
private theorem box28422_4_gram19_left_eq : splitChild? row28422Orientation.signs box28422_4_gram19_run0 0 0 0 7 (162786208039456) false = box28422_4_gram19_left := by decide +kernel

private def box28422_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram19_run0 0 0 0 7 (162786208039456) true).map Grid.toRows)
private def box28422_4_gram19_right : Option (Grid 12) := box28422_4_gram19_rightRows.map Grid.ofRows
private theorem box28422_4_gram19_right_eq : splitChild? row28422Orientation.signs box28422_4_gram19_run0 0 0 0 7 (162786208039456) true = box28422_4_gram19_right := by decide +kernel

private def box28422_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram19_left.bind (run row28422Orientation.signs 22 0x874174a07190a0977184708481748493a09197819871a1907190a940a09771a4a194a094a974978171909740))).map Grid.toRows)
private def box28422_4_gram20_run0 : Option (Grid 12) := box28422_4_gram20_run0Rows.map Grid.ofRows
private theorem box28422_4_gram20_run0_eq : (box28422_4_gram19_left.bind (run row28422Orientation.signs 22 0x874174a07190a0977184708481748493a09197819871a1907190a940a09771a4a194a094a974978171909740)) = box28422_4_gram20_run0 := by decide +kernel

private theorem box28422_4_gram20_run : box28422_4_gram19_left.bind (run row28422Orientation.signs 22 0x874174a07190a0977184708481748493a09197819871a1907190a940a09771a4a194a094a974978171909740) = box28422_4_gram20_run0 :=
  box28422_4_gram20_run0_eq

def box28422_4_gram20 : Tree 12 := .close 22 0x874174a07190a0977184708481748493a09197819871a1907190a940a09771a4a194a094a974978171909740
private theorem box28422_4_gram20_checked : box28422_4_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram20_run (by decide +kernel)

private def box28422_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram19_right.bind (run row28422Orientation.signs 32 0xa097549195a350a3a940a097b1a5a091b4816390a190a940a097b1a5a940a140a0979781a1907190a940a09797817190a940a097a0947184a974978171909740))).map Grid.toRows)
private def box28422_4_gram21_run0 : Option (Grid 12) := box28422_4_gram21_run0Rows.map Grid.ofRows
private theorem box28422_4_gram21_run0_eq : (box28422_4_gram19_right.bind (run row28422Orientation.signs 32 0xa097549195a350a3a940a097b1a5a091b4816390a190a940a097b1a5a940a140a0979781a1907190a940a09797817190a940a097a0947184a974978171909740)) = box28422_4_gram21_run0 := by decide +kernel

private theorem box28422_4_gram21_run : box28422_4_gram19_right.bind (run row28422Orientation.signs 32 0xa097549195a350a3a940a097b1a5a091b4816390a190a940a097b1a5a940a140a0979781a1907190a940a09797817190a940a097a0947184a974978171909740) = box28422_4_gram21_run0 :=
  box28422_4_gram21_run0_eq

private def box28422_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram21_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box28422_4_gram21_left : Option (Grid 12) := box28422_4_gram21_leftRows.map Grid.ofRows
private theorem box28422_4_gram21_left_eq : splitChild? row28422Orientation.signs box28422_4_gram21_run0 0 0 4 7 (-88303735957386) false = box28422_4_gram21_left := by decide +kernel

private def box28422_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_4_gram21_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box28422_4_gram21_right : Option (Grid 12) := box28422_4_gram21_rightRows.map Grid.ofRows
private theorem box28422_4_gram21_right_eq : splitChild? row28422Orientation.signs box28422_4_gram21_run0 0 0 4 7 (-88303735957386) true = box28422_4_gram21_right := by decide +kernel

private def box28422_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram21_left.bind (run row28422Orientation.signs 32 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5b084649376926072b481b451b0515041ba90a94063a9a697a0979276b1a5769254a1a091ba90a19071909270a94097a471a4b084a074a091b451b051a190a940))).map Grid.toRows)
private def box28422_4_gram22_run0 : Option (Grid 12) := box28422_4_gram22_run0Rows.map Grid.ofRows
private theorem box28422_4_gram22_run0_eq : (box28422_4_gram21_left.bind (run row28422Orientation.signs 32 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5b084649376926072b481b451b0515041ba90a94063a9a697a0979276b1a5769254a1a091ba90a19071909270a94097a471a4b084a074a091b451b051a190a940)) = box28422_4_gram22_run0 := by decide +kernel

private def box28422_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram22_run0.bind (run row28422Orientation.signs 32 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5))).map Grid.toRows)
private def box28422_4_gram22_run32 : Option (Grid 12) := box28422_4_gram22_run32Rows.map Grid.ofRows
private theorem box28422_4_gram22_run32_eq : (box28422_4_gram22_run0.bind (run row28422Orientation.signs 32 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5)) = box28422_4_gram22_run32 := by decide +kernel

private def box28422_4_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram22_run32.bind (run row28422Orientation.signs 8 0x50a9a09795b665a3a65397b153915091))).map Grid.toRows)
private def box28422_4_gram22_run64 : Option (Grid 12) := box28422_4_gram22_run64Rows.map Grid.ofRows
private theorem box28422_4_gram22_run64_eq : (box28422_4_gram22_run32.bind (run row28422Orientation.signs 8 0x50a9a09795b665a3a65397b153915091)) = box28422_4_gram22_run64 := by decide +kernel

private theorem box28422_4_gram22_run : box28422_4_gram21_left.bind (run row28422Orientation.signs 72 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5b084649376926072b481b451b0515041ba90a94063a9a697a0979276b1a5769254a1a091ba90a19071909270a94097a471a4b084a074a091b451b051a190a940) = box28422_4_gram22_run64 :=
  run_from_eq row28422Orientation.signs 32 40 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5b084649376926072b481b451b0515041ba90a94063a9a697a0979276b1a5769254a1a091ba90a19071909270a94097a471a4b084a074a091b451b051a190a940 box28422_4_gram22_run0_eq (run_from_eq row28422Orientation.signs 32 8 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5 box28422_4_gram22_run32_eq (box28422_4_gram22_run64_eq))

def box28422_4_gram22 : Tree 12 := .close 72 0x50a9a09795b665a3a65397b153915091b981b781b971a690a940951063a950a9a09795b6a6b5b1a565a3ba91b971ba90a690a190a94063a9a097b1a5a694b0846072b451ba906490a940a697a097b1a5b084649376926072b481b451b0515041ba90a94063a9a697a0979276b1a5769254a1a091ba90a19071909270a94097a471a4b084a074a091b451b051a190a940
private theorem box28422_4_gram22_checked : box28422_4_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box28422_4_gram22_run (by decide +kernel)

private def box28422_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram21_right.bind (run row28422Orientation.signs 17 0x80747092976292819871827197212190927081309276718470848074769292709740))).map Grid.toRows)
private def box28422_4_gram23_run0 : Option (Grid 12) := box28422_4_gram23_run0Rows.map Grid.ofRows
private theorem box28422_4_gram23_run0_eq : (box28422_4_gram21_right.bind (run row28422Orientation.signs 17 0x80747092976292819871827197212190927081309276718470848074769292709740)) = box28422_4_gram23_run0 := by decide +kernel

private theorem box28422_4_gram23_run : box28422_4_gram21_right.bind (run row28422Orientation.signs 17 0x80747092976292819871827197212190927081309276718470848074769292709740) = box28422_4_gram23_run0 :=
  box28422_4_gram23_run0_eq

def box28422_4_gram23 : Tree 12 := .close 17 0x80747092976292819871827197212190927081309276718470848074769292709740
private theorem box28422_4_gram23_checked : box28422_4_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box28422_4_gram23_run (by decide +kernel)

def box28422_4_gram21 : Tree 12 := .split 32 0xa097549195a350a3a940a097b1a5a091b4816390a190a940a097b1a5a940a140a0979781a1907190a940a09797817190a940a097a0947184a974978171909740 4 7 (-88303735957386) box28422_4_gram22 box28422_4_gram23
private theorem box28422_4_gram21_checked : box28422_4_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram21_run box28422_4_gram21_left_eq box28422_4_gram21_right_eq box28422_4_gram22_checked box28422_4_gram23_checked

def box28422_4_gram19 : Tree 12 := .split 6 0x978171907184978197407140 0 7 (162786208039456) box28422_4_gram20 box28422_4_gram21
private theorem box28422_4_gram19_checked : box28422_4_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box28422_4_gram19_run box28422_4_gram19_left_eq box28422_4_gram19_right_eq box28422_4_gram20_checked box28422_4_gram21_checked

private def box28422_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_4_gram18_right.bind (run row28422Orientation.signs 2 0x40878074))).map Grid.toRows)
private def box28422_4_gram24_run0 : Option (Grid 12) := box28422_4_gram24_run0Rows.map Grid.ofRows
private theorem box28422_4_gram24_run0_eq : (box28422_4_gram18_right.bind (run row28422Orientation.signs 2 0x40878074)) = box28422_4_gram24_run0 := by decide +kernel

private theorem box28422_4_gram24_run : box28422_4_gram18_right.bind (run row28422Orientation.signs 2 0x40878074) = box28422_4_gram24_run0 :=
  box28422_4_gram24_run0_eq

def box28422_4_gram24 : Tree 12 := .close 2 0x40878074
private theorem box28422_4_gram24_checked : box28422_4_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box28422_4_gram24_run (by decide +kernel)

def box28422_4_gram18 : Tree 12 := .split 1 0x7084 4 7 (-64837470614227) box28422_4_gram19 box28422_4_gram24
private theorem box28422_4_gram18_checked : box28422_4_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram18_run box28422_4_gram18_left_eq box28422_4_gram18_right_eq box28422_4_gram19_checked box28422_4_gram24_checked

def box28422_4_gram4 : Tree 12 := .split 0 0x0 4 7 (-111770001300544) box28422_4_gram5 box28422_4_gram18
private theorem box28422_4_gram4_checked : box28422_4_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_4_gram4_run box28422_4_gram4_left_eq box28422_4_gram4_right_eq box28422_4_gram5_checked box28422_4_gram18_checked

def box28422_4_gram0 : Tree 12 := .split 6 0x2130854154a3a04390439531 0 7 (111770001300543) box28422_4_gram1 box28422_4_gram4
private theorem box28422_4_gram0_checked : box28422_4_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_4_start = true :=
  Tree.checkToFrom_split_eq box28422_4_gram0_run box28422_4_gram0_left_eq box28422_4_gram0_right_eq box28422_4_gram1_checked box28422_4_gram4_checked

def box28422_4 : CoherenceTree 12 := .box box28422_4_gram0

theorem box28422_4_checked : box28422_4.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box28422_4_gram0)
    box28422_4_start_eq box28422_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
