module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.Bounds

/-! # Gram checks for row 17606 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram0_left.bind (run row17606Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17606_8_gram1_run0 : Option (Grid 12) := box17606_8_gram1_run0Rows.map Grid.ofRows
private theorem box17606_8_gram1_run0_eq : (box17606_8_gram0_left.bind (run row17606Orientation.signs 1 0x7052)) = box17606_8_gram1_run0 := by decide +kernel

private theorem box17606_8_gram1_run : box17606_8_gram0_left.bind (run row17606Orientation.signs 1 0x7052) = box17606_8_gram1_run0 :=
  box17606_8_gram1_run0_eq

private def box17606_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram1_run0 0 0 1 5 (116833522949415) false).map Grid.toRows)
private def box17606_8_gram1_left : Option (Grid 12) := box17606_8_gram1_leftRows.map Grid.ofRows
private theorem box17606_8_gram1_left_eq : splitChild? row17606Orientation.signs box17606_8_gram1_run0 0 0 1 5 (116833522949415) false = box17606_8_gram1_left := by decide +kernel

private def box17606_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram1_run0 0 0 1 5 (116833522949415) true).map Grid.toRows)
private def box17606_8_gram1_right : Option (Grid 12) := box17606_8_gram1_rightRows.map Grid.ofRows
private theorem box17606_8_gram1_right_eq : splitChild? row17606Orientation.signs box17606_8_gram1_run0 0 0 1 5 (116833522949415) true = box17606_8_gram1_right := by decide +kernel

private theorem box17606_8_gram2_run : box17606_8_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_8_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_8_gram1_left

private def box17606_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram1_left 0 0 0 5 (71693881273668) false).map Grid.toRows)
private def box17606_8_gram2_left : Option (Grid 12) := box17606_8_gram2_leftRows.map Grid.ofRows
private theorem box17606_8_gram2_left_eq : splitChild? row17606Orientation.signs box17606_8_gram1_left 0 0 0 5 (71693881273668) false = box17606_8_gram2_left := by decide +kernel

private def box17606_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram1_left 0 0 0 5 (71693881273668) true).map Grid.toRows)
private def box17606_8_gram2_right : Option (Grid 12) := box17606_8_gram2_rightRows.map Grid.ofRows
private theorem box17606_8_gram2_right_eq : splitChild? row17606Orientation.signs box17606_8_gram1_left 0 0 0 5 (71693881273668) true = box17606_8_gram2_right := by decide +kernel

private def box17606_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram2_left.bind (run row17606Orientation.signs 13 0x9085985385b185215120531082b1213032102130321095602150))).map Grid.toRows)
private def box17606_8_gram3_run0 : Option (Grid 12) := box17606_8_gram3_run0Rows.map Grid.ofRows
private theorem box17606_8_gram3_run0_eq : (box17606_8_gram2_left.bind (run row17606Orientation.signs 13 0x9085985385b185215120531082b1213032102130321095602150)) = box17606_8_gram3_run0 := by decide +kernel

private theorem box17606_8_gram3_run : box17606_8_gram2_left.bind (run row17606Orientation.signs 13 0x9085985385b185215120531082b1213032102130321095602150) = box17606_8_gram3_run0 :=
  box17606_8_gram3_run0_eq

def box17606_8_gram3 : Tree 12 := .close 13 0x9085985385b185215120531082b1213032102130321095602150
private theorem box17606_8_gram3_checked : box17606_8_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram3_run (by decide +kernel)

private def box17606_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram2_right.bind (run row17606Orientation.signs 2 0x40316052))).map Grid.toRows)
private def box17606_8_gram4_run0 : Option (Grid 12) := box17606_8_gram4_run0Rows.map Grid.ofRows
private theorem box17606_8_gram4_run0_eq : (box17606_8_gram2_right.bind (run row17606Orientation.signs 2 0x40316052)) = box17606_8_gram4_run0 := by decide +kernel

private theorem box17606_8_gram4_run : box17606_8_gram2_right.bind (run row17606Orientation.signs 2 0x40316052) = box17606_8_gram4_run0 :=
  box17606_8_gram4_run0_eq

private def box17606_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram4_run0 0 0 1 5 (71693881273668) false).map Grid.toRows)
private def box17606_8_gram4_left : Option (Grid 12) := box17606_8_gram4_leftRows.map Grid.ofRows
private theorem box17606_8_gram4_left_eq : splitChild? row17606Orientation.signs box17606_8_gram4_run0 0 0 1 5 (71693881273668) false = box17606_8_gram4_left := by decide +kernel

private def box17606_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram4_run0 0 0 1 5 (71693881273668) true).map Grid.toRows)
private def box17606_8_gram4_right : Option (Grid 12) := box17606_8_gram4_rightRows.map Grid.ofRows
private theorem box17606_8_gram4_right_eq : splitChild? row17606Orientation.signs box17606_8_gram4_run0 0 0 1 5 (71693881273668) true = box17606_8_gram4_right := by decide +kernel

private def box17606_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram4_left.bind (run row17606Orientation.signs 20 0x95819871985197519560954091a4958340319460431071a5a1857185a875715485b1405171505310))).map Grid.toRows)
private def box17606_8_gram5_run0 : Option (Grid 12) := box17606_8_gram5_run0Rows.map Grid.ofRows
private theorem box17606_8_gram5_run0_eq : (box17606_8_gram4_left.bind (run row17606Orientation.signs 20 0x95819871985197519560954091a4958340319460431071a5a1857185a875715485b1405171505310)) = box17606_8_gram5_run0 := by decide +kernel

private theorem box17606_8_gram5_run : box17606_8_gram4_left.bind (run row17606Orientation.signs 20 0x95819871985197519560954091a4958340319460431071a5a1857185a875715485b1405171505310) = box17606_8_gram5_run0 :=
  box17606_8_gram5_run0_eq

def box17606_8_gram5 : Tree 12 := .close 20 0x95819871985197519560954091a4958340319460431071a5a1857185a875715485b1405171505310
private theorem box17606_8_gram5_checked : box17606_8_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram5_run (by decide +kernel)

private def box17606_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram4_right.bind (run row17606Orientation.signs 16 0x85909560985050989085985385b195609564857282b19460b154405121505310))).map Grid.toRows)
private def box17606_8_gram6_run0 : Option (Grid 12) := box17606_8_gram6_run0Rows.map Grid.ofRows
private theorem box17606_8_gram6_run0_eq : (box17606_8_gram4_right.bind (run row17606Orientation.signs 16 0x85909560985050989085985385b195609564857282b19460b154405121505310)) = box17606_8_gram6_run0 := by decide +kernel

private theorem box17606_8_gram6_run : box17606_8_gram4_right.bind (run row17606Orientation.signs 16 0x85909560985050989085985385b195609564857282b19460b154405121505310) = box17606_8_gram6_run0 :=
  box17606_8_gram6_run0_eq

def box17606_8_gram6 : Tree 12 := .close 16 0x85909560985050989085985385b195609564857282b19460b154405121505310
private theorem box17606_8_gram6_checked : box17606_8_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram6_run (by decide +kernel)

def box17606_8_gram4 : Tree 12 := .split 2 0x40316052 1 5 (71693881273668) box17606_8_gram5 box17606_8_gram6
private theorem box17606_8_gram4_checked : box17606_8_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram4_run box17606_8_gram4_left_eq box17606_8_gram4_right_eq box17606_8_gram5_checked box17606_8_gram6_checked

def box17606_8_gram2 : Tree 12 := .split 0 0x0 0 5 (71693881273668) box17606_8_gram3 box17606_8_gram4
private theorem box17606_8_gram2_checked : box17606_8_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram2_run box17606_8_gram2_left_eq box17606_8_gram2_right_eq box17606_8_gram3_checked box17606_8_gram4_checked

private def box17606_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram1_right.bind (run row17606Orientation.signs 25 0x50212150213051203210b154b054502121502130512032105021215021305120321050212130512032102130321040512150))).map Grid.toRows)
private def box17606_8_gram7_run0 : Option (Grid 12) := box17606_8_gram7_run0Rows.map Grid.ofRows
private theorem box17606_8_gram7_run0_eq : (box17606_8_gram1_right.bind (run row17606Orientation.signs 25 0x50212150213051203210b154b054502121502130512032105021215021305120321050212130512032102130321040512150)) = box17606_8_gram7_run0 := by decide +kernel

private theorem box17606_8_gram7_run : box17606_8_gram1_right.bind (run row17606Orientation.signs 25 0x50212150213051203210b154b054502121502130512032105021215021305120321050212130512032102130321040512150) = box17606_8_gram7_run0 :=
  box17606_8_gram7_run0_eq

private def box17606_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram7_run0 0 0 0 5 (80083539370137) false).map Grid.toRows)
private def box17606_8_gram7_left : Option (Grid 12) := box17606_8_gram7_leftRows.map Grid.ofRows
private theorem box17606_8_gram7_left_eq : splitChild? row17606Orientation.signs box17606_8_gram7_run0 0 0 0 5 (80083539370137) false = box17606_8_gram7_left := by decide +kernel

private def box17606_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram7_run0 0 0 0 5 (80083539370137) true).map Grid.toRows)
private def box17606_8_gram7_right : Option (Grid 12) := box17606_8_gram7_rightRows.map Grid.ofRows
private theorem box17606_8_gram7_right_eq : splitChild? row17606Orientation.signs box17606_8_gram7_run0 0 0 0 5 (80083539370137) true = box17606_8_gram7_right := by decide +kernel

private def box17606_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram7_left.bind (run row17606Orientation.signs 13 0xb0838072b34282b1b2514251b051b32150212150213051203210))).map Grid.toRows)
private def box17606_8_gram8_run0 : Option (Grid 12) := box17606_8_gram8_run0Rows.map Grid.ofRows
private theorem box17606_8_gram8_run0_eq : (box17606_8_gram7_left.bind (run row17606Orientation.signs 13 0xb0838072b34282b1b2514251b051b32150212150213051203210)) = box17606_8_gram8_run0 := by decide +kernel

private theorem box17606_8_gram8_run : box17606_8_gram7_left.bind (run row17606Orientation.signs 13 0xb0838072b34282b1b2514251b051b32150212150213051203210) = box17606_8_gram8_run0 :=
  box17606_8_gram8_run0_eq

def box17606_8_gram8 : Tree 12 := .close 13 0xb0838072b34282b1b2514251b051b32150212150213051203210
private theorem box17606_8_gram8_checked : box17606_8_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram8_run (by decide +kernel)

private def box17606_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram7_right.bind (run row17606Orientation.signs 32 0x854185908430813084b58095985385b14051852143218590213051203210b154985380b1425185212130532051203210803282b19560954021303210b154b054b0836052803282b140518231b32194602150512053103210))).map Grid.toRows)
private def box17606_8_gram9_run0 : Option (Grid 12) := box17606_8_gram9_run0Rows.map Grid.ofRows
private theorem box17606_8_gram9_run0_eq : (box17606_8_gram7_right.bind (run row17606Orientation.signs 32 0x854185908430813084b58095985385b14051852143218590213051203210b154985380b1425185212130532051203210803282b19560954021303210b154b054b0836052803282b140518231b32194602150512053103210)) = box17606_8_gram9_run0 := by decide +kernel

private def box17606_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram9_run0.bind (run row17606Orientation.signs 12 0x854185908430813084b58095985385b14051852143218590))).map Grid.toRows)
private def box17606_8_gram9_run32 : Option (Grid 12) := box17606_8_gram9_run32Rows.map Grid.ofRows
private theorem box17606_8_gram9_run32_eq : (box17606_8_gram9_run0.bind (run row17606Orientation.signs 12 0x854185908430813084b58095985385b14051852143218590)) = box17606_8_gram9_run32 := by decide +kernel

private theorem box17606_8_gram9_run : box17606_8_gram7_right.bind (run row17606Orientation.signs 44 0x854185908430813084b58095985385b14051852143218590213051203210b154985380b1425185212130532051203210803282b19560954021303210b154b054b0836052803282b140518231b32194602150512053103210) = box17606_8_gram9_run32 :=
  run_from_eq row17606Orientation.signs 32 12 0x854185908430813084b58095985385b14051852143218590213051203210b154985380b1425185212130532051203210803282b19560954021303210b154b054b0836052803282b140518231b32194602150512053103210 box17606_8_gram9_run0_eq (box17606_8_gram9_run32_eq)

def box17606_8_gram9 : Tree 12 := .close 44 0x854185908430813084b58095985385b14051852143218590213051203210b154985380b1425185212130532051203210803282b19560954021303210b154b054b0836052803282b140518231b32194602150512053103210
private theorem box17606_8_gram9_checked : box17606_8_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram9_run (by decide +kernel)

def box17606_8_gram7 : Tree 12 := .split 25 0x50212150213051203210b154b054502121502130512032105021215021305120321050212130512032102130321040512150 0 5 (80083539370137) box17606_8_gram8 box17606_8_gram9
private theorem box17606_8_gram7_checked : box17606_8_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram7_run box17606_8_gram7_left_eq box17606_8_gram7_right_eq box17606_8_gram8_checked box17606_8_gram9_checked

def box17606_8_gram1 : Tree 12 := .split 1 0x7052 1 5 (116833522949415) box17606_8_gram2 box17606_8_gram7
theorem box17606_8_gram1_checked : box17606_8_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram1_run box17606_8_gram1_left_eq box17606_8_gram1_right_eq box17606_8_gram2_checked box17606_8_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
