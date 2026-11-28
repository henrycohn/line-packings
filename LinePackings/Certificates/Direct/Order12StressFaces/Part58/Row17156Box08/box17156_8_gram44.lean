module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box08.Bounds

/-! # Gram checks for row 17156 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram0_right.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_8_gram44_run0 : Option (Grid 12) := box17156_8_gram44_run0Rows.map Grid.ofRows
private theorem box17156_8_gram44_run0_eq : (box17156_8_gram0_right.bind (run row17156Orientation.signs 1 0xa641)) = box17156_8_gram44_run0 := by decide +kernel

private theorem box17156_8_gram44_run : box17156_8_gram0_right.bind (run row17156Orientation.signs 1 0xa641) = box17156_8_gram44_run0 :=
  box17156_8_gram44_run0_eq

private def box17156_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram44_run0 0 0 1 2 (80056553046471) false).map Grid.toRows)
private def box17156_8_gram44_left : Option (Grid 12) := box17156_8_gram44_leftRows.map Grid.ofRows
private theorem box17156_8_gram44_left_eq : splitChild? row17156Orientation.signs box17156_8_gram44_run0 0 0 1 2 (80056553046471) false = box17156_8_gram44_left := by decide +kernel

private def box17156_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram44_run0 0 0 1 2 (80056553046471) true).map Grid.toRows)
private def box17156_8_gram44_right : Option (Grid 12) := box17156_8_gram44_rightRows.map Grid.ofRows
private theorem box17156_8_gram44_right_eq : splitChild? row17156Orientation.signs box17156_8_gram44_run0 0 0 1 2 (80056553046471) true = box17156_8_gram44_right := by decide +kernel

private def box17156_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram44_left.bind (run row17156Orientation.signs 11 0xa276a672a276a672a276a672a276a672a276a672a276))).map Grid.toRows)
private def box17156_8_gram45_run0 : Option (Grid 12) := box17156_8_gram45_run0Rows.map Grid.ofRows
private theorem box17156_8_gram45_run0_eq : (box17156_8_gram44_left.bind (run row17156Orientation.signs 11 0xa276a672a276a672a276a672a276a672a276a672a276)) = box17156_8_gram45_run0 := by decide +kernel

private theorem box17156_8_gram45_run : box17156_8_gram44_left.bind (run row17156Orientation.signs 11 0xa276a672a276a672a276a672a276a672a276a672a276) = box17156_8_gram45_run0 :=
  box17156_8_gram45_run0_eq

private def box17156_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram45_run0 0 0 1 6 (-71693881273669) false).map Grid.toRows)
private def box17156_8_gram45_left : Option (Grid 12) := box17156_8_gram45_leftRows.map Grid.ofRows
private theorem box17156_8_gram45_left_eq : splitChild? row17156Orientation.signs box17156_8_gram45_run0 0 0 1 6 (-71693881273669) false = box17156_8_gram45_left := by decide +kernel

private def box17156_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram45_run0 0 0 1 6 (-71693881273669) true).map Grid.toRows)
private def box17156_8_gram45_right : Option (Grid 12) := box17156_8_gram45_rightRows.map Grid.ofRows
private theorem box17156_8_gram45_right_eq : splitChild? row17156Orientation.signs box17156_8_gram45_run0 0 0 1 6 (-71693881273669) true = box17156_8_gram45_right := by decide +kernel

private def box17156_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram45_left.bind (run row17156Orientation.signs 8 0xa276a672a276a672a276a672a276a641))).map Grid.toRows)
private def box17156_8_gram46_run0 : Option (Grid 12) := box17156_8_gram46_run0Rows.map Grid.ofRows
private theorem box17156_8_gram46_run0_eq : (box17156_8_gram45_left.bind (run row17156Orientation.signs 8 0xa276a672a276a672a276a672a276a641)) = box17156_8_gram46_run0 := by decide +kernel

private theorem box17156_8_gram46_run : box17156_8_gram45_left.bind (run row17156Orientation.signs 8 0xa276a672a276a672a276a672a276a641) = box17156_8_gram46_run0 :=
  box17156_8_gram46_run0_eq

private def box17156_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram46_run0 0 0 1 2 (51143793722281) false).map Grid.toRows)
private def box17156_8_gram46_left : Option (Grid 12) := box17156_8_gram46_leftRows.map Grid.ofRows
private theorem box17156_8_gram46_left_eq : splitChild? row17156Orientation.signs box17156_8_gram46_run0 0 0 1 2 (51143793722281) false = box17156_8_gram46_left := by decide +kernel

private def box17156_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram46_run0 0 0 1 2 (51143793722281) true).map Grid.toRows)
private def box17156_8_gram46_right : Option (Grid 12) := box17156_8_gram46_rightRows.map Grid.ofRows
private theorem box17156_8_gram46_right_eq : splitChild? row17156Orientation.signs box17156_8_gram46_run0 0 0 1 2 (51143793722281) true = box17156_8_gram46_right := by decide +kernel

private def box17156_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram46_left.bind (run row17156Orientation.signs 2 0x62a7a621))).map Grid.toRows)
private def box17156_8_gram47_run0 : Option (Grid 12) := box17156_8_gram47_run0Rows.map Grid.ofRows
private theorem box17156_8_gram47_run0_eq : (box17156_8_gram46_left.bind (run row17156Orientation.signs 2 0x62a7a621)) = box17156_8_gram47_run0 := by decide +kernel

private theorem box17156_8_gram47_run : box17156_8_gram46_left.bind (run row17156Orientation.signs 2 0x62a7a621) = box17156_8_gram47_run0 :=
  box17156_8_gram47_run0_eq

def box17156_8_gram47 : Tree 12 := .close 2 0x62a7a621
private theorem box17156_8_gram47_checked : box17156_8_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram47_run (by decide +kernel)

private def box17156_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram46_right.bind (run row17156Orientation.signs 6 0x946051326341432140213210))).map Grid.toRows)
private def box17156_8_gram48_run0 : Option (Grid 12) := box17156_8_gram48_run0Rows.map Grid.ofRows
private theorem box17156_8_gram48_run0_eq : (box17156_8_gram46_right.bind (run row17156Orientation.signs 6 0x946051326341432140213210)) = box17156_8_gram48_run0 := by decide +kernel

private theorem box17156_8_gram48_run : box17156_8_gram46_right.bind (run row17156Orientation.signs 6 0x946051326341432140213210) = box17156_8_gram48_run0 :=
  box17156_8_gram48_run0_eq

private def box17156_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram48_run0 0 0 1 6 (-94263702111542) false).map Grid.toRows)
private def box17156_8_gram48_left : Option (Grid 12) := box17156_8_gram48_leftRows.map Grid.ofRows
private theorem box17156_8_gram48_left_eq : splitChild? row17156Orientation.signs box17156_8_gram48_run0 0 0 1 6 (-94263702111542) false = box17156_8_gram48_left := by decide +kernel

private def box17156_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram48_run0 0 0 1 6 (-94263702111542) true).map Grid.toRows)
private def box17156_8_gram48_right : Option (Grid 12) := box17156_8_gram48_rightRows.map Grid.ofRows
private theorem box17156_8_gram48_right_eq : splitChild? row17156Orientation.signs box17156_8_gram48_run0 0 0 1 6 (-94263702111542) true = box17156_8_gram48_right := by decide +kernel

private def box17156_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram48_left.bind (run row17156Orientation.signs 32 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271ba618461a1647164869387a186a198717420712086a7a672a5727362706287a1a27171207364716470649163b243743243619460631070947362406160316310))).map Grid.toRows)
private def box17156_8_gram49_run0 : Option (Grid 12) := box17156_8_gram49_run0Rows.map Grid.ofRows
private theorem box17156_8_gram49_run0_eq : (box17156_8_gram48_left.bind (run row17156Orientation.signs 32 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271ba618461a1647164869387a186a198717420712086a7a672a5727362706287a1a27171207364716470649163b243743243619460631070947362406160316310)) = box17156_8_gram49_run0 := by decide +kernel

private def box17156_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram49_run0.bind (run row17156Orientation.signs 27 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271))).map Grid.toRows)
private def box17156_8_gram49_run32 : Option (Grid 12) := box17156_8_gram49_run32Rows.map Grid.ofRows
private theorem box17156_8_gram49_run32_eq : (box17156_8_gram49_run0.bind (run row17156Orientation.signs 27 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271)) = box17156_8_gram49_run32 := by decide +kernel

private theorem box17156_8_gram49_run : box17156_8_gram48_left.bind (run row17156Orientation.signs 59 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271ba618461a1647164869387a186a198717420712086a7a672a5727362706287a1a27171207364716470649163b243743243619460631070947362406160316310) = box17156_8_gram49_run32 :=
  run_from_eq row17156Orientation.signs 32 27 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271ba618461a1647164869387a186a198717420712086a7a672a5727362706287a1a27171207364716470649163b243743243619460631070947362406160316310 box17156_8_gram49_run0_eq (box17156_8_gram49_run32_eq)

def box17156_8_gram49 : Tree 12 := .close 59 0x32a7a295a964a983948384a243a2a382a672a27192718271a621a521a3217321a5b89187a27682b5b2a4a164a6727162a6818571a271ba618461a1647164869387a186a198717420712086a7a672a5727362706287a1a27171207364716470649163b243743243619460631070947362406160316310
private theorem box17156_8_gram49_checked : box17156_8_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram49_run (by decide +kernel)

private def box17156_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram48_right.bind (run row17156Orientation.signs 3 0x643163216310))).map Grid.toRows)
private def box17156_8_gram50_run0 : Option (Grid 12) := box17156_8_gram50_run0Rows.map Grid.ofRows
private theorem box17156_8_gram50_run0_eq : (box17156_8_gram48_right.bind (run row17156Orientation.signs 3 0x643163216310)) = box17156_8_gram50_run0 := by decide +kernel

private theorem box17156_8_gram50_run : box17156_8_gram48_right.bind (run row17156Orientation.signs 3 0x643163216310) = box17156_8_gram50_run0 :=
  box17156_8_gram50_run0_eq

def box17156_8_gram50 : Tree 12 := .close 3 0x643163216310
private theorem box17156_8_gram50_checked : box17156_8_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram50_run (by decide +kernel)

def box17156_8_gram48 : Tree 12 := .split 6 0x946051326341432140213210 1 6 (-94263702111542) box17156_8_gram49 box17156_8_gram50
private theorem box17156_8_gram48_checked : box17156_8_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram48_run box17156_8_gram48_left_eq box17156_8_gram48_right_eq box17156_8_gram49_checked box17156_8_gram50_checked

def box17156_8_gram46 : Tree 12 := .split 8 0xa276a672a276a672a276a672a276a641 1 2 (51143793722281) box17156_8_gram47 box17156_8_gram48
private theorem box17156_8_gram46_checked : box17156_8_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram46_run box17156_8_gram46_left_eq box17156_8_gram46_right_eq box17156_8_gram47_checked box17156_8_gram48_checked

private def box17156_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram45_right.bind (run row17156Orientation.signs 4 0x61a2a672a261a621))).map Grid.toRows)
private def box17156_8_gram51_run0 : Option (Grid 12) := box17156_8_gram51_run0Rows.map Grid.ofRows
private theorem box17156_8_gram51_run0_eq : (box17156_8_gram45_right.bind (run row17156Orientation.signs 4 0x61a2a672a261a621)) = box17156_8_gram51_run0 := by decide +kernel

private theorem box17156_8_gram51_run : box17156_8_gram45_right.bind (run row17156Orientation.signs 4 0x61a2a672a261a621) = box17156_8_gram51_run0 :=
  box17156_8_gram51_run0_eq

def box17156_8_gram51 : Tree 12 := .close 4 0x61a2a672a261a621
private theorem box17156_8_gram51_checked : box17156_8_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram51_run (by decide +kernel)

def box17156_8_gram45 : Tree 12 := .split 11 0xa276a672a276a672a276a672a276a672a276a672a276 1 6 (-71693881273669) box17156_8_gram46 box17156_8_gram51
private theorem box17156_8_gram45_checked : box17156_8_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram45_run box17156_8_gram45_left_eq box17156_8_gram45_right_eq box17156_8_gram46_checked box17156_8_gram51_checked

private def box17156_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram44_right.bind (run row17156Orientation.signs 14 0x71207496709443219460213032104021213032102130321021303210))).map Grid.toRows)
private def box17156_8_gram52_run0 : Option (Grid 12) := box17156_8_gram52_run0Rows.map Grid.ofRows
private theorem box17156_8_gram52_run0_eq : (box17156_8_gram44_right.bind (run row17156Orientation.signs 14 0x71207496709443219460213032104021213032102130321021303210)) = box17156_8_gram52_run0 := by decide +kernel

private theorem box17156_8_gram52_run : box17156_8_gram44_right.bind (run row17156Orientation.signs 14 0x71207496709443219460213032104021213032102130321021303210) = box17156_8_gram52_run0 :=
  box17156_8_gram52_run0_eq

private def box17156_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram52_run0 0 0 1 6 (-71693881273669) false).map Grid.toRows)
private def box17156_8_gram52_left : Option (Grid 12) := box17156_8_gram52_leftRows.map Grid.ofRows
private theorem box17156_8_gram52_left_eq : splitChild? row17156Orientation.signs box17156_8_gram52_run0 0 0 1 6 (-71693881273669) false = box17156_8_gram52_left := by decide +kernel

private def box17156_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram52_run0 0 0 1 6 (-71693881273669) true).map Grid.toRows)
private def box17156_8_gram52_right : Option (Grid 12) := box17156_8_gram52_rightRows.map Grid.ofRows
private theorem box17156_8_gram52_right_eq : splitChild? row17156Orientation.signs box17156_8_gram52_run0 0 0 1 6 (-71693881273669) true = box17156_8_gram52_right := by decide +kernel

private def box17156_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram52_left.bind (run row17156Orientation.signs 6 0xa672a276a672a2767164a641))).map Grid.toRows)
private def box17156_8_gram53_run0 : Option (Grid 12) := box17156_8_gram53_run0Rows.map Grid.ofRows
private theorem box17156_8_gram53_run0_eq : (box17156_8_gram52_left.bind (run row17156Orientation.signs 6 0xa672a276a672a2767164a641)) = box17156_8_gram53_run0 := by decide +kernel

private theorem box17156_8_gram53_run : box17156_8_gram52_left.bind (run row17156Orientation.signs 6 0xa672a276a672a2767164a641) = box17156_8_gram53_run0 :=
  box17156_8_gram53_run0_eq

private def box17156_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram53_run0 0 0 1 6 (-94263702111542) false).map Grid.toRows)
private def box17156_8_gram53_left : Option (Grid 12) := box17156_8_gram53_leftRows.map Grid.ofRows
private theorem box17156_8_gram53_left_eq : splitChild? row17156Orientation.signs box17156_8_gram53_run0 0 0 1 6 (-94263702111542) false = box17156_8_gram53_left := by decide +kernel

private def box17156_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram53_run0 0 0 1 6 (-94263702111542) true).map Grid.toRows)
private def box17156_8_gram53_right : Option (Grid 12) := box17156_8_gram53_rightRows.map Grid.ofRows
private theorem box17156_8_gram53_right_eq : splitChild? row17156Orientation.signs box17156_8_gram53_run0 0 0 1 6 (-94263702111542) true = box17156_8_gram53_right := by decide +kernel

private def box17156_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram53_left.bind (run row17156Orientation.signs 7 0xa271712071647064743273626310))).map Grid.toRows)
private def box17156_8_gram54_run0 : Option (Grid 12) := box17156_8_gram54_run0Rows.map Grid.ofRows
private theorem box17156_8_gram54_run0_eq : (box17156_8_gram53_left.bind (run row17156Orientation.signs 7 0xa271712071647064743273626310)) = box17156_8_gram54_run0 := by decide +kernel

private theorem box17156_8_gram54_run : box17156_8_gram53_left.bind (run row17156Orientation.signs 7 0xa271712071647064743273626310) = box17156_8_gram54_run0 :=
  box17156_8_gram54_run0_eq

private def box17156_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram54_run0 0 0 1 2 (91952367343108) false).map Grid.toRows)
private def box17156_8_gram54_left : Option (Grid 12) := box17156_8_gram54_leftRows.map Grid.ofRows
private theorem box17156_8_gram54_left_eq : splitChild? row17156Orientation.signs box17156_8_gram54_run0 0 0 1 2 (91952367343108) false = box17156_8_gram54_left := by decide +kernel

private def box17156_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram54_run0 0 0 1 2 (91952367343108) true).map Grid.toRows)
private def box17156_8_gram54_right : Option (Grid 12) := box17156_8_gram54_rightRows.map Grid.ofRows
private theorem box17156_8_gram54_right_eq : splitChild? row17156Orientation.signs box17156_8_gram54_run0 0 0 1 2 (91952367343108) true = box17156_8_gram54_right := by decide +kernel

private def box17156_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram54_left.bind (run row17156Orientation.signs 29 0xa175a1b4b15451a2a271a521a5b8519791875187b1a6a16487a1a6718571a271ba617120716470647432513287a1a67173214321402171203210))).map Grid.toRows)
private def box17156_8_gram55_run0 : Option (Grid 12) := box17156_8_gram55_run0Rows.map Grid.ofRows
private theorem box17156_8_gram55_run0_eq : (box17156_8_gram54_left.bind (run row17156Orientation.signs 29 0xa175a1b4b15451a2a271a521a5b8519791875187b1a6a16487a1a6718571a271ba617120716470647432513287a1a67173214321402171203210)) = box17156_8_gram55_run0 := by decide +kernel

private theorem box17156_8_gram55_run : box17156_8_gram54_left.bind (run row17156Orientation.signs 29 0xa175a1b4b15451a2a271a521a5b8519791875187b1a6a16487a1a6718571a271ba617120716470647432513287a1a67173214321402171203210) = box17156_8_gram55_run0 :=
  box17156_8_gram55_run0_eq

def box17156_8_gram55 : Tree 12 := .close 29 0xa175a1b4b15451a2a271a521a5b8519791875187b1a6a16487a1a6718571a271ba617120716470647432513287a1a67173214321402171203210
private theorem box17156_8_gram55_checked : box17156_8_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram55_run (by decide +kernel)

private def box17156_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram54_right.bind (run row17156Orientation.signs 32 0xa952a981a9719871a571a2719231a5217120a5b8519791877186a1648693a9839163637287a186a19871a6718571ba6173212130712032107164706486327432513287a173a182a1a6718231a321732143214021213071203210))).map Grid.toRows)
private def box17156_8_gram56_run0 : Option (Grid 12) := box17156_8_gram56_run0Rows.map Grid.ofRows
private theorem box17156_8_gram56_run0_eq : (box17156_8_gram54_right.bind (run row17156Orientation.signs 32 0xa952a981a9719871a571a2719231a5217120a5b8519791877186a1648693a9839163637287a186a19871a6718571ba6173212130712032107164706486327432513287a173a182a1a6718231a321732143214021213071203210)) = box17156_8_gram56_run0 := by decide +kernel

private def box17156_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram56_run0.bind (run row17156Orientation.signs 13 0xa952a981a9719871a571a2719231a5217120a5b8519791877186))).map Grid.toRows)
private def box17156_8_gram56_run32 : Option (Grid 12) := box17156_8_gram56_run32Rows.map Grid.ofRows
private theorem box17156_8_gram56_run32_eq : (box17156_8_gram56_run0.bind (run row17156Orientation.signs 13 0xa952a981a9719871a571a2719231a5217120a5b8519791877186)) = box17156_8_gram56_run32 := by decide +kernel

private theorem box17156_8_gram56_run : box17156_8_gram54_right.bind (run row17156Orientation.signs 45 0xa952a981a9719871a571a2719231a5217120a5b8519791877186a1648693a9839163637287a186a19871a6718571ba6173212130712032107164706486327432513287a173a182a1a6718231a321732143214021213071203210) = box17156_8_gram56_run32 :=
  run_from_eq row17156Orientation.signs 32 13 0xa952a981a9719871a571a2719231a5217120a5b8519791877186a1648693a9839163637287a186a19871a6718571ba6173212130712032107164706486327432513287a173a182a1a6718231a321732143214021213071203210 box17156_8_gram56_run0_eq (box17156_8_gram56_run32_eq)

def box17156_8_gram56 : Tree 12 := .close 45 0xa952a981a9719871a571a2719231a5217120a5b8519791877186a1648693a9839163637287a186a19871a6718571ba6173212130712032107164706486327432513287a173a182a1a6718231a321732143214021213071203210
private theorem box17156_8_gram56_checked : box17156_8_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram56_run (by decide +kernel)

def box17156_8_gram54 : Tree 12 := .split 7 0xa271712071647064743273626310 1 2 (91952367343108) box17156_8_gram55 box17156_8_gram56
private theorem box17156_8_gram54_checked : box17156_8_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram54_run box17156_8_gram54_left_eq box17156_8_gram54_right_eq box17156_8_gram55_checked box17156_8_gram56_checked

private def box17156_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram53_right.bind (run row17156Orientation.signs 28 0xa164a162a671a271a641712071a9a164a983a6727062a3427091986160414031a3219160a276a964916386a1a6714361a641634186316310))).map Grid.toRows)
private def box17156_8_gram57_run0 : Option (Grid 12) := box17156_8_gram57_run0Rows.map Grid.ofRows
private theorem box17156_8_gram57_run0_eq : (box17156_8_gram53_right.bind (run row17156Orientation.signs 28 0xa164a162a671a271a641712071a9a164a983a6727062a3427091986160414031a3219160a276a964916386a1a6714361a641634186316310)) = box17156_8_gram57_run0 := by decide +kernel

private theorem box17156_8_gram57_run : box17156_8_gram53_right.bind (run row17156Orientation.signs 28 0xa164a162a671a271a641712071a9a164a983a6727062a3427091986160414031a3219160a276a964916386a1a6714361a641634186316310) = box17156_8_gram57_run0 :=
  box17156_8_gram57_run0_eq

def box17156_8_gram57 : Tree 12 := .close 28 0xa164a162a671a271a641712071a9a164a983a6727062a3427091986160414031a3219160a276a964916386a1a6714361a641634186316310
private theorem box17156_8_gram57_checked : box17156_8_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram57_run (by decide +kernel)

def box17156_8_gram53 : Tree 12 := .split 6 0xa672a276a672a2767164a641 1 6 (-94263702111542) box17156_8_gram54 box17156_8_gram57
private theorem box17156_8_gram53_checked : box17156_8_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram53_run box17156_8_gram53_left_eq box17156_8_gram53_right_eq box17156_8_gram54_checked box17156_8_gram57_checked

private def box17156_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram52_right.bind (run row17156Orientation.signs 3 0x326163416310))).map Grid.toRows)
private def box17156_8_gram58_run0 : Option (Grid 12) := box17156_8_gram58_run0Rows.map Grid.ofRows
private theorem box17156_8_gram58_run0_eq : (box17156_8_gram52_right.bind (run row17156Orientation.signs 3 0x326163416310)) = box17156_8_gram58_run0 := by decide +kernel

private theorem box17156_8_gram58_run : box17156_8_gram52_right.bind (run row17156Orientation.signs 3 0x326163416310) = box17156_8_gram58_run0 :=
  box17156_8_gram58_run0_eq

def box17156_8_gram58 : Tree 12 := .close 3 0x326163416310
private theorem box17156_8_gram58_checked : box17156_8_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram58_run (by decide +kernel)

def box17156_8_gram52 : Tree 12 := .split 14 0x71207496709443219460213032104021213032102130321021303210 1 6 (-71693881273669) box17156_8_gram53 box17156_8_gram58
private theorem box17156_8_gram52_checked : box17156_8_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram52_run box17156_8_gram52_left_eq box17156_8_gram52_right_eq box17156_8_gram53_checked box17156_8_gram58_checked

def box17156_8_gram44 : Tree 12 := .split 1 0xa641 1 2 (80056553046471) box17156_8_gram45 box17156_8_gram52
theorem box17156_8_gram44_checked : box17156_8_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram44_run box17156_8_gram44_left_eq box17156_8_gram44_right_eq box17156_8_gram45_checked box17156_8_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
