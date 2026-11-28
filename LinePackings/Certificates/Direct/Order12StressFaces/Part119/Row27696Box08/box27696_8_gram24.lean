module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box08.Bounds

/-! # Gram checks for row 27696 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram2_right.bind (run row27696Orientation.signs 1 0x7186))).map Grid.toRows)
private def box27696_8_gram24_run0 : Option (Grid 12) := box27696_8_gram24_run0Rows.map Grid.ofRows
private theorem box27696_8_gram24_run0_eq : (box27696_8_gram2_right.bind (run row27696Orientation.signs 1 0x7186)) = box27696_8_gram24_run0 := by decide +kernel

private theorem box27696_8_gram24_run : box27696_8_gram2_right.bind (run row27696Orientation.signs 1 0x7186) = box27696_8_gram24_run0 :=
  box27696_8_gram24_run0_eq

private def box27696_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram24_run0 0 0 7 11 (-67727596127337) false).map Grid.toRows)
private def box27696_8_gram24_left : Option (Grid 12) := box27696_8_gram24_leftRows.map Grid.ofRows
private theorem box27696_8_gram24_left_eq : splitChild? row27696Orientation.signs box27696_8_gram24_run0 0 0 7 11 (-67727596127337) false = box27696_8_gram24_left := by decide +kernel

private def box27696_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram24_run0 0 0 7 11 (-67727596127337) true).map Grid.toRows)
private def box27696_8_gram24_right : Option (Grid 12) := box27696_8_gram24_rightRows.map Grid.ofRows
private theorem box27696_8_gram24_right_eq : splitChild? row27696Orientation.signs box27696_8_gram24_run0 0 0 7 11 (-67727596127337) true = box27696_8_gram24_right := by decide +kernel

private def box27696_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram24_left.bind (run row27696Orientation.signs 3 0x73b8b365b576))).map Grid.toRows)
private def box27696_8_gram25_run0 : Option (Grid 12) := box27696_8_gram25_run0Rows.map Grid.ofRows
private theorem box27696_8_gram25_run0_eq : (box27696_8_gram24_left.bind (run row27696Orientation.signs 3 0x73b8b365b576)) = box27696_8_gram25_run0 := by decide +kernel

private theorem box27696_8_gram25_run : box27696_8_gram24_left.bind (run row27696Orientation.signs 3 0x73b8b365b576) = box27696_8_gram25_run0 :=
  box27696_8_gram25_run0_eq

private def box27696_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram25_run0 0 0 6 7 (131962357042303) false).map Grid.toRows)
private def box27696_8_gram25_left : Option (Grid 12) := box27696_8_gram25_leftRows.map Grid.ofRows
private theorem box27696_8_gram25_left_eq : splitChild? row27696Orientation.signs box27696_8_gram25_run0 0 0 6 7 (131962357042303) false = box27696_8_gram25_left := by decide +kernel

private def box27696_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram25_run0 0 0 6 7 (131962357042303) true).map Grid.toRows)
private def box27696_8_gram25_right : Option (Grid 12) := box27696_8_gram25_rightRows.map Grid.ofRows
private theorem box27696_8_gram25_right_eq : splitChild? row27696Orientation.signs box27696_8_gram25_run0 0 0 6 7 (131962357042303) true = box27696_8_gram25_right := by decide +kernel

private def box27696_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram25_left.bind (run row27696Orientation.signs 5 0x3210b176213075ba3276))).map Grid.toRows)
private def box27696_8_gram26_run0 : Option (Grid 12) := box27696_8_gram26_run0Rows.map Grid.ofRows
private theorem box27696_8_gram26_run0_eq : (box27696_8_gram25_left.bind (run row27696Orientation.signs 5 0x3210b176213075ba3276)) = box27696_8_gram26_run0 := by decide +kernel

private theorem box27696_8_gram26_run : box27696_8_gram25_left.bind (run row27696Orientation.signs 5 0x3210b176213075ba3276) = box27696_8_gram26_run0 :=
  box27696_8_gram26_run0_eq

private def box27696_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram26_run0 0 0 7 11 (-89932690760049) false).map Grid.toRows)
private def box27696_8_gram26_left : Option (Grid 12) := box27696_8_gram26_leftRows.map Grid.ofRows
private theorem box27696_8_gram26_left_eq : splitChild? row27696Orientation.signs box27696_8_gram26_run0 0 0 7 11 (-89932690760049) false = box27696_8_gram26_left := by decide +kernel

private def box27696_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram26_run0 0 0 7 11 (-89932690760049) true).map Grid.toRows)
private def box27696_8_gram26_right : Option (Grid 12) := box27696_8_gram26_rightRows.map Grid.ofRows
private theorem box27696_8_gram26_right_eq : splitChild? row27696Orientation.signs box27696_8_gram26_run0 0 0 7 11 (-89932690760049) true = box27696_8_gram26_right := by decide +kernel

private def box27696_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram26_left.bind (run row27696Orientation.signs 29 0x9174917397537162735153212130321032a9a28771628261213032a9a38692765276a395618585ba75ba52baa3b8a8b7a6b782b797b695b6b576))).map Grid.toRows)
private def box27696_8_gram27_run0 : Option (Grid 12) := box27696_8_gram27_run0Rows.map Grid.ofRows
private theorem box27696_8_gram27_run0_eq : (box27696_8_gram26_left.bind (run row27696Orientation.signs 29 0x9174917397537162735153212130321032a9a28771628261213032a9a38692765276a395618585ba75ba52baa3b8a8b7a6b782b797b695b6b576)) = box27696_8_gram27_run0 := by decide +kernel

private theorem box27696_8_gram27_run : box27696_8_gram26_left.bind (run row27696Orientation.signs 29 0x9174917397537162735153212130321032a9a28771628261213032a9a38692765276a395618585ba75ba52baa3b8a8b7a6b782b797b695b6b576) = box27696_8_gram27_run0 :=
  box27696_8_gram27_run0_eq

def box27696_8_gram27 : Tree 12 := .close 29 0x9174917397537162735153212130321032a9a28771628261213032a9a38692765276a395618585ba75ba52baa3b8a8b7a6b782b797b695b6b576
private theorem box27696_8_gram27_checked : box27696_8_gram27.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram27_run (by decide +kernel)

private def box27696_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram26_right.bind (run row27696Orientation.signs 4 0x2130618585baa8b7))).map Grid.toRows)
private def box27696_8_gram28_run0 : Option (Grid 12) := box27696_8_gram28_run0Rows.map Grid.ofRows
private theorem box27696_8_gram28_run0_eq : (box27696_8_gram26_right.bind (run row27696Orientation.signs 4 0x2130618585baa8b7)) = box27696_8_gram28_run0 := by decide +kernel

private theorem box27696_8_gram28_run : box27696_8_gram26_right.bind (run row27696Orientation.signs 4 0x2130618585baa8b7) = box27696_8_gram28_run0 :=
  box27696_8_gram28_run0_eq

private def box27696_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram28_run0 0 0 6 7 (115305341689498) false).map Grid.toRows)
private def box27696_8_gram28_left : Option (Grid 12) := box27696_8_gram28_leftRows.map Grid.ofRows
private theorem box27696_8_gram28_left_eq : splitChild? row27696Orientation.signs box27696_8_gram28_run0 0 0 6 7 (115305341689498) false = box27696_8_gram28_left := by decide +kernel

private def box27696_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram28_run0 0 0 6 7 (115305341689498) true).map Grid.toRows)
private def box27696_8_gram28_right : Option (Grid 12) := box27696_8_gram28_rightRows.map Grid.ofRows
private theorem box27696_8_gram28_right_eq : splitChild? row27696Orientation.signs box27696_8_gram28_run0 0 0 6 7 (115305341689498) true = box27696_8_gram28_right := by decide +kernel

private def box27696_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram28_left.bind (run row27696Orientation.signs 32 0x76212130321032b96187b39671869276975492a3975363727162867154715371b2617351b32121303210b1876187a395b17471622130321075baa3b8b5763276738521303210))).map Grid.toRows)
private def box27696_8_gram29_run0 : Option (Grid 12) := box27696_8_gram29_run0Rows.map Grid.ofRows
private theorem box27696_8_gram29_run0_eq : (box27696_8_gram28_left.bind (run row27696Orientation.signs 32 0x76212130321032b96187b39671869276975492a3975363727162867154715371b2617351b32121303210b1876187a395b17471622130321075baa3b8b5763276738521303210)) = box27696_8_gram29_run0 := by decide +kernel

private def box27696_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram29_run0.bind (run row27696Orientation.signs 3 0x762121303210))).map Grid.toRows)
private def box27696_8_gram29_run32 : Option (Grid 12) := box27696_8_gram29_run32Rows.map Grid.ofRows
private theorem box27696_8_gram29_run32_eq : (box27696_8_gram29_run0.bind (run row27696Orientation.signs 3 0x762121303210)) = box27696_8_gram29_run32 := by decide +kernel

private theorem box27696_8_gram29_run : box27696_8_gram28_left.bind (run row27696Orientation.signs 35 0x76212130321032b96187b39671869276975492a3975363727162867154715371b2617351b32121303210b1876187a395b17471622130321075baa3b8b5763276738521303210) = box27696_8_gram29_run32 :=
  run_from_eq row27696Orientation.signs 32 3 0x76212130321032b96187b39671869276975492a3975363727162867154715371b2617351b32121303210b1876187a395b17471622130321075baa3b8b5763276738521303210 box27696_8_gram29_run0_eq (box27696_8_gram29_run32_eq)

def box27696_8_gram29 : Tree 12 := .close 35 0x76212130321032b96187b39671869276975492a3975363727162867154715371b2617351b32121303210b1876187a395b17471622130321075baa3b8b5763276738521303210
private theorem box27696_8_gram29_checked : box27696_8_gram29.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram29_run (by decide +kernel)

private def box27696_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram28_right.bind (run row27696Orientation.signs 6 0x762121303210718632767385))).map Grid.toRows)
private def box27696_8_gram30_run0 : Option (Grid 12) := box27696_8_gram30_run0Rows.map Grid.ofRows
private theorem box27696_8_gram30_run0_eq : (box27696_8_gram28_right.bind (run row27696Orientation.signs 6 0x762121303210718632767385)) = box27696_8_gram30_run0 := by decide +kernel

private theorem box27696_8_gram30_run : box27696_8_gram28_right.bind (run row27696Orientation.signs 6 0x762121303210718632767385) = box27696_8_gram30_run0 :=
  box27696_8_gram30_run0_eq

def box27696_8_gram30 : Tree 12 := .close 6 0x762121303210718632767385
private theorem box27696_8_gram30_checked : box27696_8_gram30.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram30_run (by decide +kernel)

def box27696_8_gram28 : Tree 12 := .split 4 0x2130618585baa8b7 6 7 (115305341689498) box27696_8_gram29 box27696_8_gram30
private theorem box27696_8_gram28_checked : box27696_8_gram28.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box27696_8_gram28_run box27696_8_gram28_left_eq box27696_8_gram28_right_eq box27696_8_gram29_checked box27696_8_gram30_checked

def box27696_8_gram26 : Tree 12 := .split 5 0x3210b176213075ba3276 7 11 (-89932690760049) box27696_8_gram27 box27696_8_gram28
private theorem box27696_8_gram26_checked : box27696_8_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram26_run box27696_8_gram26_left_eq box27696_8_gram26_right_eq box27696_8_gram27_checked box27696_8_gram28_checked

private def box27696_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram25_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_8_gram31_run0 : Option (Grid 12) := box27696_8_gram31_run0Rows.map Grid.ofRows
private theorem box27696_8_gram31_run0_eq : (box27696_8_gram25_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_8_gram31_run0 := by decide +kernel

private theorem box27696_8_gram31_run : box27696_8_gram25_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_8_gram31_run0 :=
  box27696_8_gram31_run0_eq

def box27696_8_gram31 : Tree 12 := .close 1 0xb576
private theorem box27696_8_gram31_checked : box27696_8_gram31.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram31_run (by decide +kernel)

def box27696_8_gram25 : Tree 12 := .split 3 0x73b8b365b576 6 7 (131962357042303) box27696_8_gram26 box27696_8_gram31
private theorem box27696_8_gram25_checked : box27696_8_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram25_run box27696_8_gram25_left_eq box27696_8_gram25_right_eq box27696_8_gram26_checked box27696_8_gram31_checked

private def box27696_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram24_right.bind (run row27696Orientation.signs 4 0xb7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box27696_8_gram32_run0 : Option (Grid 12) := box27696_8_gram32_run0Rows.map Grid.ofRows
private theorem box27696_8_gram32_run0_eq : (box27696_8_gram24_right.bind (run row27696Orientation.signs 4 0xb7a8a8b7b7a8a8b7)) = box27696_8_gram32_run0 := by decide +kernel

private theorem box27696_8_gram32_run : box27696_8_gram24_right.bind (run row27696Orientation.signs 4 0xb7a8a8b7b7a8a8b7) = box27696_8_gram32_run0 :=
  box27696_8_gram32_run0_eq

def box27696_8_gram32 : Tree 12 := .close 4 0xb7a8a8b7b7a8a8b7
private theorem box27696_8_gram32_checked : box27696_8_gram32.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram32_run (by decide +kernel)

def box27696_8_gram24 : Tree 12 := .split 1 0x7186 7 11 (-67727596127337) box27696_8_gram25 box27696_8_gram32
theorem box27696_8_gram24_checked : box27696_8_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_8_gram24_run box27696_8_gram24_left_eq box27696_8_gram24_right_eq box27696_8_gram25_checked box27696_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
