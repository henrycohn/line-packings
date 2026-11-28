module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram19_right.bind (run row18909Orientation.signs 4 0x9051917493519531))).map Grid.toRows)
private def box18909_4_gram75_run0 : Option (Grid 12) := box18909_4_gram75_run0Rows.map Grid.ofRows
private theorem box18909_4_gram75_run0_eq : (box18909_4_gram19_right.bind (run row18909Orientation.signs 4 0x9051917493519531)) = box18909_4_gram75_run0 := by decide +kernel

private theorem box18909_4_gram75_run : box18909_4_gram19_right.bind (run row18909Orientation.signs 4 0x9051917493519531) = box18909_4_gram75_run0 :=
  box18909_4_gram75_run0_eq

private def box18909_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram75_run0 0 0 5 9 (15832048779437) false).map Grid.toRows)
private def box18909_4_gram75_left : Option (Grid 12) := box18909_4_gram75_leftRows.map Grid.ofRows
private theorem box18909_4_gram75_left_eq : splitChild? row18909Orientation.signs box18909_4_gram75_run0 0 0 5 9 (15832048779437) false = box18909_4_gram75_left := by decide +kernel

private def box18909_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram75_run0 0 0 5 9 (15832048779437) true).map Grid.toRows)
private def box18909_4_gram75_right : Option (Grid 12) := box18909_4_gram75_rightRows.map Grid.ofRows
private theorem box18909_4_gram75_right_eq : splitChild? row18909Orientation.signs box18909_4_gram75_run0 0 0 5 9 (15832048779437) true = box18909_4_gram75_right := by decide +kernel

private def box18909_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram75_left.bind (run row18909Orientation.signs 30 0x321032962196619464936193926392536352639165946194649391536392539163903210439592539153215360925491539190319253915353919351))).map Grid.toRows)
private def box18909_4_gram76_run0 : Option (Grid 12) := box18909_4_gram76_run0Rows.map Grid.ofRows
private theorem box18909_4_gram76_run0_eq : (box18909_4_gram75_left.bind (run row18909Orientation.signs 30 0x321032962196619464936193926392536352639165946194649391536392539163903210439592539153215360925491539190319253915353919351)) = box18909_4_gram76_run0 := by decide +kernel

private theorem box18909_4_gram76_run : box18909_4_gram75_left.bind (run row18909Orientation.signs 30 0x321032962196619464936193926392536352639165946194649391536392539163903210439592539153215360925491539190319253915353919351) = box18909_4_gram76_run0 :=
  box18909_4_gram76_run0_eq

def box18909_4_gram76 : Tree 12 := .close 30 0x321032962196619464936193926392536352639165946194649391536392539163903210439592539153215360925491539190319253915353919351
private theorem box18909_4_gram76_checked : box18909_4_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram76_run (by decide +kernel)

private def box18909_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram75_right.bind (run row18909Orientation.signs 8 0x91747495759154919174749575915491))).map Grid.toRows)
private def box18909_4_gram77_run0 : Option (Grid 12) := box18909_4_gram77_run0Rows.map Grid.ofRows
private theorem box18909_4_gram77_run0_eq : (box18909_4_gram75_right.bind (run row18909Orientation.signs 8 0x91747495759154919174749575915491)) = box18909_4_gram77_run0 := by decide +kernel

private theorem box18909_4_gram77_run : box18909_4_gram75_right.bind (run row18909Orientation.signs 8 0x91747495759154919174749575915491) = box18909_4_gram77_run0 :=
  box18909_4_gram77_run0_eq

private def box18909_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram77_run0 0 0 3 9 (-49334237880390) false).map Grid.toRows)
private def box18909_4_gram77_left : Option (Grid 12) := box18909_4_gram77_leftRows.map Grid.ofRows
private theorem box18909_4_gram77_left_eq : splitChild? row18909Orientation.signs box18909_4_gram77_run0 0 0 3 9 (-49334237880390) false = box18909_4_gram77_left := by decide +kernel

private def box18909_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram77_run0 0 0 3 9 (-49334237880390) true).map Grid.toRows)
private def box18909_4_gram77_right : Option (Grid 12) := box18909_4_gram77_rightRows.map Grid.ofRows
private theorem box18909_4_gram77_right_eq : splitChild? row18909Orientation.signs box18909_4_gram77_run0 0 0 3 9 (-49334237880390) true = box18909_4_gram77_right := by decide +kernel

private def box18909_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram77_left.bind (run row18909Orientation.signs 16 0x9253215321303210503121303210215353913210915321535391915353919153))).map Grid.toRows)
private def box18909_4_gram78_run0 : Option (Grid 12) := box18909_4_gram78_run0Rows.map Grid.ofRows
private theorem box18909_4_gram78_run0_eq : (box18909_4_gram77_left.bind (run row18909Orientation.signs 16 0x9253215321303210503121303210215353913210915321535391915353919153)) = box18909_4_gram78_run0 := by decide +kernel

private theorem box18909_4_gram78_run : box18909_4_gram77_left.bind (run row18909Orientation.signs 16 0x9253215321303210503121303210215353913210915321535391915353919153) = box18909_4_gram78_run0 :=
  box18909_4_gram78_run0_eq

private def box18909_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram78_run0 0 0 1 9 (104048039341918) false).map Grid.toRows)
private def box18909_4_gram78_left : Option (Grid 12) := box18909_4_gram78_leftRows.map Grid.ofRows
private theorem box18909_4_gram78_left_eq : splitChild? row18909Orientation.signs box18909_4_gram78_run0 0 0 1 9 (104048039341918) false = box18909_4_gram78_left := by decide +kernel

private def box18909_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram78_run0 0 0 1 9 (104048039341918) true).map Grid.toRows)
private def box18909_4_gram78_right : Option (Grid 12) := box18909_4_gram78_rightRows.map Grid.ofRows
private theorem box18909_4_gram78_right_eq : splitChild? row18909Orientation.signs box18909_4_gram78_run0 0 0 1 9 (104048039341918) true = box18909_4_gram78_right := by decide +kernel

private def box18909_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram78_left.bind (run row18909Orientation.signs 26 0x61535362635261526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210))).map Grid.toRows)
private def box18909_4_gram79_run0 : Option (Grid 12) := box18909_4_gram79_run0Rows.map Grid.ofRows
private theorem box18909_4_gram79_run0_eq : (box18909_4_gram78_left.bind (run row18909Orientation.signs 26 0x61535362635261526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210)) = box18909_4_gram79_run0 := by decide +kernel

private theorem box18909_4_gram79_run : box18909_4_gram78_left.bind (run row18909Orientation.signs 26 0x61535362635261526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210) = box18909_4_gram79_run0 :=
  box18909_4_gram79_run0_eq

def box18909_4_gram79 : Tree 12 := .close 26 0x61535362635261526532659163913210619464936193215363924351639021303210925321536092549153914391905190313210
private theorem box18909_4_gram79_checked : box18909_4_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram78_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram79_run (by decide +kernel)

private def box18909_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram78_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_4_gram80_run0 : Option (Grid 12) := box18909_4_gram80_run0Rows.map Grid.ofRows
private theorem box18909_4_gram80_run0_eq : (box18909_4_gram78_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_4_gram80_run0 := by decide +kernel

private theorem box18909_4_gram80_run : box18909_4_gram78_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_4_gram80_run0 :=
  box18909_4_gram80_run0_eq

def box18909_4_gram80 : Tree 12 := .close 1 0x9531
private theorem box18909_4_gram80_checked : box18909_4_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram78_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram80_run (by decide +kernel)

def box18909_4_gram78 : Tree 12 := .split 16 0x9253215321303210503121303210215353913210915321535391915353919153 1 9 (104048039341918) box18909_4_gram79 box18909_4_gram80
private theorem box18909_4_gram78_checked : box18909_4_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram77_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram78_run box18909_4_gram78_left_eq box18909_4_gram78_right_eq box18909_4_gram79_checked box18909_4_gram80_checked

private def box18909_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram77_right.bind (run row18909Orientation.signs 3 0x439590549253))).map Grid.toRows)
private def box18909_4_gram81_run0 : Option (Grid 12) := box18909_4_gram81_run0Rows.map Grid.ofRows
private theorem box18909_4_gram81_run0_eq : (box18909_4_gram77_right.bind (run row18909Orientation.signs 3 0x439590549253)) = box18909_4_gram81_run0 := by decide +kernel

private theorem box18909_4_gram81_run : box18909_4_gram77_right.bind (run row18909Orientation.signs 3 0x439590549253) = box18909_4_gram81_run0 :=
  box18909_4_gram81_run0_eq

private def box18909_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram81_run0 0 0 1 9 (108447921822381) false).map Grid.toRows)
private def box18909_4_gram81_left : Option (Grid 12) := box18909_4_gram81_leftRows.map Grid.ofRows
private theorem box18909_4_gram81_left_eq : splitChild? row18909Orientation.signs box18909_4_gram81_run0 0 0 1 9 (108447921822381) false = box18909_4_gram81_left := by decide +kernel

private def box18909_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram81_run0 0 0 1 9 (108447921822381) true).map Grid.toRows)
private def box18909_4_gram81_right : Option (Grid 12) := box18909_4_gram81_rightRows.map Grid.ofRows
private theorem box18909_4_gram81_right_eq : splitChild? row18909Orientation.signs box18909_4_gram81_run0 0 0 1 9 (108447921822381) true = box18909_4_gram81_right := by decide +kernel

private def box18909_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram81_left.bind (run row18909Orientation.signs 32 0x6152653265916391213032102196619464936193926363526591639132106194659364936193215363929263925363912130321061946493215363926390213032109253215360922130321092532153539143919031))).map Grid.toRows)
private def box18909_4_gram82_run0 : Option (Grid 12) := box18909_4_gram82_run0Rows.map Grid.ofRows
private theorem box18909_4_gram82_run0_eq : (box18909_4_gram81_left.bind (run row18909Orientation.signs 32 0x6152653265916391213032102196619464936193926363526591639132106194659364936193215363929263925363912130321061946493215363926390213032109253215360922130321092532153539143919031)) = box18909_4_gram82_run0 := by decide +kernel

private def box18909_4_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram82_run0.bind (run row18909Orientation.signs 11 0x61526532659163912130321021966194649361939263))).map Grid.toRows)
private def box18909_4_gram82_run32 : Option (Grid 12) := box18909_4_gram82_run32Rows.map Grid.ofRows
private theorem box18909_4_gram82_run32_eq : (box18909_4_gram82_run0.bind (run row18909Orientation.signs 11 0x61526532659163912130321021966194649361939263)) = box18909_4_gram82_run32 := by decide +kernel

private theorem box18909_4_gram82_run : box18909_4_gram81_left.bind (run row18909Orientation.signs 43 0x6152653265916391213032102196619464936193926363526591639132106194659364936193215363929263925363912130321061946493215363926390213032109253215360922130321092532153539143919031) = box18909_4_gram82_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x6152653265916391213032102196619464936193926363526591639132106194659364936193215363929263925363912130321061946493215363926390213032109253215360922130321092532153539143919031 box18909_4_gram82_run0_eq (box18909_4_gram82_run32_eq)

def box18909_4_gram82 : Tree 12 := .close 43 0x6152653265916391213032102196619464936193926363526591639132106194659364936193215363929263925363912130321061946493215363926390213032109253215360922130321092532153539143919031
private theorem box18909_4_gram82_checked : box18909_4_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram81_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram82_run (by decide +kernel)

private def box18909_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram81_right.bind (run row18909Orientation.signs 26 0x43212130321042962196619491746493619392536392423163902130321074954395925321536092759154915391935195319031))).map Grid.toRows)
private def box18909_4_gram83_run0 : Option (Grid 12) := box18909_4_gram83_run0Rows.map Grid.ofRows
private theorem box18909_4_gram83_run0_eq : (box18909_4_gram81_right.bind (run row18909Orientation.signs 26 0x43212130321042962196619491746493619392536392423163902130321074954395925321536092759154915391935195319031)) = box18909_4_gram83_run0 := by decide +kernel

private theorem box18909_4_gram83_run : box18909_4_gram81_right.bind (run row18909Orientation.signs 26 0x43212130321042962196619491746493619392536392423163902130321074954395925321536092759154915391935195319031) = box18909_4_gram83_run0 :=
  box18909_4_gram83_run0_eq

def box18909_4_gram83 : Tree 12 := .close 26 0x43212130321042962196619491746493619392536392423163902130321074954395925321536092759154915391935195319031
private theorem box18909_4_gram83_checked : box18909_4_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram81_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram83_run (by decide +kernel)

def box18909_4_gram81 : Tree 12 := .split 3 0x439590549253 1 9 (108447921822381) box18909_4_gram82 box18909_4_gram83
private theorem box18909_4_gram81_checked : box18909_4_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram77_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram81_run box18909_4_gram81_left_eq box18909_4_gram81_right_eq box18909_4_gram82_checked box18909_4_gram83_checked

def box18909_4_gram77 : Tree 12 := .split 8 0x91747495759154919174749575915491 3 9 (-49334237880390) box18909_4_gram78 box18909_4_gram81
private theorem box18909_4_gram77_checked : box18909_4_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram77_run box18909_4_gram77_left_eq box18909_4_gram77_right_eq box18909_4_gram78_checked box18909_4_gram81_checked

def box18909_4_gram75 : Tree 12 := .split 4 0x9051917493519531 5 9 (15832048779437) box18909_4_gram76 box18909_4_gram77
theorem box18909_4_gram75_checked : box18909_4_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram75_run box18909_4_gram75_left_eq box18909_4_gram75_right_eq box18909_4_gram76_checked box18909_4_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
