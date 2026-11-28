module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram21_right.bind (run row18909Orientation.signs 5 0x91747491917493519531))).map Grid.toRows)
private def box18909_3_gram73_run0 : Option (Grid 12) := box18909_3_gram73_run0Rows.map Grid.ofRows
private theorem box18909_3_gram73_run0_eq : (box18909_3_gram21_right.bind (run row18909Orientation.signs 5 0x91747491917493519531)) = box18909_3_gram73_run0 := by decide +kernel

private theorem box18909_3_gram73_run : box18909_3_gram21_right.bind (run row18909Orientation.signs 5 0x91747491917493519531) = box18909_3_gram73_run0 :=
  box18909_3_gram73_run0_eq

private def box18909_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram73_run0 0 0 5 9 (13767281003394) false).map Grid.toRows)
private def box18909_3_gram73_left : Option (Grid 12) := box18909_3_gram73_leftRows.map Grid.ofRows
private theorem box18909_3_gram73_left_eq : splitChild? row18909Orientation.signs box18909_3_gram73_run0 0 0 5 9 (13767281003394) false = box18909_3_gram73_left := by decide +kernel

private def box18909_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram73_run0 0 0 5 9 (13767281003394) true).map Grid.toRows)
private def box18909_3_gram73_right : Option (Grid 12) := box18909_3_gram73_rightRows.map Grid.ofRows
private theorem box18909_3_gram73_right_eq : splitChild? row18909Orientation.signs box18909_3_gram73_run0 0 0 5 9 (13767281003394) true = box18909_3_gram73_right := by decide +kernel

private def box18909_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram73_left.bind (run row18909Orientation.signs 32 0x21966194649361939263915353626352639121303210659461946493915321536392549153916390213032104395925391532153609254915391903121303210925391532153539193519051))).map Grid.toRows)
private def box18909_3_gram74_run0 : Option (Grid 12) := box18909_3_gram74_run0Rows.map Grid.ofRows
private theorem box18909_3_gram74_run0_eq : (box18909_3_gram73_left.bind (run row18909Orientation.signs 32 0x21966194649361939263915353626352639121303210659461946493915321536392549153916390213032104395925391532153609254915391903121303210925391532153539193519051)) = box18909_3_gram74_run0 := by decide +kernel

private def box18909_3_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram74_run0.bind (run row18909Orientation.signs 6 0x219661946493619392639153))).map Grid.toRows)
private def box18909_3_gram74_run32 : Option (Grid 12) := box18909_3_gram74_run32Rows.map Grid.ofRows
private theorem box18909_3_gram74_run32_eq : (box18909_3_gram74_run0.bind (run row18909Orientation.signs 6 0x219661946493619392639153)) = box18909_3_gram74_run32 := by decide +kernel

private theorem box18909_3_gram74_run : box18909_3_gram73_left.bind (run row18909Orientation.signs 38 0x21966194649361939263915353626352639121303210659461946493915321536392549153916390213032104395925391532153609254915391903121303210925391532153539193519051) = box18909_3_gram74_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x21966194649361939263915353626352639121303210659461946493915321536392549153916390213032104395925391532153609254915391903121303210925391532153539193519051 box18909_3_gram74_run0_eq (box18909_3_gram74_run32_eq)

def box18909_3_gram74 : Tree 12 := .close 38 0x21966194649361939263915353626352639121303210659461946493915321536392549153916390213032104395925391532153609254915391903121303210925391532153539193519051
private theorem box18909_3_gram74_checked : box18909_3_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram73_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram74_run (by decide +kernel)

private def box18909_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram73_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_3_gram75_run0 : Option (Grid 12) := box18909_3_gram75_run0Rows.map Grid.ofRows
private theorem box18909_3_gram75_run0_eq : (box18909_3_gram73_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_3_gram75_run0 := by decide +kernel

private theorem box18909_3_gram75_run : box18909_3_gram73_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_3_gram75_run0 :=
  box18909_3_gram75_run0_eq

private def box18909_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram75_run0 0 0 3 9 (-48767655007697) false).map Grid.toRows)
private def box18909_3_gram75_left : Option (Grid 12) := box18909_3_gram75_leftRows.map Grid.ofRows
private theorem box18909_3_gram75_left_eq : splitChild? row18909Orientation.signs box18909_3_gram75_run0 0 0 3 9 (-48767655007697) false = box18909_3_gram75_left := by decide +kernel

private def box18909_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram75_run0 0 0 3 9 (-48767655007697) true).map Grid.toRows)
private def box18909_3_gram75_right : Option (Grid 12) := box18909_3_gram75_rightRows.map Grid.ofRows
private theorem box18909_3_gram75_right_eq : splitChild? row18909Orientation.signs box18909_3_gram75_run0 0 0 3 9 (-48767655007697) true = box18909_3_gram75_right := by decide +kernel

private def box18909_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram75_left.bind (run row18909Orientation.signs 10 0x9253215353915031321091532153539191535391))).map Grid.toRows)
private def box18909_3_gram76_run0 : Option (Grid 12) := box18909_3_gram76_run0Rows.map Grid.ofRows
private theorem box18909_3_gram76_run0_eq : (box18909_3_gram75_left.bind (run row18909Orientation.signs 10 0x9253215353915031321091532153539191535391)) = box18909_3_gram76_run0 := by decide +kernel

private theorem box18909_3_gram76_run : box18909_3_gram75_left.bind (run row18909Orientation.signs 10 0x9253215353915031321091532153539191535391) = box18909_3_gram76_run0 :=
  box18909_3_gram76_run0_eq

private def box18909_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram76_run0 0 0 1 9 (103368995708209) false).map Grid.toRows)
private def box18909_3_gram76_left : Option (Grid 12) := box18909_3_gram76_leftRows.map Grid.ofRows
private theorem box18909_3_gram76_left_eq : splitChild? row18909Orientation.signs box18909_3_gram76_run0 0 0 1 9 (103368995708209) false = box18909_3_gram76_left := by decide +kernel

private def box18909_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram76_run0 0 0 1 9 (103368995708209) true).map Grid.toRows)
private def box18909_3_gram76_right : Option (Grid 12) := box18909_3_gram76_rightRows.map Grid.ofRows
private theorem box18909_3_gram76_right_eq : splitChild? row18909Orientation.signs box18909_3_gram76_run0 0 0 1 9 (103368995708209) true = box18909_3_gram76_right := by decide +kernel

private def box18909_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram76_left.bind (run row18909Orientation.signs 24 0x654353626352653265916391619464936193639243515431639032109253215360925491539143919051903121303210))).map Grid.toRows)
private def box18909_3_gram77_run0 : Option (Grid 12) := box18909_3_gram77_run0Rows.map Grid.ofRows
private theorem box18909_3_gram77_run0_eq : (box18909_3_gram76_left.bind (run row18909Orientation.signs 24 0x654353626352653265916391619464936193639243515431639032109253215360925491539143919051903121303210)) = box18909_3_gram77_run0 := by decide +kernel

private theorem box18909_3_gram77_run : box18909_3_gram76_left.bind (run row18909Orientation.signs 24 0x654353626352653265916391619464936193639243515431639032109253215360925491539143919051903121303210) = box18909_3_gram77_run0 :=
  box18909_3_gram77_run0_eq

def box18909_3_gram77 : Tree 12 := .close 24 0x654353626352653265916391619464936193639243515431639032109253215360925491539143919051903121303210
private theorem box18909_3_gram77_checked : box18909_3_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram76_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram77_run (by decide +kernel)

private def box18909_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram76_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_3_gram78_run0 : Option (Grid 12) := box18909_3_gram78_run0Rows.map Grid.ofRows
private theorem box18909_3_gram78_run0_eq : (box18909_3_gram76_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_3_gram78_run0 := by decide +kernel

private theorem box18909_3_gram78_run : box18909_3_gram76_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_3_gram78_run0 :=
  box18909_3_gram78_run0_eq

def box18909_3_gram78 : Tree 12 := .close 1 0x9531
private theorem box18909_3_gram78_checked : box18909_3_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram76_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram78_run (by decide +kernel)

def box18909_3_gram76 : Tree 12 := .split 10 0x9253215353915031321091532153539191535391 1 9 (103368995708209) box18909_3_gram77 box18909_3_gram78
private theorem box18909_3_gram76_checked : box18909_3_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram75_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram76_run box18909_3_gram76_left_eq box18909_3_gram76_right_eq box18909_3_gram77_checked box18909_3_gram78_checked

private def box18909_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram75_right.bind (run row18909Orientation.signs 6 0x917474954395759392535491))).map Grid.toRows)
private def box18909_3_gram79_run0 : Option (Grid 12) := box18909_3_gram79_run0Rows.map Grid.ofRows
private theorem box18909_3_gram79_run0_eq : (box18909_3_gram75_right.bind (run row18909Orientation.signs 6 0x917474954395759392535491)) = box18909_3_gram79_run0 := by decide +kernel

private theorem box18909_3_gram79_run : box18909_3_gram75_right.bind (run row18909Orientation.signs 6 0x917474954395759392535491) = box18909_3_gram79_run0 :=
  box18909_3_gram79_run0_eq

private def box18909_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram79_run0 0 0 1 9 (108338615252083) false).map Grid.toRows)
private def box18909_3_gram79_left : Option (Grid 12) := box18909_3_gram79_leftRows.map Grid.ofRows
private theorem box18909_3_gram79_left_eq : splitChild? row18909Orientation.signs box18909_3_gram79_run0 0 0 1 9 (108338615252083) false = box18909_3_gram79_left := by decide +kernel

private def box18909_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram79_run0 0 0 1 9 (108338615252083) true).map Grid.toRows)
private def box18909_3_gram79_right : Option (Grid 12) := box18909_3_gram79_rightRows.map Grid.ofRows
private theorem box18909_3_gram79_right_eq : splitChild? row18909Orientation.signs box18909_3_gram79_run0 0 0 1 9 (108338615252083) true = box18909_3_gram79_right := by decide +kernel

private def box18909_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram79_left.bind (run row18909Orientation.signs 32 0x432121303210429621966194649361939263635265916391321061946593649361932153639292639253639142312130321061946493215363926390213092536092539143919031))).map Grid.toRows)
private def box18909_3_gram80_run0 : Option (Grid 12) := box18909_3_gram80_run0Rows.map Grid.ofRows
private theorem box18909_3_gram80_run0_eq : (box18909_3_gram79_left.bind (run row18909Orientation.signs 32 0x432121303210429621966194649361939263635265916391321061946593649361932153639292639253639142312130321061946493215363926390213092536092539143919031)) = box18909_3_gram80_run0 := by decide +kernel

private def box18909_3_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram80_run0.bind (run row18909Orientation.signs 4 0x4321213032104296))).map Grid.toRows)
private def box18909_3_gram80_run32 : Option (Grid 12) := box18909_3_gram80_run32Rows.map Grid.ofRows
private theorem box18909_3_gram80_run32_eq : (box18909_3_gram80_run0.bind (run row18909Orientation.signs 4 0x4321213032104296)) = box18909_3_gram80_run32 := by decide +kernel

private theorem box18909_3_gram80_run : box18909_3_gram79_left.bind (run row18909Orientation.signs 36 0x432121303210429621966194649361939263635265916391321061946593649361932153639292639253639142312130321061946493215363926390213092536092539143919031) = box18909_3_gram80_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x432121303210429621966194649361939263635265916391321061946593649361932153639292639253639142312130321061946493215363926390213092536092539143919031 box18909_3_gram80_run0_eq (box18909_3_gram80_run32_eq)

def box18909_3_gram80 : Tree 12 := .close 36 0x432121303210429621966194649361939263635265916391321061946593649361932153639292639253639142312130321061946493215363926390213092536092539143919031
private theorem box18909_3_gram80_checked : box18909_3_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram79_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram80_run (by decide +kernel)

private def box18909_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram79_right.bind (run row18909Orientation.signs 25 0x4321213032104296219661949174649361936392423163903210749543959054925321536092759154915391935195319031))).map Grid.toRows)
private def box18909_3_gram81_run0 : Option (Grid 12) := box18909_3_gram81_run0Rows.map Grid.ofRows
private theorem box18909_3_gram81_run0_eq : (box18909_3_gram79_right.bind (run row18909Orientation.signs 25 0x4321213032104296219661949174649361936392423163903210749543959054925321536092759154915391935195319031)) = box18909_3_gram81_run0 := by decide +kernel

private theorem box18909_3_gram81_run : box18909_3_gram79_right.bind (run row18909Orientation.signs 25 0x4321213032104296219661949174649361936392423163903210749543959054925321536092759154915391935195319031) = box18909_3_gram81_run0 :=
  box18909_3_gram81_run0_eq

def box18909_3_gram81 : Tree 12 := .close 25 0x4321213032104296219661949174649361936392423163903210749543959054925321536092759154915391935195319031
private theorem box18909_3_gram81_checked : box18909_3_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram79_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram81_run (by decide +kernel)

def box18909_3_gram79 : Tree 12 := .split 6 0x917474954395759392535491 1 9 (108338615252083) box18909_3_gram80 box18909_3_gram81
private theorem box18909_3_gram79_checked : box18909_3_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram75_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram79_run box18909_3_gram79_left_eq box18909_3_gram79_right_eq box18909_3_gram80_checked box18909_3_gram81_checked

def box18909_3_gram75 : Tree 12 := .split 1 0x9051 3 9 (-48767655007697) box18909_3_gram76 box18909_3_gram79
private theorem box18909_3_gram75_checked : box18909_3_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram75_run box18909_3_gram75_left_eq box18909_3_gram75_right_eq box18909_3_gram76_checked box18909_3_gram79_checked

def box18909_3_gram73 : Tree 12 := .split 5 0x91747491917493519531 5 9 (13767281003394) box18909_3_gram74 box18909_3_gram75
theorem box18909_3_gram73_checked : box18909_3_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram73_run box18909_3_gram73_left_eq box18909_3_gram73_right_eq box18909_3_gram74_checked box18909_3_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
