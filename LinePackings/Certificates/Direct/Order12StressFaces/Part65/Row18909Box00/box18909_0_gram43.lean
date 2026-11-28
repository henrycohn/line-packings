module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram17_right.bind (run row18909Orientation.signs 4 0x9062925393519531))).map Grid.toRows)
private def box18909_0_gram43_run0 : Option (Grid 12) := box18909_0_gram43_run0Rows.map Grid.ofRows
private theorem box18909_0_gram43_run0_eq : (box18909_0_gram17_right.bind (run row18909Orientation.signs 4 0x9062925393519531)) = box18909_0_gram43_run0 := by decide +kernel

private theorem box18909_0_gram43_run : box18909_0_gram17_right.bind (run row18909Orientation.signs 4 0x9062925393519531) = box18909_0_gram43_run0 :=
  box18909_0_gram43_run0_eq

private def box18909_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram43_run0 0 0 5 9 (7708421531751) false).map Grid.toRows)
private def box18909_0_gram43_left : Option (Grid 12) := box18909_0_gram43_leftRows.map Grid.ofRows
private theorem box18909_0_gram43_left_eq : splitChild? row18909Orientation.signs box18909_0_gram43_run0 0 0 5 9 (7708421531751) false = box18909_0_gram43_left := by decide +kernel

private def box18909_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram43_run0 0 0 5 9 (7708421531751) true).map Grid.toRows)
private def box18909_0_gram43_right : Option (Grid 12) := box18909_0_gram43_rightRows.map Grid.ofRows
private theorem box18909_0_gram43_right_eq : splitChild? row18909Orientation.signs box18909_0_gram43_run0 0 0 5 9 (7708421531751) true = box18909_0_gram43_right := by decide +kernel

private def box18909_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram43_left.bind (run row18909Orientation.signs 26 0x53626391539132109375659461946493915321536392549153919531639043959375905492539153759154915391903191539351))).map Grid.toRows)
private def box18909_0_gram44_run0 : Option (Grid 12) := box18909_0_gram44_run0Rows.map Grid.ofRows
private theorem box18909_0_gram44_run0_eq : (box18909_0_gram43_left.bind (run row18909Orientation.signs 26 0x53626391539132109375659461946493915321536392549153919531639043959375905492539153759154915391903191539351)) = box18909_0_gram44_run0 := by decide +kernel

private theorem box18909_0_gram44_run : box18909_0_gram43_left.bind (run row18909Orientation.signs 26 0x53626391539132109375659461946493915321536392549153919531639043959375905492539153759154915391903191539351) = box18909_0_gram44_run0 :=
  box18909_0_gram44_run0_eq

def box18909_0_gram44 : Tree 12 := .close 26 0x53626391539132109375659461946493915321536392549153919531639043959375905492539153759154915391903191539351
private theorem box18909_0_gram44_checked : box18909_0_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram44_run (by decide +kernel)

private def box18909_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram43_right.bind (run row18909Orientation.signs 2 0x54919174))).map Grid.toRows)
private def box18909_0_gram45_run0 : Option (Grid 12) := box18909_0_gram45_run0Rows.map Grid.ofRows
private theorem box18909_0_gram45_run0_eq : (box18909_0_gram43_right.bind (run row18909Orientation.signs 2 0x54919174)) = box18909_0_gram45_run0 := by decide +kernel

private theorem box18909_0_gram45_run : box18909_0_gram43_right.bind (run row18909Orientation.signs 2 0x54919174) = box18909_0_gram45_run0 :=
  box18909_0_gram45_run0_eq

private def box18909_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram45_run0 0 0 3 9 (-47102730116435) false).map Grid.toRows)
private def box18909_0_gram45_left : Option (Grid 12) := box18909_0_gram45_leftRows.map Grid.ofRows
private theorem box18909_0_gram45_left_eq : splitChild? row18909Orientation.signs box18909_0_gram45_run0 0 0 3 9 (-47102730116435) false = box18909_0_gram45_left := by decide +kernel

private def box18909_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram45_run0 0 0 3 9 (-47102730116435) true).map Grid.toRows)
private def box18909_0_gram45_right : Option (Grid 12) := box18909_0_gram45_rightRows.map Grid.ofRows
private theorem box18909_0_gram45_right_eq : splitChild? row18909Orientation.signs box18909_0_gram45_run0 0 0 3 9 (-47102730116435) true = box18909_0_gram45_right := by decide +kernel

private def box18909_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram45_left.bind (run row18909Orientation.signs 5 0x85414395819392539153))).map Grid.toRows)
private def box18909_0_gram46_run0 : Option (Grid 12) := box18909_0_gram46_run0Rows.map Grid.ofRows
private theorem box18909_0_gram46_run0_eq : (box18909_0_gram45_left.bind (run row18909Orientation.signs 5 0x85414395819392539153)) = box18909_0_gram46_run0 := by decide +kernel

private theorem box18909_0_gram46_run : box18909_0_gram45_left.bind (run row18909Orientation.signs 5 0x85414395819392539153) = box18909_0_gram46_run0 :=
  box18909_0_gram46_run0_eq

private def box18909_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram46_run0 0 0 1 9 (101339733391348) false).map Grid.toRows)
private def box18909_0_gram46_left : Option (Grid 12) := box18909_0_gram46_leftRows.map Grid.ofRows
private theorem box18909_0_gram46_left_eq : splitChild? row18909Orientation.signs box18909_0_gram46_run0 0 0 1 9 (101339733391348) false = box18909_0_gram46_left := by decide +kernel

private def box18909_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram46_run0 0 0 1 9 (101339733391348) true).map Grid.toRows)
private def box18909_0_gram46_right : Option (Grid 12) := box18909_0_gram46_rightRows.map Grid.ofRows
private theorem box18909_0_gram46_right_eq : splitChild? row18909Orientation.signs box18909_0_gram46_run0 0 0 1 9 (101339733391348) true = box18909_0_gram46_right := by decide +kernel

private def box18909_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram46_left.bind (run row18909Orientation.signs 17 0x65326591639161946493619363924351639032109253215360925491539190519031))).map Grid.toRows)
private def box18909_0_gram47_run0 : Option (Grid 12) := box18909_0_gram47_run0Rows.map Grid.ofRows
private theorem box18909_0_gram47_run0_eq : (box18909_0_gram46_left.bind (run row18909Orientation.signs 17 0x65326591639161946493619363924351639032109253215360925491539190519031)) = box18909_0_gram47_run0 := by decide +kernel

private theorem box18909_0_gram47_run : box18909_0_gram46_left.bind (run row18909Orientation.signs 17 0x65326591639161946493619363924351639032109253215360925491539190519031) = box18909_0_gram47_run0 :=
  box18909_0_gram47_run0_eq

def box18909_0_gram47 : Tree 12 := .close 17 0x65326591639161946493619363924351639032109253215360925491539190519031
private theorem box18909_0_gram47_checked : box18909_0_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram47_run (by decide +kernel)

private def box18909_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram46_right.bind (run row18909Orientation.signs 15 0x43a8a895a495a3954395a975859375939853854354915391439193519531))).map Grid.toRows)
private def box18909_0_gram48_run0 : Option (Grid 12) := box18909_0_gram48_run0Rows.map Grid.ofRows
private theorem box18909_0_gram48_run0_eq : (box18909_0_gram46_right.bind (run row18909Orientation.signs 15 0x43a8a895a495a3954395a975859375939853854354915391439193519531)) = box18909_0_gram48_run0 := by decide +kernel

private theorem box18909_0_gram48_run : box18909_0_gram46_right.bind (run row18909Orientation.signs 15 0x43a8a895a495a3954395a975859375939853854354915391439193519531) = box18909_0_gram48_run0 :=
  box18909_0_gram48_run0_eq

def box18909_0_gram48 : Tree 12 := .close 15 0x43a8a895a495a3954395a975859375939853854354915391439193519531
private theorem box18909_0_gram48_checked : box18909_0_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram48_run (by decide +kernel)

def box18909_0_gram46 : Tree 12 := .split 5 0x85414395819392539153 1 9 (101339733391348) box18909_0_gram47 box18909_0_gram48
private theorem box18909_0_gram46_checked : box18909_0_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram46_run box18909_0_gram46_left_eq box18909_0_gram46_right_eq box18909_0_gram47_checked box18909_0_gram48_checked

private def box18909_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram45_right.bind (run row18909Orientation.signs 12 0x917474955491917474955491917474955491917474957593))).map Grid.toRows)
private def box18909_0_gram49_run0 : Option (Grid 12) := box18909_0_gram49_run0Rows.map Grid.ofRows
private theorem box18909_0_gram49_run0_eq : (box18909_0_gram45_right.bind (run row18909Orientation.signs 12 0x917474955491917474955491917474955491917474957593)) = box18909_0_gram49_run0 := by decide +kernel

private theorem box18909_0_gram49_run : box18909_0_gram45_right.bind (run row18909Orientation.signs 12 0x917474955491917474955491917474955491917474957593) = box18909_0_gram49_run0 :=
  box18909_0_gram49_run0_eq

private def box18909_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram49_run0 0 0 1 9 (107915665885883) false).map Grid.toRows)
private def box18909_0_gram49_left : Option (Grid 12) := box18909_0_gram49_leftRows.map Grid.ofRows
private theorem box18909_0_gram49_left_eq : splitChild? row18909Orientation.signs box18909_0_gram49_run0 0 0 1 9 (107915665885883) false = box18909_0_gram49_left := by decide +kernel

private def box18909_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram49_run0 0 0 1 9 (107915665885883) true).map Grid.toRows)
private def box18909_0_gram49_right : Option (Grid 12) := box18909_0_gram49_rightRows.map Grid.ofRows
private theorem box18909_0_gram49_right_eq : splitChild? row18909Orientation.signs box18909_0_gram49_run0 0 0 1 9 (107915665885883) true = box18909_0_gram49_right := by decide +kernel

private def box18909_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram49_left.bind (run row18909Orientation.signs 21 0x312021966194649361939263635265916391659461946493619363926390439592536092549153919031))).map Grid.toRows)
private def box18909_0_gram50_run0 : Option (Grid 12) := box18909_0_gram50_run0Rows.map Grid.ofRows
private theorem box18909_0_gram50_run0_eq : (box18909_0_gram49_left.bind (run row18909Orientation.signs 21 0x312021966194649361939263635265916391659461946493619363926390439592536092549153919031)) = box18909_0_gram50_run0 := by decide +kernel

private theorem box18909_0_gram50_run : box18909_0_gram49_left.bind (run row18909Orientation.signs 21 0x312021966194649361939263635265916391659461946493619363926390439592536092549153919031) = box18909_0_gram50_run0 :=
  box18909_0_gram50_run0_eq

def box18909_0_gram50 : Tree 12 := .close 21 0x312021966194649361939263635265916391659461946493619363926390439592536092549153919031
private theorem box18909_0_gram50_checked : box18909_0_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram49_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram50_run (by decide +kernel)

private def box18909_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram49_right.bind (run row18909Orientation.signs 31 0x4321213032104296219643956194917464936193925363925491539142316390213032107495439591749054925321537591749154915391935195319031))).map Grid.toRows)
private def box18909_0_gram51_run0 : Option (Grid 12) := box18909_0_gram51_run0Rows.map Grid.ofRows
private theorem box18909_0_gram51_run0_eq : (box18909_0_gram49_right.bind (run row18909Orientation.signs 31 0x4321213032104296219643956194917464936193925363925491539142316390213032107495439591749054925321537591749154915391935195319031)) = box18909_0_gram51_run0 := by decide +kernel

private theorem box18909_0_gram51_run : box18909_0_gram49_right.bind (run row18909Orientation.signs 31 0x4321213032104296219643956194917464936193925363925491539142316390213032107495439591749054925321537591749154915391935195319031) = box18909_0_gram51_run0 :=
  box18909_0_gram51_run0_eq

def box18909_0_gram51 : Tree 12 := .close 31 0x4321213032104296219643956194917464936193925363925491539142316390213032107495439591749054925321537591749154915391935195319031
private theorem box18909_0_gram51_checked : box18909_0_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram51_run (by decide +kernel)

def box18909_0_gram49 : Tree 12 := .split 12 0x917474955491917474955491917474955491917474957593 1 9 (107915665885883) box18909_0_gram50 box18909_0_gram51
private theorem box18909_0_gram49_checked : box18909_0_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram49_run box18909_0_gram49_left_eq box18909_0_gram49_right_eq box18909_0_gram50_checked box18909_0_gram51_checked

def box18909_0_gram45 : Tree 12 := .split 2 0x54919174 3 9 (-47102730116435) box18909_0_gram46 box18909_0_gram49
private theorem box18909_0_gram45_checked : box18909_0_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram45_run box18909_0_gram45_left_eq box18909_0_gram45_right_eq box18909_0_gram46_checked box18909_0_gram49_checked

def box18909_0_gram43 : Tree 12 := .split 4 0x9062925393519531 5 9 (7708421531751) box18909_0_gram44 box18909_0_gram45
theorem box18909_0_gram43_checked : box18909_0_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram43_run box18909_0_gram43_left_eq box18909_0_gram43_right_eq box18909_0_gram44_checked box18909_0_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
