module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram234_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram266_run0 : Option (Grid 12) := box30328_29_gram266_run0Rows.map Grid.ofRows
private theorem box30328_29_gram266_run0_eq : (box30328_29_gram234_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram266_run0 := by decide +kernel

private theorem box30328_29_gram266_run : box30328_29_gram234_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram266_run0 :=
  box30328_29_gram266_run0_eq

private def box30328_29_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram266_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram266_left : Option (Grid 12) := box30328_29_gram266_leftRows.map Grid.ofRows
private theorem box30328_29_gram266_left_eq : splitChild? row30328Orientation.signs box30328_29_gram266_run0 0 0 0 5 (141828560338006) false = box30328_29_gram266_left := by decide +kernel

private def box30328_29_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram266_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram266_right : Option (Grid 12) := box30328_29_gram266_rightRows.map Grid.ofRows
private theorem box30328_29_gram266_right_eq : splitChild? row30328Orientation.signs box30328_29_gram266_run0 0 0 0 5 (141828560338006) true = box30328_29_gram266_right := by decide +kernel

private def box30328_29_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram266_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150))).map Grid.toRows)
private def box30328_29_gram267_run0 : Option (Grid 12) := box30328_29_gram267_run0Rows.map Grid.ofRows
private theorem box30328_29_gram267_run0_eq : (box30328_29_gram266_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150)) = box30328_29_gram267_run0 := by decide +kernel

private theorem box30328_29_gram267_run : box30328_29_gram266_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150) = box30328_29_gram267_run0 :=
  box30328_29_gram267_run0_eq

private def box30328_29_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram267_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
private def box30328_29_gram267_left : Option (Grid 12) := box30328_29_gram267_leftRows.map Grid.ofRows
private theorem box30328_29_gram267_left_eq : splitChild? row30328Orientation.signs box30328_29_gram267_run0 0 0 0 7 (51827411798673) false = box30328_29_gram267_left := by decide +kernel

private def box30328_29_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram267_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
private def box30328_29_gram267_right : Option (Grid 12) := box30328_29_gram267_rightRows.map Grid.ofRows
private theorem box30328_29_gram267_right_eq : splitChild? row30328Orientation.signs box30328_29_gram267_run0 0 0 0 7 (51827411798673) true = box30328_29_gram267_right := by decide +kernel

private def box30328_29_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram267_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210))).map Grid.toRows)
private def box30328_29_gram268_run0 : Option (Grid 12) := box30328_29_gram268_run0Rows.map Grid.ofRows
private theorem box30328_29_gram268_run0_eq : (box30328_29_gram267_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210)) = box30328_29_gram268_run0 := by decide +kernel

private theorem box30328_29_gram268_run : box30328_29_gram267_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210) = box30328_29_gram268_run0 :=
  box30328_29_gram268_run0_eq

def box30328_29_gram268 : Tree 12 := .close 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210
private theorem box30328_29_gram268_checked : box30328_29_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram268_run (by decide +kernel)

private theorem box30328_29_gram269_run : box30328_29_gram267_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram267_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram267_right

private def box30328_29_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram267_right 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram269_left : Option (Grid 12) := box30328_29_gram269_leftRows.map Grid.ofRows
private theorem box30328_29_gram269_left_eq : splitChild? row30328Orientation.signs box30328_29_gram267_right 0 0 5 7 (-149416916714766) false = box30328_29_gram269_left := by decide +kernel

private def box30328_29_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram267_right 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram269_right : Option (Grid 12) := box30328_29_gram269_rightRows.map Grid.ofRows
private theorem box30328_29_gram269_right_eq : splitChild? row30328Orientation.signs box30328_29_gram267_right 0 0 5 7 (-149416916714766) true = box30328_29_gram269_right := by decide +kernel

private def box30328_29_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram269_left.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram270_run0 : Option (Grid 12) := box30328_29_gram270_run0Rows.map Grid.ofRows
private theorem box30328_29_gram270_run0_eq : (box30328_29_gram269_left.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75)) = box30328_29_gram270_run0 := by decide +kernel

private theorem box30328_29_gram270_run : box30328_29_gram269_left.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75) = box30328_29_gram270_run0 :=
  box30328_29_gram270_run0_eq

def box30328_29_gram270 : Tree 12 := .close 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75
private theorem box30328_29_gram270_checked : box30328_29_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram270_run (by decide +kernel)

private def box30328_29_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram269_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram271_run0 : Option (Grid 12) := box30328_29_gram271_run0Rows.map Grid.ofRows
private theorem box30328_29_gram271_run0_eq : (box30328_29_gram269_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_29_gram271_run0 := by decide +kernel

private theorem box30328_29_gram271_run : box30328_29_gram269_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_29_gram271_run0 :=
  box30328_29_gram271_run0_eq

def box30328_29_gram271 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_29_gram271_checked : box30328_29_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram271_run (by decide +kernel)

def box30328_29_gram269 : Tree 12 := .split 0 0x0 5 7 (-149416916714766) box30328_29_gram270 box30328_29_gram271
private theorem box30328_29_gram269_checked : box30328_29_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram269_run box30328_29_gram269_left_eq box30328_29_gram269_right_eq box30328_29_gram270_checked box30328_29_gram271_checked

def box30328_29_gram267 : Tree 12 := .split 6 0x72a0a0b57120b052a0512150 0 7 (51827411798673) box30328_29_gram268 box30328_29_gram269
private theorem box30328_29_gram267_checked : box30328_29_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram267_run box30328_29_gram267_left_eq box30328_29_gram267_right_eq box30328_29_gram268_checked box30328_29_gram269_checked

private def box30328_29_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram266_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram272_run0 : Option (Grid 12) := box30328_29_gram272_run0Rows.map Grid.ofRows
private theorem box30328_29_gram272_run0_eq : (box30328_29_gram266_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram272_run0 := by decide +kernel

private theorem box30328_29_gram272_run : box30328_29_gram266_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram272_run0 :=
  box30328_29_gram272_run0_eq

private def box30328_29_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram272_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
private def box30328_29_gram272_left : Option (Grid 12) := box30328_29_gram272_leftRows.map Grid.ofRows
private theorem box30328_29_gram272_left_eq : splitChild? row30328Orientation.signs box30328_29_gram272_run0 0 0 0 7 (51827411798673) false = box30328_29_gram272_left := by decide +kernel

private def box30328_29_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram272_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
private def box30328_29_gram272_right : Option (Grid 12) := box30328_29_gram272_rightRows.map Grid.ofRows
private theorem box30328_29_gram272_right_eq : splitChild? row30328Orientation.signs box30328_29_gram272_run0 0 0 0 7 (51827411798673) true = box30328_29_gram272_right := by decide +kernel

private theorem box30328_29_gram273_run : box30328_29_gram272_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram272_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram272_left

private def box30328_29_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram272_left 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram273_left : Option (Grid 12) := box30328_29_gram273_leftRows.map Grid.ofRows
private theorem box30328_29_gram273_left_eq : splitChild? row30328Orientation.signs box30328_29_gram272_left 0 0 5 7 (-149416916714766) false = box30328_29_gram273_left := by decide +kernel

private def box30328_29_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram272_left 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram273_right : Option (Grid 12) := box30328_29_gram273_rightRows.map Grid.ofRows
private theorem box30328_29_gram273_right_eq : splitChild? row30328Orientation.signs box30328_29_gram272_left 0 0 5 7 (-149416916714766) true = box30328_29_gram273_right := by decide +kernel

private def box30328_29_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram273_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram274_run0 : Option (Grid 12) := box30328_29_gram274_run0Rows.map Grid.ofRows
private theorem box30328_29_gram274_run0_eq : (box30328_29_gram273_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_29_gram274_run0 := by decide +kernel

private theorem box30328_29_gram274_run : box30328_29_gram273_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_29_gram274_run0 :=
  box30328_29_gram274_run0_eq

def box30328_29_gram274 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_29_gram274_checked : box30328_29_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram273_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram274_run (by decide +kernel)

private def box30328_29_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram273_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram275_run0 : Option (Grid 12) := box30328_29_gram275_run0Rows.map Grid.ofRows
private theorem box30328_29_gram275_run0_eq : (box30328_29_gram273_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_29_gram275_run0 := by decide +kernel

private theorem box30328_29_gram275_run : box30328_29_gram273_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_29_gram275_run0 :=
  box30328_29_gram275_run0_eq

def box30328_29_gram275 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_29_gram275_checked : box30328_29_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram273_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram275_run (by decide +kernel)

def box30328_29_gram273 : Tree 12 := .split 0 0x0 5 7 (-149416916714766) box30328_29_gram274 box30328_29_gram275
private theorem box30328_29_gram273_checked : box30328_29_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram272_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram273_run box30328_29_gram273_left_eq box30328_29_gram273_right_eq box30328_29_gram274_checked box30328_29_gram275_checked

private theorem box30328_29_gram276_run : box30328_29_gram272_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram272_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram272_right

private def box30328_29_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram272_right 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram276_left : Option (Grid 12) := box30328_29_gram276_leftRows.map Grid.ofRows
private theorem box30328_29_gram276_left_eq : splitChild? row30328Orientation.signs box30328_29_gram272_right 0 0 5 7 (-149416916714766) false = box30328_29_gram276_left := by decide +kernel

private def box30328_29_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram272_right 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram276_right : Option (Grid 12) := box30328_29_gram276_rightRows.map Grid.ofRows
private theorem box30328_29_gram276_right_eq : splitChild? row30328Orientation.signs box30328_29_gram272_right 0 0 5 7 (-149416916714766) true = box30328_29_gram276_right := by decide +kernel

private def box30328_29_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram276_left.bind (run row30328Orientation.signs 32 0x715050b770b5b075b052b271b071507171b072a0a270b1702170b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram277_run0 : Option (Grid 12) := box30328_29_gram277_run0Rows.map Grid.ofRows
private theorem box30328_29_gram277_run0_eq : (box30328_29_gram276_left.bind (run row30328Orientation.signs 32 0x715050b770b5b075b052b271b071507171b072a0a270b1702170b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_29_gram277_run0 := by decide +kernel

private def box30328_29_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram277_run0.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram277_run32 : Option (Grid 12) := box30328_29_gram277_run32Rows.map Grid.ofRows
private theorem box30328_29_gram277_run32_eq : (box30328_29_gram277_run0.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram277_run32 := by decide +kernel

private theorem box30328_29_gram277_run : box30328_29_gram276_left.bind (run row30328Orientation.signs 33 0x715050b770b5b075b052b271b071507171b072a0a270b1702170b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_29_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x715050b770b5b075b052b271b071507171b072a0a270b1702170b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_29_gram277_run0_eq (box30328_29_gram277_run32_eq)

def box30328_29_gram277 : Tree 12 := .close 33 0x715050b770b5b075b052b271b071507171b072a0a270b1702170b0a772b571a5a172b052b271a051a1b071b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_29_gram277_checked : box30328_29_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram276_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram277_run (by decide +kernel)

private def box30328_29_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram276_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75))).map Grid.toRows)
private def box30328_29_gram278_run0 : Option (Grid 12) := box30328_29_gram278_run0Rows.map Grid.ofRows
private theorem box30328_29_gram278_run0_eq : (box30328_29_gram276_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75)) = box30328_29_gram278_run0 := by decide +kernel

private theorem box30328_29_gram278_run : box30328_29_gram276_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75) = box30328_29_gram278_run0 :=
  box30328_29_gram278_run0_eq

def box30328_29_gram278 : Tree 12 := .close 10 0x70a5a075a051a120a0b7b052a051b2a6a6b5ba75
private theorem box30328_29_gram278_checked : box30328_29_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram278_run (by decide +kernel)

def box30328_29_gram276 : Tree 12 := .split 0 0x0 5 7 (-149416916714766) box30328_29_gram277 box30328_29_gram278
private theorem box30328_29_gram276_checked : box30328_29_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram272_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram276_run box30328_29_gram276_left_eq box30328_29_gram276_right_eq box30328_29_gram277_checked box30328_29_gram278_checked

def box30328_29_gram272 : Tree 12 := .split 1 0x2150 0 7 (51827411798673) box30328_29_gram273 box30328_29_gram276
private theorem box30328_29_gram272_checked : box30328_29_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram272_run box30328_29_gram272_left_eq box30328_29_gram272_right_eq box30328_29_gram273_checked box30328_29_gram276_checked

def box30328_29_gram266 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (141828560338006) box30328_29_gram267 box30328_29_gram272
theorem box30328_29_gram266_checked : box30328_29_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram266_run box30328_29_gram266_left_eq box30328_29_gram266_right_eq box30328_29_gram267_checked box30328_29_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
