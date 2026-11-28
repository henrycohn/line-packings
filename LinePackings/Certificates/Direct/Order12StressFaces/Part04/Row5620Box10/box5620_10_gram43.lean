module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram42_left.bind (run row5620Orientation.signs 8 0x40314391926191737163a063a697a3977693))).map Grid.toRows)
private def box5620_10_gram43_run0 : Option (Grid 12) := box5620_10_gram43_run0Rows.map Grid.ofRows
private theorem box5620_10_gram43_run0_eq : (box5620_10_gram42_left.bind (run row5620Orientation.signs 8 0x40314391926191737163a063a697a3977693)) = box5620_10_gram43_run0 := by decide +kernel

private def box5620_10_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram43_run0.bind (run row5620Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5620_10_gram43_run8 : Option (Grid 12) := box5620_10_gram43_run8Rows.map Grid.ofRows
private theorem box5620_10_gram43_run8_eq : (box5620_10_gram43_run0.bind (run row5620Orientation.signs 1 0x4031)) = box5620_10_gram43_run8 := by decide +kernel

private theorem box5620_10_gram43_run : box5620_10_gram42_left.bind (run row5620Orientation.signs 9 0x40314391926191737163a063a697a3977693) = box5620_10_gram43_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x40314391926191737163a063a697a3977693 box5620_10_gram43_run0_eq (box5620_10_gram43_run8_eq)

private def box5620_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram43_run8 0 0 7 9 (-139059443395828) false).map Grid.toRows)
private def box5620_10_gram43_left : Option (Grid 12) := box5620_10_gram43_leftRows.map Grid.ofRows
private theorem box5620_10_gram43_left_eq : splitChild? row5620Orientation.signs box5620_10_gram43_run8 0 0 7 9 (-139059443395828) false = box5620_10_gram43_left := by decide +kernel

private def box5620_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram43_run8 0 0 7 9 (-139059443395828) true).map Grid.toRows)
private def box5620_10_gram43_right : Option (Grid 12) := box5620_10_gram43_rightRows.map Grid.ofRows
private theorem box5620_10_gram43_right_eq : splitChild? row5620Orientation.signs box5620_10_gram43_run8 0 0 7 9 (-139059443395828) true = box5620_10_gram43_right := by decide +kernel

private theorem box5620_10_gram44_run : box5620_10_gram43_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram43_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram43_left

private def box5620_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram43_left 0 0 3 9 (-188122396368742) false).map Grid.toRows)
private def box5620_10_gram44_left : Option (Grid 12) := box5620_10_gram44_leftRows.map Grid.ofRows
private theorem box5620_10_gram44_left_eq : splitChild? row5620Orientation.signs box5620_10_gram43_left 0 0 3 9 (-188122396368742) false = box5620_10_gram44_left := by decide +kernel

private def box5620_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram43_left 0 0 3 9 (-188122396368742) true).map Grid.toRows)
private def box5620_10_gram44_right : Option (Grid 12) := box5620_10_gram44_rightRows.map Grid.ofRows
private theorem box5620_10_gram44_right_eq : splitChild? row5620Orientation.signs box5620_10_gram43_left 0 0 3 9 (-188122396368742) true = box5620_10_gram44_right := by decide +kernel

private def box5620_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram44_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram45_run0 : Option (Grid 12) := box5620_10_gram45_run0Rows.map Grid.ofRows
private theorem box5620_10_gram45_run0_eq : (box5620_10_gram44_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram45_run0 := by decide +kernel

private theorem box5620_10_gram45_run : box5620_10_gram44_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram45_run0 :=
  box5620_10_gram45_run0_eq

def box5620_10_gram45 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram45_checked : box5620_10_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram45_run (by decide +kernel)

private def box5620_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram44_right.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a9a176a19391737163506292612190a697a3977693609390639043))).map Grid.toRows)
private def box5620_10_gram46_run0 : Option (Grid 12) := box5620_10_gram46_run0Rows.map Grid.ofRows
private theorem box5620_10_gram46_run0_eq : (box5620_10_gram44_right.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a9a176a19391737163506292612190a697a3977693609390639043)) = box5620_10_gram46_run0 := by decide +kernel

private def box5620_10_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram46_run0.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a9a176a193917371635062))).map Grid.toRows)
private def box5620_10_gram46_run8 : Option (Grid 12) := box5620_10_gram46_run8Rows.map Grid.ofRows
private theorem box5620_10_gram46_run8_eq : (box5620_10_gram46_run0.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a9a176a193917371635062)) = box5620_10_gram46_run8 := by decide +kernel

private def box5620_10_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram46_run8.bind (run row5620Orientation.signs 4 0x92a5a29192619521))).map Grid.toRows)
private def box5620_10_gram46_run16 : Option (Grid 12) := box5620_10_gram46_run16Rows.map Grid.ofRows
private theorem box5620_10_gram46_run16_eq : (box5620_10_gram46_run8.bind (run row5620Orientation.signs 4 0x92a5a29192619521)) = box5620_10_gram46_run16 := by decide +kernel

private theorem box5620_10_gram46_run : box5620_10_gram44_right.bind (run row5620Orientation.signs 20 0x92a5a291926195212190512051a9a176a19391737163506292612190a697a3977693609390639043) = box5620_10_gram46_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x92a5a291926195212190512051a9a176a19391737163506292612190a697a3977693609390639043 box5620_10_gram46_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x92a5a291926195212190512051a9a176a193917371635062 box5620_10_gram46_run8_eq (box5620_10_gram46_run16_eq))

def box5620_10_gram46 : Tree 12 := .close 20 0x92a5a291926195212190512051a9a176a19391737163506292612190a697a3977693609390639043
private theorem box5620_10_gram46_checked : box5620_10_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram46_run (by decide +kernel)

def box5620_10_gram44 : Tree 12 := .split 0 0x0 3 9 (-188122396368742) box5620_10_gram45 box5620_10_gram46
private theorem box5620_10_gram44_checked : box5620_10_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram44_run box5620_10_gram44_left_eq box5620_10_gram44_right_eq box5620_10_gram45_checked box5620_10_gram46_checked

private theorem box5620_10_gram47_run : box5620_10_gram43_right.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram43_right :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram43_right

private def box5620_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram43_right 0 0 3 9 (-188122396368742) false).map Grid.toRows)
private def box5620_10_gram47_left : Option (Grid 12) := box5620_10_gram47_leftRows.map Grid.ofRows
private theorem box5620_10_gram47_left_eq : splitChild? row5620Orientation.signs box5620_10_gram43_right 0 0 3 9 (-188122396368742) false = box5620_10_gram47_left := by decide +kernel

private def box5620_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram43_right 0 0 3 9 (-188122396368742) true).map Grid.toRows)
private def box5620_10_gram47_right : Option (Grid 12) := box5620_10_gram47_rightRows.map Grid.ofRows
private theorem box5620_10_gram47_right_eq : splitChild? row5620Orientation.signs box5620_10_gram43_right 0 0 3 9 (-188122396368742) true = box5620_10_gram47_right := by decide +kernel

private def box5620_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram47_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram48_run0 : Option (Grid 12) := box5620_10_gram48_run0Rows.map Grid.ofRows
private theorem box5620_10_gram48_run0_eq : (box5620_10_gram47_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram48_run0 := by decide +kernel

private theorem box5620_10_gram48_run : box5620_10_gram47_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram48_run0 :=
  box5620_10_gram48_run0_eq

def box5620_10_gram48 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram48_checked : box5620_10_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram48_run (by decide +kernel)

private def box5620_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram47_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097a1767693a19361936093917390639043))).map Grid.toRows)
private def box5620_10_gram49_run0 : Option (Grid 12) := box5620_10_gram49_run0Rows.map Grid.ofRows
private theorem box5620_10_gram49_run0_eq : (box5620_10_gram47_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097a1767693a19361936093917390639043)) = box5620_10_gram49_run0 := by decide +kernel

private def box5620_10_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram49_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097))).map Grid.toRows)
private def box5620_10_gram49_run8 : Option (Grid 12) := box5620_10_gram49_run8Rows.map Grid.ofRows
private theorem box5620_10_gram49_run8_eq : (box5620_10_gram49_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097)) = box5620_10_gram49_run8 := by decide +kernel

private def box5620_10_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram49_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291403195212190512051a9a295a193a17371639043))).map Grid.toRows)
private def box5620_10_gram49_run16 : Option (Grid 12) := box5620_10_gram49_run16Rows.map Grid.ofRows
private theorem box5620_10_gram49_run16_eq : (box5620_10_gram49_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291403195212190512051a9a295a193a17371639043)) = box5620_10_gram49_run16 := by decide +kernel

private def box5620_10_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram49_run16.bind (run row5620Orientation.signs 7 0x90a5904350a2a092a29140319521))).map Grid.toRows)
private def box5620_10_gram49_run24 : Option (Grid 12) := box5620_10_gram49_run24Rows.map Grid.ofRows
private theorem box5620_10_gram49_run24_eq : (box5620_10_gram49_run16.bind (run row5620Orientation.signs 7 0x90a5904350a2a092a29140319521)) = box5620_10_gram49_run24 := by decide +kernel

private theorem box5620_10_gram49_run : box5620_10_gram47_right.bind (run row5620Orientation.signs 31 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097a1767693a19361936093917390639043) = box5620_10_gram49_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097a1767693a19361936093917390639043 box5620_10_gram49_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097 box5620_10_gram49_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x90a5904350a2a092a291403195212190512051a9a295a193a17371639043 box5620_10_gram49_run16_eq (box5620_10_gram49_run24_eq)))

def box5620_10_gram49 : Tree 12 := .close 31 0x90a5904350a2a092a291403195212190512051a9a295a193a1737163904395a250624391a29192612190a397a097a1767693a19361936093917390639043
private theorem box5620_10_gram49_checked : box5620_10_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram49_run (by decide +kernel)

def box5620_10_gram47 : Tree 12 := .split 0 0x0 3 9 (-188122396368742) box5620_10_gram48 box5620_10_gram49
private theorem box5620_10_gram47_checked : box5620_10_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram47_run box5620_10_gram47_left_eq box5620_10_gram47_right_eq box5620_10_gram48_checked box5620_10_gram49_checked

def box5620_10_gram43 : Tree 12 := .split 9 0x40314391926191737163a063a697a3977693 7 9 (-139059443395828) box5620_10_gram44 box5620_10_gram47
theorem box5620_10_gram43_checked : box5620_10_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram43_run box5620_10_gram43_left_eq box5620_10_gram43_right_eq box5620_10_gram44_checked box5620_10_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
