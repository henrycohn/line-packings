module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15.Bounds

/-! # Gram checks for row 12286 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12286_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram12_right.bind (run row12286Orientation.signs 5 0x3210213074a664a5a765))).map Grid.toRows)
private def box12286_15_gram44_run0 : Option (Grid 12) := box12286_15_gram44_run0Rows.map Grid.ofRows
private theorem box12286_15_gram44_run0_eq : (box12286_15_gram12_right.bind (run row12286Orientation.signs 5 0x3210213074a664a5a765)) = box12286_15_gram44_run0 := by decide +kernel

private theorem box12286_15_gram44_run : box12286_15_gram12_right.bind (run row12286Orientation.signs 5 0x3210213074a664a5a765) = box12286_15_gram44_run0 :=
  box12286_15_gram44_run0_eq

private def box12286_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram44_run0 0 0 6 11 (-70772519806677) false).map Grid.toRows)
private def box12286_15_gram44_left : Option (Grid 12) := box12286_15_gram44_leftRows.map Grid.ofRows
private theorem box12286_15_gram44_left_eq : splitChild? row12286Orientation.signs box12286_15_gram44_run0 0 0 6 11 (-70772519806677) false = box12286_15_gram44_left := by decide +kernel

private def box12286_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram44_run0 0 0 6 11 (-70772519806677) true).map Grid.toRows)
private def box12286_15_gram44_right : Option (Grid 12) := box12286_15_gram44_rightRows.map Grid.ofRows
private theorem box12286_15_gram44_right_eq : splitChild? row12286Orientation.signs box12286_15_gram44_run0 0 0 6 11 (-70772519806677) true = box12286_15_gram44_right := by decide +kernel

private def box12286_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram44_left.bind (run row12286Orientation.signs 32 0x51a7a7b6a5b675b671a5b695b985b8655174a154514221305120a5b64296508692b574a542a586959265326065b9a5b675b6b695b985b865608286958295b265926565b9b985b865))).map Grid.toRows)
private def box12286_15_gram45_run0 : Option (Grid 12) := box12286_15_gram45_run0Rows.map Grid.ofRows
private theorem box12286_15_gram45_run0_eq : (box12286_15_gram44_left.bind (run row12286Orientation.signs 32 0x51a7a7b6a5b675b671a5b695b985b8655174a154514221305120a5b64296508692b574a542a586959265326065b9a5b675b6b695b985b865608286958295b265926565b9b985b865)) = box12286_15_gram45_run0 := by decide +kernel

private def box12286_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram45_run0.bind (run row12286Orientation.signs 4 0x51a7a7b6a5b675b6))).map Grid.toRows)
private def box12286_15_gram45_run32 : Option (Grid 12) := box12286_15_gram45_run32Rows.map Grid.ofRows
private theorem box12286_15_gram45_run32_eq : (box12286_15_gram45_run0.bind (run row12286Orientation.signs 4 0x51a7a7b6a5b675b6)) = box12286_15_gram45_run32 := by decide +kernel

private theorem box12286_15_gram45_run : box12286_15_gram44_left.bind (run row12286Orientation.signs 36 0x51a7a7b6a5b675b671a5b695b985b8655174a154514221305120a5b64296508692b574a542a586959265326065b9a5b675b6b695b985b865608286958295b265926565b9b985b865) = box12286_15_gram45_run32 :=
  run_from_eq row12286Orientation.signs 32 4 0x51a7a7b6a5b675b671a5b695b985b8655174a154514221305120a5b64296508692b574a542a586959265326065b9a5b675b6b695b985b865608286958295b265926565b9b985b865 box12286_15_gram45_run0_eq (box12286_15_gram45_run32_eq)

def box12286_15_gram45 : Tree 12 := .close 36 0x51a7a7b6a5b675b671a5b695b985b8655174a154514221305120a5b64296508692b574a542a586959265326065b9a5b675b6b695b985b865608286958295b265926565b9b985b865
private theorem box12286_15_gram45_checked : box12286_15_gram45.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box12286_15_gram45_run (by decide +kernel)

private def box12286_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_gram44_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_15_gram46_run0 : Option (Grid 12) := box12286_15_gram46_run0Rows.map Grid.ofRows
private theorem box12286_15_gram46_run0_eq : (box12286_15_gram44_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_15_gram46_run0 := by decide +kernel

private theorem box12286_15_gram46_run : box12286_15_gram44_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_15_gram46_run0 :=
  box12286_15_gram46_run0_eq

def box12286_15_gram46 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_15_gram46_checked : box12286_15_gram46.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12286_15_gram46_run (by decide +kernel)

def box12286_15_gram44 : Tree 12 := .split 5 0x3210213074a664a5a765 6 11 (-70772519806677) box12286_15_gram45 box12286_15_gram46
theorem box12286_15_gram44_checked : box12286_15_gram44.checkToFrom row12286Orientation.signs (fun _ => false) box12286_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box12286_15_gram44_run box12286_15_gram44_left_eq box12286_15_gram44_right_eq box12286_15_gram45_checked box12286_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
