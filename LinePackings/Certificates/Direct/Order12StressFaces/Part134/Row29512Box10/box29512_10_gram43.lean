module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_10_gram43_run : box29512_10_gram42_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram42_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram42_left

private def box29512_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram42_left 0 0 4 8 (-70267208676881) false).map Grid.toRows)
private def box29512_10_gram43_left : Option (Grid 12) := box29512_10_gram43_leftRows.map Grid.ofRows
private theorem box29512_10_gram43_left_eq : splitChild? row29512Orientation.signs box29512_10_gram42_left 0 0 4 8 (-70267208676881) false = box29512_10_gram43_left := by decide +kernel

private def box29512_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram42_left 0 0 4 8 (-70267208676881) true).map Grid.toRows)
private def box29512_10_gram43_right : Option (Grid 12) := box29512_10_gram43_rightRows.map Grid.ofRows
private theorem box29512_10_gram43_right_eq : splitChild? row29512Orientation.signs box29512_10_gram42_left 0 0 4 8 (-70267208676881) true = box29512_10_gram43_right := by decide +kernel

private def box29512_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram43_left.bind (run row29512Orientation.signs 1 0x81a4))).map Grid.toRows)
private def box29512_10_gram44_run0 : Option (Grid 12) := box29512_10_gram44_run0Rows.map Grid.ofRows
private theorem box29512_10_gram44_run0_eq : (box29512_10_gram43_left.bind (run row29512Orientation.signs 1 0x81a4)) = box29512_10_gram44_run0 := by decide +kernel

private theorem box29512_10_gram44_run : box29512_10_gram43_left.bind (run row29512Orientation.signs 1 0x81a4) = box29512_10_gram44_run0 :=
  box29512_10_gram44_run0_eq

private def box29512_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram44_run0 0 0 0 8 (74661539508604) false).map Grid.toRows)
private def box29512_10_gram44_left : Option (Grid 12) := box29512_10_gram44_leftRows.map Grid.ofRows
private theorem box29512_10_gram44_left_eq : splitChild? row29512Orientation.signs box29512_10_gram44_run0 0 0 0 8 (74661539508604) false = box29512_10_gram44_left := by decide +kernel

private def box29512_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram44_run0 0 0 0 8 (74661539508604) true).map Grid.toRows)
private def box29512_10_gram44_right : Option (Grid 12) := box29512_10_gram44_rightRows.map Grid.ofRows
private theorem box29512_10_gram44_right_eq : splitChild? row29512Orientation.signs box29512_10_gram44_run0 0 0 0 8 (74661539508604) true = box29512_10_gram44_right := by decide +kernel

private def box29512_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram44_left.bind (run row29512Orientation.signs 7 0x8431847083708740814081308320))).map Grid.toRows)
private def box29512_10_gram45_run0 : Option (Grid 12) := box29512_10_gram45_run0Rows.map Grid.ofRows
private theorem box29512_10_gram45_run0_eq : (box29512_10_gram44_left.bind (run row29512Orientation.signs 7 0x8431847083708740814081308320)) = box29512_10_gram45_run0 := by decide +kernel

private theorem box29512_10_gram45_run : box29512_10_gram44_left.bind (run row29512Orientation.signs 7 0x8431847083708740814081308320) = box29512_10_gram45_run0 :=
  box29512_10_gram45_run0_eq

def box29512_10_gram45 : Tree 12 := .close 7 0x8431847083708740814081308320
private theorem box29512_10_gram45_checked : box29512_10_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram45_run (by decide +kernel)

private def box29512_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram44_right.bind (run row29512Orientation.signs 4 0x8472428087408720))).map Grid.toRows)
private def box29512_10_gram46_run0 : Option (Grid 12) := box29512_10_gram46_run0Rows.map Grid.ofRows
private theorem box29512_10_gram46_run0_eq : (box29512_10_gram44_right.bind (run row29512Orientation.signs 4 0x8472428087408720)) = box29512_10_gram46_run0 := by decide +kernel

private theorem box29512_10_gram46_run : box29512_10_gram44_right.bind (run row29512Orientation.signs 4 0x8472428087408720) = box29512_10_gram46_run0 :=
  box29512_10_gram46_run0_eq

def box29512_10_gram46 : Tree 12 := .close 4 0x8472428087408720
private theorem box29512_10_gram46_checked : box29512_10_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram46_run (by decide +kernel)

def box29512_10_gram44 : Tree 12 := .split 1 0x81a4 0 8 (74661539508604) box29512_10_gram45 box29512_10_gram46
private theorem box29512_10_gram44_checked : box29512_10_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram44_run box29512_10_gram44_left_eq box29512_10_gram44_right_eq box29512_10_gram45_checked box29512_10_gram46_checked

private def box29512_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram43_right.bind (run row29512Orientation.signs 22 0x865485a38371854154a0648064b7b4876084a374a074867287428140813076b864a84287a784817483708740))).map Grid.toRows)
private def box29512_10_gram47_run0 : Option (Grid 12) := box29512_10_gram47_run0Rows.map Grid.ofRows
private theorem box29512_10_gram47_run0_eq : (box29512_10_gram43_right.bind (run row29512Orientation.signs 22 0x865485a38371854154a0648064b7b4876084a374a074867287428140813076b864a84287a784817483708740)) = box29512_10_gram47_run0 := by decide +kernel

private theorem box29512_10_gram47_run : box29512_10_gram43_right.bind (run row29512Orientation.signs 22 0x865485a38371854154a0648064b7b4876084a374a074867287428140813076b864a84287a784817483708740) = box29512_10_gram47_run0 :=
  box29512_10_gram47_run0_eq

def box29512_10_gram47 : Tree 12 := .close 22 0x865485a38371854154a0648064b7b4876084a374a074867287428140813076b864a84287a784817483708740
private theorem box29512_10_gram47_checked : box29512_10_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram47_run (by decide +kernel)

def box29512_10_gram43 : Tree 12 := .split 0 0x0 4 8 (-70267208676881) box29512_10_gram44 box29512_10_gram47
theorem box29512_10_gram43_checked : box29512_10_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram43_run box29512_10_gram43_left_eq box29512_10_gram43_right_eq box29512_10_gram44_checked box29512_10_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
