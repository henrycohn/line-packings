module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram12_left.bind (run row10458Orientation.signs 21 0x60a8a397a740a098a084708398739073874380437043a04290414380427087304210a384408380437043))).map Grid.toRows)
private def box10458_13_gram13_run0 : Option (Grid 12) := box10458_13_gram13_run0Rows.map Grid.ofRows
private theorem box10458_13_gram13_run0_eq : (box10458_13_gram12_left.bind (run row10458Orientation.signs 21 0x60a8a397a740a098a084708398739073874380437043a04290414380427087304210a384408380437043)) = box10458_13_gram13_run0 := by decide +kernel

private theorem box10458_13_gram13_run : box10458_13_gram12_left.bind (run row10458Orientation.signs 21 0x60a8a397a740a098a084708398739073874380437043a04290414380427087304210a384408380437043) = box10458_13_gram13_run0 :=
  box10458_13_gram13_run0_eq

private def box10458_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram13_run0 0 0 3 9 (-109499246756313) false).map Grid.toRows)
private def box10458_13_gram13_left : Option (Grid 12) := box10458_13_gram13_leftRows.map Grid.ofRows
private theorem box10458_13_gram13_left_eq : splitChild? row10458Orientation.signs box10458_13_gram13_run0 0 0 3 9 (-109499246756313) false = box10458_13_gram13_left := by decide +kernel

private def box10458_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram13_run0 0 0 3 9 (-109499246756313) true).map Grid.toRows)
private def box10458_13_gram13_right : Option (Grid 12) := box10458_13_gram13_rightRows.map Grid.ofRows
private theorem box10458_13_gram13_right_eq : splitChild? row10458Orientation.signs box10458_13_gram13_run0 0 0 3 9 (-109499246756313) true = box10458_13_gram13_right := by decide +kernel

private def box10458_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram13_left.bind (run row10458Orientation.signs 26 0x95745043b271a74154a04380b198b084b9a3b4a3718398738743a043504380312170a140b3a8a397b0a671838143a04370434380))).map Grid.toRows)
private def box10458_13_gram14_run0 : Option (Grid 12) := box10458_13_gram14_run0Rows.map Grid.ofRows
private theorem box10458_13_gram14_run0_eq : (box10458_13_gram13_left.bind (run row10458Orientation.signs 26 0x95745043b271a74154a04380b198b084b9a3b4a3718398738743a043504380312170a140b3a8a397b0a671838143a04370434380)) = box10458_13_gram14_run0 := by decide +kernel

private theorem box10458_13_gram14_run : box10458_13_gram13_left.bind (run row10458Orientation.signs 26 0x95745043b271a74154a04380b198b084b9a3b4a3718398738743a043504380312170a140b3a8a397b0a671838143a04370434380) = box10458_13_gram14_run0 :=
  box10458_13_gram14_run0_eq

private def box10458_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram14_run0 0 0 3 9 (-119519207845626) false).map Grid.toRows)
private def box10458_13_gram14_left : Option (Grid 12) := box10458_13_gram14_leftRows.map Grid.ofRows
private theorem box10458_13_gram14_left_eq : splitChild? row10458Orientation.signs box10458_13_gram14_run0 0 0 3 9 (-119519207845626) false = box10458_13_gram14_left := by decide +kernel

private def box10458_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram14_run0 0 0 3 9 (-119519207845626) true).map Grid.toRows)
private def box10458_13_gram14_right : Option (Grid 12) := box10458_13_gram14_rightRows.map Grid.ofRows
private theorem box10458_13_gram14_right_eq : splitChild? row10458Orientation.signs box10458_13_gram14_run0 0 0 3 9 (-119519207845626) true = box10458_13_gram14_right := by decide +kernel

private def box10458_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram14_left.bind (run row10458Orientation.signs 14 0xba80a840a0b8b052507454a3b0a85374a04354a0a3975397a0949083))).map Grid.toRows)
private def box10458_13_gram15_run0 : Option (Grid 12) := box10458_13_gram15_run0Rows.map Grid.ofRows
private theorem box10458_13_gram15_run0_eq : (box10458_13_gram14_left.bind (run row10458Orientation.signs 14 0xba80a840a0b8b052507454a3b0a85374a04354a0a3975397a0949083)) = box10458_13_gram15_run0 := by decide +kernel

private theorem box10458_13_gram15_run : box10458_13_gram14_left.bind (run row10458Orientation.signs 14 0xba80a840a0b8b052507454a3b0a85374a04354a0a3975397a0949083) = box10458_13_gram15_run0 :=
  box10458_13_gram15_run0_eq

def box10458_13_gram15 : Tree 12 := .close 14 0xba80a840a0b8b052507454a3b0a85374a04354a0a3975397a0949083
private theorem box10458_13_gram15_checked : box10458_13_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram15_run (by decide +kernel)

private def box10458_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram14_right.bind (run row10458Orientation.signs 21 0xb0989043b052b2a0b09898a490a45074b9a354a3a843a243a0437043b062329042705397a39495747493))).map Grid.toRows)
private def box10458_13_gram16_run0 : Option (Grid 12) := box10458_13_gram16_run0Rows.map Grid.ofRows
private theorem box10458_13_gram16_run0_eq : (box10458_13_gram14_right.bind (run row10458Orientation.signs 21 0xb0989043b052b2a0b09898a490a45074b9a354a3a843a243a0437043b062329042705397a39495747493)) = box10458_13_gram16_run0 := by decide +kernel

private theorem box10458_13_gram16_run : box10458_13_gram14_right.bind (run row10458Orientation.signs 21 0xb0989043b052b2a0b09898a490a45074b9a354a3a843a243a0437043b062329042705397a39495747493) = box10458_13_gram16_run0 :=
  box10458_13_gram16_run0_eq

def box10458_13_gram16 : Tree 12 := .close 21 0xb0989043b052b2a0b09898a490a45074b9a354a3a843a243a0437043b062329042705397a39495747493
private theorem box10458_13_gram16_checked : box10458_13_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram16_run (by decide +kernel)

def box10458_13_gram14 : Tree 12 := .split 26 0x95745043b271a74154a04380b198b084b9a3b4a3718398738743a043504380312170a140b3a8a397b0a671838143a04370434380 3 9 (-119519207845626) box10458_13_gram15 box10458_13_gram16
private theorem box10458_13_gram14_checked : box10458_13_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram14_run box10458_13_gram14_left_eq box10458_13_gram14_right_eq box10458_13_gram15_checked box10458_13_gram16_checked

private def box10458_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram13_right.bind (run row10458Orientation.signs 2 0xa3944380))).map Grid.toRows)
private def box10458_13_gram17_run0 : Option (Grid 12) := box10458_13_gram17_run0Rows.map Grid.ofRows
private theorem box10458_13_gram17_run0_eq : (box10458_13_gram13_right.bind (run row10458Orientation.signs 2 0xa3944380)) = box10458_13_gram17_run0 := by decide +kernel

private theorem box10458_13_gram17_run : box10458_13_gram13_right.bind (run row10458Orientation.signs 2 0xa3944380) = box10458_13_gram17_run0 :=
  box10458_13_gram17_run0_eq

def box10458_13_gram17 : Tree 12 := .close 2 0xa3944380
private theorem box10458_13_gram17_checked : box10458_13_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram17_run (by decide +kernel)

def box10458_13_gram13 : Tree 12 := .split 21 0x60a8a397a740a098a084708398739073874380437043a04290414380427087304210a384408380437043 3 9 (-109499246756313) box10458_13_gram14 box10458_13_gram17
theorem box10458_13_gram13_checked : box10458_13_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram13_run box10458_13_gram13_left_eq box10458_13_gram13_right_eq box10458_13_gram14_checked box10458_13_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
