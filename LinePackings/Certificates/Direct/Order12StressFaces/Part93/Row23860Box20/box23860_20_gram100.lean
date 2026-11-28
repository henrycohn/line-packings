module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_20_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram76_right.bind (run row23860Orientation.signs 6 0x65b2b26565b2b062b253b351))).map Grid.toRows)
private def box23860_20_gram100_run0 : Option (Grid 12) := box23860_20_gram100_run0Rows.map Grid.ofRows
private theorem box23860_20_gram100_run0_eq : (box23860_20_gram76_right.bind (run row23860Orientation.signs 6 0x65b2b26565b2b062b253b351)) = box23860_20_gram100_run0 := by decide +kernel

private theorem box23860_20_gram100_run : box23860_20_gram76_right.bind (run row23860Orientation.signs 6 0x65b2b26565b2b062b253b351) = box23860_20_gram100_run0 :=
  box23860_20_gram100_run0_eq

private def box23860_20_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram100_run0 0 0 0 5 (166681907905754) false).map Grid.toRows)
private def box23860_20_gram100_left : Option (Grid 12) := box23860_20_gram100_leftRows.map Grid.ofRows
private theorem box23860_20_gram100_left_eq : splitChild? row23860Orientation.signs box23860_20_gram100_run0 0 0 0 5 (166681907905754) false = box23860_20_gram100_left := by decide +kernel

private def box23860_20_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram100_run0 0 0 0 5 (166681907905754) true).map Grid.toRows)
private def box23860_20_gram100_right : Option (Grid 12) := box23860_20_gram100_rightRows.map Grid.ofRows
private theorem box23860_20_gram100_right_eq : splitChild? row23860Orientation.signs box23860_20_gram100_run0 0 0 0 5 (166681907905754) true = box23860_20_gram100_right := by decide +kernel

private def box23860_20_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram100_left.bind (run row23860Orientation.signs 4 0x62b5b253b3515310))).map Grid.toRows)
private def box23860_20_gram101_run0 : Option (Grid 12) := box23860_20_gram101_run0Rows.map Grid.ofRows
private theorem box23860_20_gram101_run0_eq : (box23860_20_gram100_left.bind (run row23860Orientation.signs 4 0x62b5b253b3515310)) = box23860_20_gram101_run0 := by decide +kernel

private theorem box23860_20_gram101_run : box23860_20_gram100_left.bind (run row23860Orientation.signs 4 0x62b5b253b3515310) = box23860_20_gram101_run0 :=
  box23860_20_gram101_run0_eq

def box23860_20_gram101 : Tree 12 := .close 4 0x62b5b253b3515310
private theorem box23860_20_gram101_checked : box23860_20_gram101.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram100_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram101_run (by decide +kernel)

private def box23860_20_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram100_right.bind (run row23860Orientation.signs 29 0xb152b261b25121b0b120612021b5b26565b2b062b265b25365b2b32132b021b021b5b265b25365b2b06232b0b260b130b2536052b351b0515310))).map Grid.toRows)
private def box23860_20_gram102_run0 : Option (Grid 12) := box23860_20_gram102_run0Rows.map Grid.ofRows
private theorem box23860_20_gram102_run0_eq : (box23860_20_gram100_right.bind (run row23860Orientation.signs 29 0xb152b261b25121b0b120612021b5b26565b2b062b265b25365b2b32132b021b021b5b265b25365b2b06232b0b260b130b2536052b351b0515310)) = box23860_20_gram102_run0 := by decide +kernel

private theorem box23860_20_gram102_run : box23860_20_gram100_right.bind (run row23860Orientation.signs 29 0xb152b261b25121b0b120612021b5b26565b2b062b265b25365b2b32132b021b021b5b265b25365b2b06232b0b260b130b2536052b351b0515310) = box23860_20_gram102_run0 :=
  box23860_20_gram102_run0_eq

def box23860_20_gram102 : Tree 12 := .close 29 0xb152b261b25121b0b120612021b5b26565b2b062b265b25365b2b32132b021b021b5b265b25365b2b06232b0b260b130b2536052b351b0515310
private theorem box23860_20_gram102_checked : box23860_20_gram102.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram100_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram102_run (by decide +kernel)

def box23860_20_gram100 : Tree 12 := .split 6 0x65b2b26565b2b062b253b351 0 5 (166681907905754) box23860_20_gram101 box23860_20_gram102
theorem box23860_20_gram100_checked : box23860_20_gram100.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram76_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram100_run box23860_20_gram100_left_eq box23860_20_gram100_right_eq box23860_20_gram101_checked box23860_20_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
