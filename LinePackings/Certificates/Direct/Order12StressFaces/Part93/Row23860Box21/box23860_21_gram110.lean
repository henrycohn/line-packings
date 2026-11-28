module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_21_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram86_right.bind (run row23860Orientation.signs 5 0x65b2b062b25354b1b351))).map Grid.toRows)
private def box23860_21_gram110_run0 : Option (Grid 12) := box23860_21_gram110_run0Rows.map Grid.ofRows
private theorem box23860_21_gram110_run0_eq : (box23860_21_gram86_right.bind (run row23860Orientation.signs 5 0x65b2b062b25354b1b351)) = box23860_21_gram110_run0 := by decide +kernel

private theorem box23860_21_gram110_run : box23860_21_gram86_right.bind (run row23860Orientation.signs 5 0x65b2b062b25354b1b351) = box23860_21_gram110_run0 :=
  box23860_21_gram110_run0_eq

private def box23860_21_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram110_run0 0 0 0 5 (166883675720888) false).map Grid.toRows)
private def box23860_21_gram110_left : Option (Grid 12) := box23860_21_gram110_leftRows.map Grid.ofRows
private theorem box23860_21_gram110_left_eq : splitChild? row23860Orientation.signs box23860_21_gram110_run0 0 0 0 5 (166883675720888) false = box23860_21_gram110_left := by decide +kernel

private def box23860_21_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram110_run0 0 0 0 5 (166883675720888) true).map Grid.toRows)
private def box23860_21_gram110_right : Option (Grid 12) := box23860_21_gram110_rightRows.map Grid.ofRows
private theorem box23860_21_gram110_right_eq : splitChild? row23860Orientation.signs box23860_21_gram110_run0 0 0 0 5 (166883675720888) true = box23860_21_gram110_right := by decide +kernel

private def box23860_21_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram110_left.bind (run row23860Orientation.signs 9 0x10b661b5b154b06260525021546064502150))).map Grid.toRows)
private def box23860_21_gram111_run0 : Option (Grid 12) := box23860_21_gram111_run0Rows.map Grid.ofRows
private theorem box23860_21_gram111_run0_eq : (box23860_21_gram110_left.bind (run row23860Orientation.signs 9 0x10b661b5b154b06260525021546064502150)) = box23860_21_gram111_run0 := by decide +kernel

private theorem box23860_21_gram111_run : box23860_21_gram110_left.bind (run row23860Orientation.signs 9 0x10b661b5b154b06260525021546064502150) = box23860_21_gram111_run0 :=
  box23860_21_gram111_run0_eq

def box23860_21_gram111 : Tree 12 := .close 9 0x10b661b5b154b06260525021546064502150
private theorem box23860_21_gram111_checked : box23860_21_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram110_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram111_run (by decide +kernel)

private def box23860_21_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram110_right.bind (run row23860Orientation.signs 32 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b130321021b5b265b25365b2b0626052b051b32121b0321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b06232b0b260b130b2536052b351b0515310))).map Grid.toRows)
private def box23860_21_gram112_run0 : Option (Grid 12) := box23860_21_gram112_run0Rows.map Grid.ofRows
private theorem box23860_21_gram112_run0_eq : (box23860_21_gram110_right.bind (run row23860Orientation.signs 32 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b130321021b5b265b25365b2b0626052b051b32121b0321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b06232b0b260b130b2536052b351b0515310)) = box23860_21_gram112_run0 := by decide +kernel

private def box23860_21_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram112_run0.bind (run row23860Orientation.signs 14 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b1303210))).map Grid.toRows)
private def box23860_21_gram112_run32 : Option (Grid 12) := box23860_21_gram112_run32Rows.map Grid.ofRows
private theorem box23860_21_gram112_run32_eq : (box23860_21_gram112_run0.bind (run row23860Orientation.signs 14 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b1303210)) = box23860_21_gram112_run32 := by decide +kernel

private theorem box23860_21_gram112_run : box23860_21_gram110_right.bind (run row23860Orientation.signs 46 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b130321021b5b265b25365b2b0626052b051b32121b0321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b06232b0b260b130b2536052b351b0515310) = box23860_21_gram112_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b130321021b5b265b25365b2b0626052b051b32121b0321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b06232b0b260b130b2536052b351b0515310 box23860_21_gram112_run0_eq (box23860_21_gram112_run32_eq)

def box23860_21_gram112 : Tree 12 := .close 46 0xb261b25161b021b0b120612021b5b265b25365b2b062b321b130321021b5b265b25365b2b0626052b051b32121b0321021b5b265b25365b2b062b32132b021b0b13021b5b265b25365b2b06232b0b260b130b2536052b351b0515310
private theorem box23860_21_gram112_checked : box23860_21_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram110_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram112_run (by decide +kernel)

def box23860_21_gram110 : Tree 12 := .split 5 0x65b2b062b25354b1b351 0 5 (166883675720888) box23860_21_gram111 box23860_21_gram112
theorem box23860_21_gram110_checked : box23860_21_gram110.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram86_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram110_run box23860_21_gram110_left_eq box23860_21_gram110_right_eq box23860_21_gram111_checked box23860_21_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
