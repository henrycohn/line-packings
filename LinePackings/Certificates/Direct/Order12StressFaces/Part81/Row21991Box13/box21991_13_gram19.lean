module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds

/-! # Gram checks for row 21991 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram18_left.bind (run row21991Orientation.signs 5 0xb6a9946090a3a087b075))).map Grid.toRows)
private def box21991_13_gram19_run0 : Option (Grid 12) := box21991_13_gram19_run0Rows.map Grid.ofRows
private theorem box21991_13_gram19_run0_eq : (box21991_13_gram18_left.bind (run row21991Orientation.signs 5 0xb6a9946090a3a087b075)) = box21991_13_gram19_run0 := by decide +kernel

private theorem box21991_13_gram19_run : box21991_13_gram18_left.bind (run row21991Orientation.signs 5 0xb6a9946090a3a087b075) = box21991_13_gram19_run0 :=
  box21991_13_gram19_run0_eq

private def box21991_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram19_run0 0 0 0 8 (178519841506934) false).map Grid.toRows)
private def box21991_13_gram19_left : Option (Grid 12) := box21991_13_gram19_leftRows.map Grid.ofRows
private theorem box21991_13_gram19_left_eq : splitChild? row21991Orientation.signs box21991_13_gram19_run0 0 0 0 8 (178519841506934) false = box21991_13_gram19_left := by decide +kernel

private def box21991_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram19_run0 0 0 0 8 (178519841506934) true).map Grid.toRows)
private def box21991_13_gram19_right : Option (Grid 12) := box21991_13_gram19_rightRows.map Grid.ofRows
private theorem box21991_13_gram19_right_eq : splitChild? row21991Orientation.signs box21991_13_gram19_run0 0 0 0 8 (178519841506934) true = box21991_13_gram19_right := by decide +kernel

private def box21991_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram19_left.bind (run row21991Orientation.signs 32 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0b6a094a0b690a690a960946040a9b0a8b0a7a094908394a094609840908394609840a640607276b094a0b690a690946090a3607276b0b690b087a08790839840))).map Grid.toRows)
private def box21991_13_gram20_run0 : Option (Grid 12) := box21991_13_gram20_run0Rows.map Grid.ofRows
private theorem box21991_13_gram20_run0_eq : (box21991_13_gram19_left.bind (run row21991Orientation.signs 32 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0b6a094a0b690a690a960946040a9b0a8b0a7a094908394a094609840908394609840a640607276b094a0b690a690946090a3607276b0b690b087a08790839840)) = box21991_13_gram20_run0 := by decide +kernel

private def box21991_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram20_run0.bind (run row21991Orientation.signs 9 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0))).map Grid.toRows)
private def box21991_13_gram20_run32 : Option (Grid 12) := box21991_13_gram20_run32Rows.map Grid.ofRows
private theorem box21991_13_gram20_run32_eq : (box21991_13_gram20_run0.bind (run row21991Orientation.signs 9 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0)) = box21991_13_gram20_run32 := by decide +kernel

private theorem box21991_13_gram20_run : box21991_13_gram19_left.bind (run row21991Orientation.signs 41 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0b6a094a0b690a690a960946040a9b0a8b0a7a094908394a094609840908394609840a640607276b094a0b690a690946090a3607276b0b690b087a08790839840) = box21991_13_gram20_run32 :=
  run_from_eq row21991Orientation.signs 32 9 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0b6a094a0b690a690a960946040a9b0a8b0a7a094908394a094609840908394609840a640607276b094a0b690a690946090a3607276b0b690b087a08790839840 box21991_13_gram20_run0_eq (box21991_13_gram20_run32_eq)

def box21991_13_gram20 : Tree 12 := .close 41 0xb0a9a0b7b0a7b0a690a6b096a09490a3a9b0b6a094a0b690a690a960946040a9b0a8b0a7a094908394a094609840908394609840a640607276b094a0b690a690946090a3607276b0b690b087a08790839840
private theorem box21991_13_gram20_checked : box21991_13_gram20.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram20_run (by decide +kernel)

private def box21991_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram19_right.bind (run row21991Orientation.signs 32 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690b490a640a13074baa0b7b4a7b076a06490a3a6b076b074b0b4a0b690b49074bab076a09476b0b690b490946090a3607276b0b4a094a0b690b460b640b087a087))).map Grid.toRows)
private def box21991_13_gram21_run0 : Option (Grid 12) := box21991_13_gram21_run0Rows.map Grid.ofRows
private theorem box21991_13_gram21_run0_eq : (box21991_13_gram19_right.bind (run row21991Orientation.signs 32 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690b490a640a13074baa0b7b4a7b076a06490a3a6b076b074b0b4a0b690b49074bab076a09476b0b690b490946090a3607276b0b4a094a0b690b460b640b087a087)) = box21991_13_gram21_run0 := by decide +kernel

private def box21991_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram21_run0.bind (run row21991Orientation.signs 20 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690))).map Grid.toRows)
private def box21991_13_gram21_run32 : Option (Grid 12) := box21991_13_gram21_run32Rows.map Grid.ofRows
private theorem box21991_13_gram21_run32_eq : (box21991_13_gram21_run0.bind (run row21991Orientation.signs 20 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690)) = box21991_13_gram21_run32 := by decide +kernel

private theorem box21991_13_gram21_run : box21991_13_gram19_right.bind (run row21991Orientation.signs 52 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690b490a640a13074baa0b7b4a7b076a06490a3a6b076b074b0b4a0b690b49074bab076a09476b0b690b490946090a3607276b0b4a094a0b690b460b640b087a087) = box21991_13_gram21_run32 :=
  run_from_eq row21991Orientation.signs 32 20 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690b490a640a13074baa0b7b4a7b076a06490a3a6b076b074b0b4a0b690b49074bab076a09476b0b690b490946090a3607276b0b4a094a0b690b460b640b087a087 box21991_13_gram21_run0_eq (box21991_13_gram21_run32_eq)

def box21991_13_gram21 : Tree 12 := .close 52 0x904191b09460b16061409430431043b840b7b4a784a7b07661a490a3a9b076b074b0b6a0b3a0b690b490a640a13074baa0b7b4a7b076a06490a3a6b076b074b0b4a0b690b49074bab076a09476b0b690b490946090a3607276b0b4a094a0b690b460b640b087a087
private theorem box21991_13_gram21_checked : box21991_13_gram21.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram21_run (by decide +kernel)

def box21991_13_gram19 : Tree 12 := .split 5 0xb6a9946090a3a087b075 0 8 (178519841506934) box21991_13_gram20 box21991_13_gram21
theorem box21991_13_gram19_checked : box21991_13_gram19.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram19_run box21991_13_gram19_left_eq box21991_13_gram19_right_eq box21991_13_gram20_checked box21991_13_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
