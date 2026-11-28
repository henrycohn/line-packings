module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram758_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_13_gram759_run0 : Option (Grid 12) := box27686_13_gram759_run0Rows.map Grid.ofRows
private theorem box27686_13_gram759_run0_eq : (box27686_13_gram758_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_13_gram759_run0 := by decide +kernel

private theorem box27686_13_gram759_run : box27686_13_gram758_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_13_gram759_run0 :=
  box27686_13_gram759_run0_eq

private def box27686_13_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram759_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram759_left : Option (Grid 12) := box27686_13_gram759_leftRows.map Grid.ofRows
private theorem box27686_13_gram759_left_eq : splitChild? row27686Orientation.signs box27686_13_gram759_run0 0 0 1 10 (90268420643304) false = box27686_13_gram759_left := by decide +kernel

private def box27686_13_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram759_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram759_right : Option (Grid 12) := box27686_13_gram759_rightRows.map Grid.ofRows
private theorem box27686_13_gram759_right_eq : splitChild? row27686Orientation.signs box27686_13_gram759_run0 0 0 1 10 (90268420643304) true = box27686_13_gram759_right := by decide +kernel

private def box27686_13_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram759_left.bind (run row27686Orientation.signs 30 0x87a1874184909840718481748173807387a140818471873184a08490984081939173408184a0849091749783a08198308173a073807387a1a471a371))).map Grid.toRows)
private def box27686_13_gram760_run0 : Option (Grid 12) := box27686_13_gram760_run0Rows.map Grid.ofRows
private theorem box27686_13_gram760_run0_eq : (box27686_13_gram759_left.bind (run row27686Orientation.signs 30 0x87a1874184909840718481748173807387a140818471873184a08490984081939173408184a0849091749783a08198308173a073807387a1a471a371)) = box27686_13_gram760_run0 := by decide +kernel

private theorem box27686_13_gram760_run : box27686_13_gram759_left.bind (run row27686Orientation.signs 30 0x87a1874184909840718481748173807387a140818471873184a08490984081939173408184a0849091749783a08198308173a073807387a1a471a371) = box27686_13_gram760_run0 :=
  box27686_13_gram760_run0_eq

def box27686_13_gram760 : Tree 12 := .close 30 0x87a1874184909840718481748173807387a140818471873184a08490984081939173408184a0849091749783a08198308173a073807387a1a471a371
private theorem box27686_13_gram760_checked : box27686_13_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram760_run (by decide +kernel)

private def box27686_13_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram759_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_13_gram761_run0 : Option (Grid 12) := box27686_13_gram761_run0Rows.map Grid.ofRows
private theorem box27686_13_gram761_run0_eq : (box27686_13_gram759_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_13_gram761_run0 := by decide +kernel

private theorem box27686_13_gram761_run : box27686_13_gram759_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_13_gram761_run0 :=
  box27686_13_gram761_run0_eq

private def box27686_13_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram761_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram761_left : Option (Grid 12) := box27686_13_gram761_leftRows.map Grid.ofRows
private theorem box27686_13_gram761_left_eq : splitChild? row27686Orientation.signs box27686_13_gram761_run0 0 0 3 7 (98555108548923) false = box27686_13_gram761_left := by decide +kernel

private def box27686_13_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram761_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram761_right : Option (Grid 12) := box27686_13_gram761_rightRows.map Grid.ofRows
private theorem box27686_13_gram761_right_eq : splitChild? row27686Orientation.signs box27686_13_gram761_run0 0 0 3 7 (98555108548923) true = box27686_13_gram761_right := by decide +kernel

private def box27686_13_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram761_left.bind (run row27686Orientation.signs 26 0x71a881a7819391837183817387a1873171948193917398109174978387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_13_gram762_run0 : Option (Grid 12) := box27686_13_gram762_run0Rows.map Grid.ofRows
private theorem box27686_13_gram762_run0_eq : (box27686_13_gram761_left.bind (run row27686Orientation.signs 26 0x71a881a7819391837183817387a1873171948193917398109174978387a1873181939173917497839830807387a187a3a3717031)) = box27686_13_gram762_run0 := by decide +kernel

private theorem box27686_13_gram762_run : box27686_13_gram761_left.bind (run row27686Orientation.signs 26 0x71a881a7819391837183817387a1873171948193917398109174978387a1873181939173917497839830807387a187a3a3717031) = box27686_13_gram762_run0 :=
  box27686_13_gram762_run0_eq

def box27686_13_gram762 : Tree 12 := .close 26 0x71a881a7819391837183817387a1873171948193917398109174978387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_13_gram762_checked : box27686_13_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram762_run (by decide +kernel)

private def box27686_13_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram761_right.bind (run row27686Orientation.signs 4 0xa051983080735073))).map Grid.toRows)
private def box27686_13_gram763_run0 : Option (Grid 12) := box27686_13_gram763_run0Rows.map Grid.ofRows
private theorem box27686_13_gram763_run0_eq : (box27686_13_gram761_right.bind (run row27686Orientation.signs 4 0xa051983080735073)) = box27686_13_gram763_run0 := by decide +kernel

private theorem box27686_13_gram763_run : box27686_13_gram761_right.bind (run row27686Orientation.signs 4 0xa051983080735073) = box27686_13_gram763_run0 :=
  box27686_13_gram763_run0_eq

private def box27686_13_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram763_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram763_left : Option (Grid 12) := box27686_13_gram763_leftRows.map Grid.ofRows
private theorem box27686_13_gram763_left_eq : splitChild? row27686Orientation.signs box27686_13_gram763_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram763_left := by decide +kernel

private def box27686_13_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram763_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram763_right : Option (Grid 12) := box27686_13_gram763_rightRows.map Grid.ofRows
private theorem box27686_13_gram763_right_eq : splitChild? row27686Orientation.signs box27686_13_gram763_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram763_right := by decide +kernel

private def box27686_13_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram763_left.bind (run row27686Orientation.signs 23 0x918481939173817384a08490981091749783807387a14031984084a787a38493a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_13_gram764_run0 : Option (Grid 12) := box27686_13_gram764_run0Rows.map Grid.ofRows
private theorem box27686_13_gram764_run0_eq : (box27686_13_gram763_left.bind (run row27686Orientation.signs 23 0x918481939173817384a08490981091749783807387a14031984084a787a38493a0738073a471a371437187317031)) = box27686_13_gram764_run0 := by decide +kernel

private theorem box27686_13_gram764_run : box27686_13_gram763_left.bind (run row27686Orientation.signs 23 0x918481939173817384a08490981091749783807387a14031984084a787a38493a0738073a471a371437187317031) = box27686_13_gram764_run0 :=
  box27686_13_gram764_run0_eq

def box27686_13_gram764 : Tree 12 := .close 23 0x918481939173817384a08490981091749783807387a14031984084a787a38493a0738073a471a371437187317031
private theorem box27686_13_gram764_checked : box27686_13_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram763_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram764_run (by decide +kernel)

private def box27686_13_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram763_right.bind (run row27686Orientation.signs 32 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198b1849174b7939783b18391838173807387a1b39881939840917497839843874184a084909840807387a1403184a787a3a073914375a1a471a371437187317031))).map Grid.toRows)
private def box27686_13_gram765_run0 : Option (Grid 12) := box27686_13_gram765_run0Rows.map Grid.ofRows
private theorem box27686_13_gram765_run0_eq : (box27686_13_gram763_right.bind (run row27686Orientation.signs 32 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198b1849174b7939783b18391838173807387a1b39881939840917497839843874184a084909840807387a1403184a787a3a073914375a1a471a371437187317031)) = box27686_13_gram765_run0 := by decide +kernel

private def box27686_13_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram765_run0.bind (run row27686Orientation.signs 18 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198))).map Grid.toRows)
private def box27686_13_gram765_run32 : Option (Grid 12) := box27686_13_gram765_run32Rows.map Grid.ofRows
private theorem box27686_13_gram765_run32_eq : (box27686_13_gram765_run0.bind (run row27686Orientation.signs 18 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198)) = box27686_13_gram765_run32 := by decide +kernel

private theorem box27686_13_gram765_run : box27686_13_gram763_right.bind (run row27686Orientation.signs 50 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198b1849174b7939783b18391838173807387a1b39881939840917497839843874184a084909840807387a1403184a787a3a073914375a1a471a371437187317031) = box27686_13_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198b1849174b7939783b18391838173807387a1b39881939840917497839843874184a084909840807387a1403184a787a3a073914375a1a471a371437187317031 box27686_13_gram765_run0_eq (box27686_13_gram765_run32_eq)

def box27686_13_gram765 : Tree 12 := .close 50 0x52b6b562b28182715271218082a7b597b197819382739173b7819571874197318490b198b1849174b7939783b18391838173807387a1b39881939840917497839843874184a084909840807387a1403184a787a3a073914375a1a471a371437187317031
private theorem box27686_13_gram765_checked : box27686_13_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram763_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram765_run (by decide +kernel)

def box27686_13_gram763 : Tree 12 := .split 4 0xa051983080735073 1 7 (-55436766490184) box27686_13_gram764 box27686_13_gram765
private theorem box27686_13_gram763_checked : box27686_13_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram763_run box27686_13_gram763_left_eq box27686_13_gram763_right_eq box27686_13_gram764_checked box27686_13_gram765_checked

def box27686_13_gram761 : Tree 12 := .split 1 0x75a1 3 7 (98555108548923) box27686_13_gram762 box27686_13_gram763
private theorem box27686_13_gram761_checked : box27686_13_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram761_run box27686_13_gram761_left_eq box27686_13_gram761_right_eq box27686_13_gram762_checked box27686_13_gram763_checked

def box27686_13_gram759 : Tree 12 := .split 2 0x84717031 1 10 (90268420643304) box27686_13_gram760 box27686_13_gram761
theorem box27686_13_gram759_checked : box27686_13_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram759_run box27686_13_gram759_left_eq box27686_13_gram759_right_eq box27686_13_gram760_checked box27686_13_gram761_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
