module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram1073_run : box27686_21_gram1072_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1072_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1072_left

private def box27686_21_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1072_left 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram1073_left : Option (Grid 12) := box27686_21_gram1073_leftRows.map Grid.ofRows
private theorem box27686_21_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1072_left 0 0 1 10 (93538505663265) false = box27686_21_gram1073_left := by decide +kernel

private def box27686_21_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1072_left 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram1073_right : Option (Grid 12) := box27686_21_gram1073_rightRows.map Grid.ofRows
private theorem box27686_21_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1072_left 0 0 1 10 (93538505663265) true = box27686_21_gram1073_right := by decide +kernel

private theorem box27686_21_gram1074_run : box27686_21_gram1073_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1073_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1073_left

private def box27686_21_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1073_left 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram1074_left : Option (Grid 12) := box27686_21_gram1074_leftRows.map Grid.ofRows
private theorem box27686_21_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1073_left 0 0 3 7 (101062625376039) false = box27686_21_gram1074_left := by decide +kernel

private def box27686_21_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1073_left 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram1074_right : Option (Grid 12) := box27686_21_gram1074_rightRows.map Grid.ofRows
private theorem box27686_21_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1073_left 0 0 3 7 (101062625376039) true = box27686_21_gram1074_right := by decide +kernel

private def box27686_21_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1074_left.bind (run row27686Orientation.signs 14 0x87a18731819391739174978387a198308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_21_gram1075_run0 : Option (Grid 12) := box27686_21_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1075_run0_eq : (box27686_21_gram1074_left.bind (run row27686Orientation.signs 14 0x87a18731819391739174978387a198308173807387a187a3a3717031)) = box27686_21_gram1075_run0 := by decide +kernel

private theorem box27686_21_gram1075_run : box27686_21_gram1074_left.bind (run row27686Orientation.signs 14 0x87a18731819391739174978387a198308173807387a187a3a3717031) = box27686_21_gram1075_run0 :=
  box27686_21_gram1075_run0_eq

def box27686_21_gram1075 : Tree 12 := .close 14 0x87a18731819391739174978387a198308173807387a187a3a3717031
private theorem box27686_21_gram1075_checked : box27686_21_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1075_run (by decide +kernel)

private theorem box27686_21_gram1076_run : box27686_21_gram1074_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1074_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1074_right

private def box27686_21_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1074_right 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1076_left : Option (Grid 12) := box27686_21_gram1076_leftRows.map Grid.ofRows
private theorem box27686_21_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1074_right 0 0 1 7 (-59244553927813) false = box27686_21_gram1076_left := by decide +kernel

private def box27686_21_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1074_right 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1076_right : Option (Grid 12) := box27686_21_gram1076_rightRows.map Grid.ofRows
private theorem box27686_21_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1074_right 0 0 1 7 (-59244553927813) true = box27686_21_gram1076_right := by decide +kernel

private def box27686_21_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1076_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1984084a787a380739143a471a371437187317031))).map Grid.toRows)
private def box27686_21_gram1077_run0 : Option (Grid 12) := box27686_21_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1077_run0_eq : (box27686_21_gram1076_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1984084a787a380739143a471a371437187317031)) = box27686_21_gram1077_run0 := by decide +kernel

private theorem box27686_21_gram1077_run : box27686_21_gram1076_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1984084a787a380739143a471a371437187317031) = box27686_21_gram1077_run0 :=
  box27686_21_gram1077_run0_eq

def box27686_21_gram1077 : Tree 12 := .close 15 0x917497839183817387a1984084a787a380739143a471a371437187317031
private theorem box27686_21_gram1077_checked : box27686_21_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1076_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1077_run (by decide +kernel)

private def box27686_21_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1076_right.bind (run row27686Orientation.signs 25 0xa1848193918384718490a4809840917497838173807387a1a081408184718490984084a78173a073807387a1a47187317031))).map Grid.toRows)
private def box27686_21_gram1078_run0 : Option (Grid 12) := box27686_21_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1078_run0_eq : (box27686_21_gram1076_right.bind (run row27686Orientation.signs 25 0xa1848193918384718490a4809840917497838173807387a1a081408184718490984084a78173a073807387a1a47187317031)) = box27686_21_gram1078_run0 := by decide +kernel

private theorem box27686_21_gram1078_run : box27686_21_gram1076_right.bind (run row27686Orientation.signs 25 0xa1848193918384718490a4809840917497838173807387a1a081408184718490984084a78173a073807387a1a47187317031) = box27686_21_gram1078_run0 :=
  box27686_21_gram1078_run0_eq

def box27686_21_gram1078 : Tree 12 := .close 25 0xa1848193918384718490a4809840917497838173807387a1a081408184718490984084a78173a073807387a1a47187317031
private theorem box27686_21_gram1078_checked : box27686_21_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1076_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1078_run (by decide +kernel)

def box27686_21_gram1076 : Tree 12 := .split 0 0x0 1 7 (-59244553927813) box27686_21_gram1077 box27686_21_gram1078
private theorem box27686_21_gram1076_checked : box27686_21_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1074_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1076_run box27686_21_gram1076_left_eq box27686_21_gram1076_right_eq box27686_21_gram1077_checked box27686_21_gram1078_checked

def box27686_21_gram1074 : Tree 12 := .split 0 0x0 3 7 (101062625376039) box27686_21_gram1075 box27686_21_gram1076
private theorem box27686_21_gram1074_checked : box27686_21_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1073_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1074_run box27686_21_gram1074_left_eq box27686_21_gram1074_right_eq box27686_21_gram1075_checked box27686_21_gram1076_checked

private def box27686_21_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1073_right.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_21_gram1079_run0 : Option (Grid 12) := box27686_21_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1079_run0_eq : (box27686_21_gram1073_right.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_21_gram1079_run0 := by decide +kernel

private theorem box27686_21_gram1079_run : box27686_21_gram1073_right.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_21_gram1079_run0 :=
  box27686_21_gram1079_run0_eq

private def box27686_21_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1079_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram1079_left : Option (Grid 12) := box27686_21_gram1079_leftRows.map Grid.ofRows
private theorem box27686_21_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1079_run0 0 0 3 7 (101062625376039) false = box27686_21_gram1079_left := by decide +kernel

private def box27686_21_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1079_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram1079_right : Option (Grid 12) := box27686_21_gram1079_rightRows.map Grid.ofRows
private theorem box27686_21_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1079_run0 0 0 3 7 (101062625376039) true = box27686_21_gram1079_right := by decide +kernel

private def box27686_21_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1079_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_21_gram1080_run0 : Option (Grid 12) := box27686_21_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1080_run0_eq : (box27686_21_gram1079_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_21_gram1080_run0 := by decide +kernel

private theorem box27686_21_gram1080_run : box27686_21_gram1079_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_21_gram1080_run0 :=
  box27686_21_gram1080_run0_eq

private def box27686_21_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1080_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1080_left : Option (Grid 12) := box27686_21_gram1080_leftRows.map Grid.ofRows
private theorem box27686_21_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1080_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1080_left := by decide +kernel

private def box27686_21_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1080_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1080_right : Option (Grid 12) := box27686_21_gram1080_rightRows.map Grid.ofRows
private theorem box27686_21_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1080_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1080_right := by decide +kernel

private def box27686_21_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1080_left.bind (run row27686Orientation.signs 27 0x87317194917481939783917387a191748193978387a191748193978387a19174819397839830807387a187a39143a371437187317031))).map Grid.toRows)
private def box27686_21_gram1081_run0 : Option (Grid 12) := box27686_21_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1081_run0_eq : (box27686_21_gram1080_left.bind (run row27686Orientation.signs 27 0x87317194917481939783917387a191748193978387a191748193978387a19174819397839830807387a187a39143a371437187317031)) = box27686_21_gram1081_run0 := by decide +kernel

private theorem box27686_21_gram1081_run : box27686_21_gram1080_left.bind (run row27686Orientation.signs 27 0x87317194917481939783917387a191748193978387a191748193978387a19174819397839830807387a187a39143a371437187317031) = box27686_21_gram1081_run0 :=
  box27686_21_gram1081_run0_eq

def box27686_21_gram1081 : Tree 12 := .close 27 0x87317194917481939783917387a191748193978387a191748193978387a19174819397839830807387a187a39143a371437187317031
private theorem box27686_21_gram1081_checked : box27686_21_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1080_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1081_run (by decide +kernel)

private def box27686_21_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1080_right.bind (run row27686Orientation.signs 13 0x9840819384a084909830807387a187a3a0739143a37143717031))).map Grid.toRows)
private def box27686_21_gram1082_run0 : Option (Grid 12) := box27686_21_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1082_run0_eq : (box27686_21_gram1080_right.bind (run row27686Orientation.signs 13 0x9840819384a084909830807387a187a3a0739143a37143717031)) = box27686_21_gram1082_run0 := by decide +kernel

private theorem box27686_21_gram1082_run : box27686_21_gram1080_right.bind (run row27686Orientation.signs 13 0x9840819384a084909830807387a187a3a0739143a37143717031) = box27686_21_gram1082_run0 :=
  box27686_21_gram1082_run0_eq

private def box27686_21_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1082_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1082_left : Option (Grid 12) := box27686_21_gram1082_leftRows.map Grid.ofRows
private theorem box27686_21_gram1082_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1082_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1082_left := by decide +kernel

private def box27686_21_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1082_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1082_right : Option (Grid 12) := box27686_21_gram1082_rightRows.map Grid.ofRows
private theorem box27686_21_gram1082_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1082_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1082_right := by decide +kernel

private def box27686_21_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1082_left.bind (run row27686Orientation.signs 29 0x918481939183817387a184718490984071949174978391838173807387a140818471873190318490984081939173817384a091749783807387a1))).map Grid.toRows)
private def box27686_21_gram1083_run0 : Option (Grid 12) := box27686_21_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1083_run0_eq : (box27686_21_gram1082_left.bind (run row27686Orientation.signs 29 0x918481939183817387a184718490984071949174978391838173807387a140818471873190318490984081939173817384a091749783807387a1)) = box27686_21_gram1083_run0 := by decide +kernel

private theorem box27686_21_gram1083_run : box27686_21_gram1082_left.bind (run row27686Orientation.signs 29 0x918481939183817387a184718490984071949174978391838173807387a140818471873190318490984081939173817384a091749783807387a1) = box27686_21_gram1083_run0 :=
  box27686_21_gram1083_run0_eq

def box27686_21_gram1083 : Tree 12 := .close 29 0x918481939183817387a184718490984071949174978391838173807387a140818471873190318490984081939173817384a091749783807387a1
private theorem box27686_21_gram1083_checked : box27686_21_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1082_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1083_run (by decide +kernel)

private def box27686_21_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1082_right.bind (run row27686Orientation.signs 8 0x403184a0a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1084_run0 : Option (Grid 12) := box27686_21_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1084_run0_eq : (box27686_21_gram1082_right.bind (run row27686Orientation.signs 8 0x403184a0a073807387a175a1a471a371)) = box27686_21_gram1084_run0 := by decide +kernel

private theorem box27686_21_gram1084_run : box27686_21_gram1082_right.bind (run row27686Orientation.signs 8 0x403184a0a073807387a175a1a471a371) = box27686_21_gram1084_run0 :=
  box27686_21_gram1084_run0_eq

private def box27686_21_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1084_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1084_left : Option (Grid 12) := box27686_21_gram1084_leftRows.map Grid.ofRows
private theorem box27686_21_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1084_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1084_left := by decide +kernel

private def box27686_21_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1084_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1084_right : Option (Grid 12) := box27686_21_gram1084_rightRows.map Grid.ofRows
private theorem box27686_21_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1084_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1084_right := by decide +kernel

private def box27686_21_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1084_left.bind (run row27686Orientation.signs 32 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840b3989174b79381939783807387a190319840b39891748193978352732173914387a1403184a03270984043a784938193a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1085_run0 : Option (Grid 12) := box27686_21_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1085_run0_eq : (box27686_21_gram1084_left.bind (run row27686Orientation.signs 32 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840b3989174b79381939783807387a190319840b39891748193978352732173914387a1403184a03270984043a784938193a07380739143a072a371537143717031)) = box27686_21_gram1085_run0 := by decide +kernel

private def box27686_21_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1085_run0.bind (run row27686Orientation.signs 31 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840))).map Grid.toRows)
private def box27686_21_gram1085_run32 : Option (Grid 12) := box27686_21_gram1085_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1085_run32_eq : (box27686_21_gram1085_run0.bind (run row27686Orientation.signs 31 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840)) = box27686_21_gram1085_run32 := by decide +kernel

private theorem box27686_21_gram1085_run : box27686_21_gram1084_left.bind (run row27686Orientation.signs 63 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840b3989174b79381939783807387a190319840b39891748193978352732173914387a1403184a03270984043a784938193a07380739143a072a371537143717031) = box27686_21_gram1085_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840b3989174b79381939783807387a190319840b39891748193978352732173914387a1403184a03270984043a784938193a07380739143a072a371537143717031 box27686_21_gram1085_run0_eq (box27686_21_gram1085_run32_eq)

def box27686_21_gram1085 : Tree 12 := .close 63 0xb265b562b28182718731b198b597b197917481939783987382739173817387a1b781957197318731b198b184917481939783b1839173817387a184909840b3989174b79381939783807387a190319840b39891748193978352732173914387a1403184a03270984043a784938193a07380739143a072a371537143717031
private theorem box27686_21_gram1085_checked : box27686_21_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1084_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1085_run (by decide +kernel)

private def box27686_21_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1084_right.bind (run row27686Orientation.signs 32 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1b7819731b1849174b7939783b1838173807387a18731b3988193984091748493978387a1403184a0327043a781935273a0738073914353714371327170313270))).map Grid.toRows)
private def box27686_21_gram1086_run0 : Option (Grid 12) := box27686_21_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1086_run0_eq : (box27686_21_gram1084_right.bind (run row27686Orientation.signs 32 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1b7819731b1849174b7939783b1838173807387a18731b3988193984091748493978387a1403184a0327043a781935273a0738073914353714371327170313270)) = box27686_21_gram1086_run0 := by decide +kernel

private def box27686_21_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1086_run0.bind (run row27686Orientation.signs 26 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1))).map Grid.toRows)
private def box27686_21_gram1086_run32 : Option (Grid 12) := box27686_21_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1086_run32_eq : (box27686_21_gram1086_run0.bind (run row27686Orientation.signs 26 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1)) = box27686_21_gram1086_run32 := by decide +kernel

private theorem box27686_21_gram1086_run : box27686_21_gram1084_right.bind (run row27686Orientation.signs 58 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1b7819731b1849174b7939783b1838173807387a18731b3988193984091748493978387a1403184a0327043a781935273a0738073914353714371327170313270) = box27686_21_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1b7819731b1849174b7939783b1838173807387a18731b3988193984091748493978387a1403184a0327043a781935273a0738073914353714371327170313270 box27686_21_gram1086_run0_eq (box27686_21_gram1086_run32_eq)

def box27686_21_gram1086 : Tree 12 := .close 58 0x52b6b2812180b19882a7b597b197917481939783827391738173807387a1b7819571973187319840b197917481939783917387a1b7819731b1849174b7939783b1838173807387a18731b3988193984091748493978387a1403184a0327043a781935273a0738073914353714371327170313270
private theorem box27686_21_gram1086_checked : box27686_21_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1084_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1086_run (by decide +kernel)

def box27686_21_gram1084 : Tree 12 := .split 8 0x403184a0a073807387a175a1a471a371 3 7 (95129900223887) box27686_21_gram1085 box27686_21_gram1086
private theorem box27686_21_gram1084_checked : box27686_21_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1082_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1084_run box27686_21_gram1084_left_eq box27686_21_gram1084_right_eq box27686_21_gram1085_checked box27686_21_gram1086_checked

def box27686_21_gram1082 : Tree 12 := .split 13 0x9840819384a084909830807387a187a3a0739143a37143717031 1 10 (104969822908416) box27686_21_gram1083 box27686_21_gram1084
private theorem box27686_21_gram1082_checked : box27686_21_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1080_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1082_run box27686_21_gram1082_left_eq box27686_21_gram1082_right_eq box27686_21_gram1083_checked box27686_21_gram1084_checked

def box27686_21_gram1080 : Tree 12 := .split 2 0x43a7a371 1 7 (-59244553927813) box27686_21_gram1081 box27686_21_gram1082
private theorem box27686_21_gram1080_checked : box27686_21_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1079_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1080_run box27686_21_gram1080_left_eq box27686_21_gram1080_right_eq box27686_21_gram1081_checked box27686_21_gram1082_checked

private def box27686_21_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1079_right.bind (run row27686Orientation.signs 9 0x92303210a051a27321735043a37143713271))).map Grid.toRows)
private def box27686_21_gram1087_run0 : Option (Grid 12) := box27686_21_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1087_run0_eq : (box27686_21_gram1079_right.bind (run row27686Orientation.signs 9 0x92303210a051a27321735043a37143713271)) = box27686_21_gram1087_run0 := by decide +kernel

private theorem box27686_21_gram1087_run : box27686_21_gram1079_right.bind (run row27686Orientation.signs 9 0x92303210a051a27321735043a37143713271) = box27686_21_gram1087_run0 :=
  box27686_21_gram1087_run0_eq

private def box27686_21_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1087_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1087_left : Option (Grid 12) := box27686_21_gram1087_leftRows.map Grid.ofRows
private theorem box27686_21_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1087_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1087_left := by decide +kernel

private def box27686_21_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1087_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1087_right : Option (Grid 12) := box27686_21_gram1087_rightRows.map Grid.ofRows
private theorem box27686_21_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1087_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1087_right := by decide +kernel

private def box27686_21_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1087_left.bind (run row27686Orientation.signs 32 0x8174817387a18731849098408193807387a14081903184a084909174978391738173807387a1408184908193917497838173807387a187a084a09840807384a084a787a3a07380739143a471a37187317031))).map Grid.toRows)
private def box27686_21_gram1088_run0 : Option (Grid 12) := box27686_21_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1088_run0_eq : (box27686_21_gram1087_left.bind (run row27686Orientation.signs 32 0x8174817387a18731849098408193807387a14081903184a084909174978391738173807387a1408184908193917497838173807387a187a084a09840807384a084a787a3a07380739143a471a37187317031)) = box27686_21_gram1088_run0 := by decide +kernel

private def box27686_21_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1088_run0.bind (run row27686Orientation.signs 9 0x8174817387a18731849098408193807387a1))).map Grid.toRows)
private def box27686_21_gram1088_run32 : Option (Grid 12) := box27686_21_gram1088_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1088_run32_eq : (box27686_21_gram1088_run0.bind (run row27686Orientation.signs 9 0x8174817387a18731849098408193807387a1)) = box27686_21_gram1088_run32 := by decide +kernel

private theorem box27686_21_gram1088_run : box27686_21_gram1087_left.bind (run row27686Orientation.signs 41 0x8174817387a18731849098408193807387a14081903184a084909174978391738173807387a1408184908193917497838173807387a187a084a09840807384a084a787a3a07380739143a471a37187317031) = box27686_21_gram1088_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8174817387a18731849098408193807387a14081903184a084909174978391738173807387a1408184908193917497838173807387a187a084a09840807384a084a787a3a07380739143a471a37187317031 box27686_21_gram1088_run0_eq (box27686_21_gram1088_run32_eq)

def box27686_21_gram1088 : Tree 12 := .close 41 0x8174817387a18731849098408193807387a14081903184a084909174978391738173807387a1408184908193917497838173807387a187a084a09840807384a084a787a3a07380739143a471a37187317031
private theorem box27686_21_gram1088_checked : box27686_21_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1087_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1088_run (by decide +kernel)

private def box27686_21_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1087_right.bind (run row27686Orientation.signs 20 0xb083b398984084a08490983021308073507387a14031327087a3a07375a1a471a371437187317031))).map Grid.toRows)
private def box27686_21_gram1089_run0 : Option (Grid 12) := box27686_21_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1089_run0_eq : (box27686_21_gram1087_right.bind (run row27686Orientation.signs 20 0xb083b398984084a08490983021308073507387a14031327087a3a07375a1a471a371437187317031)) = box27686_21_gram1089_run0 := by decide +kernel

private theorem box27686_21_gram1089_run : box27686_21_gram1087_right.bind (run row27686Orientation.signs 20 0xb083b398984084a08490983021308073507387a14031327087a3a07375a1a471a371437187317031) = box27686_21_gram1089_run0 :=
  box27686_21_gram1089_run0_eq

private def box27686_21_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1089_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1089_left : Option (Grid 12) := box27686_21_gram1089_leftRows.map Grid.ofRows
private theorem box27686_21_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1089_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1089_left := by decide +kernel

private def box27686_21_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1089_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1089_right : Option (Grid 12) := box27686_21_gram1089_rightRows.map Grid.ofRows
private theorem box27686_21_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1089_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1089_right := by decide +kernel

private def box27686_21_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1089_left.bind (run row27686Orientation.signs 32 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081408197318731b1809840b098b0849174b793b19381939783827391738173807387a184a09840917497838173a073807376a287a175a184a1a471a371a271a051))).map Grid.toRows)
private def box27686_21_gram1090_run0 : Option (Grid 12) := box27686_21_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1090_run0_eq : (box27686_21_gram1089_left.bind (run row27686Orientation.signs 32 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081408197318731b1809840b098b0849174b793b19381939783827391738173807387a184a09840917497838173a073807376a287a175a184a1a471a371a271a051)) = box27686_21_gram1090_run0 := by decide +kernel

private def box27686_21_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1090_run0.bind (run row27686Orientation.signs 32 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081))).map Grid.toRows)
private def box27686_21_gram1090_run32 : Option (Grid 12) := box27686_21_gram1090_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1090_run32_eq : (box27686_21_gram1090_run0.bind (run row27686Orientation.signs 32 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081)) = box27686_21_gram1090_run32 := by decide +kernel

private def box27686_21_gram1090_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1090_run32.bind (run row27686Orientation.signs 18 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281))).map Grid.toRows)
private def box27686_21_gram1090_run64 : Option (Grid 12) := box27686_21_gram1090_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1090_run64_eq : (box27686_21_gram1090_run32.bind (run row27686Orientation.signs 18 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281)) = box27686_21_gram1090_run64 := by decide +kernel

private theorem box27686_21_gram1090_run : box27686_21_gram1089_left.bind (run row27686Orientation.signs 82 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081408197318731b1809840b098b0849174b793b19381939783827391738173807387a184a09840917497838173a073807376a287a175a184a1a471a371a271a051) = box27686_21_gram1090_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081408197318731b1809840b098b0849174b793b19381939783827391738173807387a184a09840917497838173a073807376a287a175a184a1a471a371a271a051 box27686_21_gram1090_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081 box27686_21_gram1090_run32_eq (box27686_21_gram1090_run64_eq))

def box27686_21_gram1090 : Tree 12 := .close 82 0x762076b960a996b7a087b795a68570849783769296726072b56287a185a152a1b781b281708140819571847182715271a941974187418541903192a08490a9802180a940b19884a782a7b1979174819397839183817380737653637287a154a1b781a081408197318731b1809840b098b0849174b793b19381939783827391738173807387a184a09840917497838173a073807376a287a175a184a1a471a371a271a051
private theorem box27686_21_gram1090_checked : box27686_21_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1090_run (by decide +kernel)

private def box27686_21_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1089_right.bind (run row27686Orientation.signs 8 0x3270607254717051a67575a1a471a051))).map Grid.toRows)
private def box27686_21_gram1091_run0 : Option (Grid 12) := box27686_21_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1091_run0_eq : (box27686_21_gram1089_right.bind (run row27686Orientation.signs 8 0x3270607254717051a67575a1a471a051)) = box27686_21_gram1091_run0 := by decide +kernel

private theorem box27686_21_gram1091_run : box27686_21_gram1089_right.bind (run row27686Orientation.signs 8 0x3270607254717051a67575a1a471a051) = box27686_21_gram1091_run0 :=
  box27686_21_gram1091_run0_eq

private def box27686_21_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1091_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1091_left : Option (Grid 12) := box27686_21_gram1091_leftRows.map Grid.ofRows
private theorem box27686_21_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1091_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1091_left := by decide +kernel

private def box27686_21_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1091_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1091_right : Option (Grid 12) := box27686_21_gram1091_rightRows.map Grid.ofRows
private theorem box27686_21_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1091_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1091_right := by decide +kernel

private def box27686_21_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1091_left.bind (run row27686Orientation.signs 32 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b398917497838173807387a18193817387a19840917481939783817387a1917481939783817387a1a27184a0917497838173807387a1849381939143327043a7a073a3717031))).map Grid.toRows)
private def box27686_21_gram1092_run0 : Option (Grid 12) := box27686_21_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1092_run0_eq : (box27686_21_gram1091_left.bind (run row27686Orientation.signs 32 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b398917497838173807387a18193817387a19840917481939783817387a1917481939783817387a1a27184a0917497838173807387a1849381939143327043a7a073a3717031)) = box27686_21_gram1092_run0 := by decide +kernel

private def box27686_21_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1092_run0.bind (run row27686Orientation.signs 32 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b39891749783))).map Grid.toRows)
private def box27686_21_gram1092_run32 : Option (Grid 12) := box27686_21_gram1092_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1092_run32_eq : (box27686_21_gram1092_run0.bind (run row27686Orientation.signs 32 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b39891749783)) = box27686_21_gram1092_run32 := by decide +kernel

private def box27686_21_gram1092_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1092_run32.bind (run row27686Orientation.signs 12 0xb19882a7b597b197819397838273917387a1b78195719731))).map Grid.toRows)
private def box27686_21_gram1092_run64 : Option (Grid 12) := box27686_21_gram1092_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1092_run64_eq : (box27686_21_gram1092_run32.bind (run row27686Orientation.signs 12 0xb19882a7b597b197819397838273917387a1b78195719731)) = box27686_21_gram1092_run64 := by decide +kernel

private theorem box27686_21_gram1092_run : box27686_21_gram1091_left.bind (run row27686Orientation.signs 76 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b398917497838173807387a18193817387a19840917481939783817387a1917481939783817387a1a27184a0917497838173807387a1849381939143327043a7a073a3717031) = box27686_21_gram1092_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b398917497838173807387a18193817387a19840917481939783817387a1917481939783817387a1a27184a0917497838173807387a1849381939143327043a7a073a3717031 box27686_21_gram1092_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b39891749783 box27686_21_gram1092_run32_eq (box27686_21_gram1092_run64_eq))

private def box27686_21_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1092_run64 0 0 1 7 (-53528895305238) false).map Grid.toRows)
private def box27686_21_gram1092_left : Option (Grid 12) := box27686_21_gram1092_leftRows.map Grid.ofRows
private theorem box27686_21_gram1092_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1092_run64 0 0 1 7 (-53528895305238) false = box27686_21_gram1092_left := by decide +kernel

private def box27686_21_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1092_run64 0 0 1 7 (-53528895305238) true).map Grid.toRows)
private def box27686_21_gram1092_right : Option (Grid 12) := box27686_21_gram1092_rightRows.map Grid.ofRows
private theorem box27686_21_gram1092_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1092_run64 0 0 1 7 (-53528895305238) true = box27686_21_gram1092_right := by decide +kernel

private def box27686_21_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1092_left.bind (run row27686Orientation.signs 5 0x52b65273b28153713271))).map Grid.toRows)
private def box27686_21_gram1093_run0 : Option (Grid 12) := box27686_21_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1093_run0_eq : (box27686_21_gram1092_left.bind (run row27686Orientation.signs 5 0x52b65273b28153713271)) = box27686_21_gram1093_run0 := by decide +kernel

private theorem box27686_21_gram1093_run : box27686_21_gram1092_left.bind (run row27686Orientation.signs 5 0x52b65273b28153713271) = box27686_21_gram1093_run0 :=
  box27686_21_gram1093_run0_eq

def box27686_21_gram1093 : Tree 12 := .close 5 0x52b65273b28153713271
private theorem box27686_21_gram1093_checked : box27686_21_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1092_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1093_run (by decide +kernel)

private def box27686_21_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1092_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2815371))).map Grid.toRows)
private def box27686_21_gram1094_run0 : Option (Grid 12) := box27686_21_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1094_run0_eq : (box27686_21_gram1092_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2815371)) = box27686_21_gram1094_run0 := by decide +kernel

private theorem box27686_21_gram1094_run : box27686_21_gram1092_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2815371) = box27686_21_gram1094_run0 :=
  box27686_21_gram1094_run0_eq

def box27686_21_gram1094 : Tree 12 := .close 5 0x52b6527375a1b2815371
private theorem box27686_21_gram1094_checked : box27686_21_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1092_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1094_run (by decide +kernel)

def box27686_21_gram1092 : Tree 12 := .split 76 0xb19882a7b597b197819397838273917387a1b78195719731b198b1979174819397839173817387a1b7819731873198409174b19381939783b18391738173807387a19174b7939783817387a184a021a08193b398917497838173807387a18193817387a19840917481939783817387a1917481939783817387a1a27184a0917497838173807387a1849381939143327043a7a073a3717031 1 7 (-53528895305238) box27686_21_gram1093 box27686_21_gram1094
private theorem box27686_21_gram1092_checked : box27686_21_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1091_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1092_run box27686_21_gram1092_left_eq box27686_21_gram1092_right_eq box27686_21_gram1093_checked box27686_21_gram1094_checked

private def box27686_21_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1091_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271a62184a092a08490a980a9402130817380739753954391439043615287a152a19571a271543140313270213043a7978352738173a0739143a371537132717031))).map Grid.toRows)
private def box27686_21_gram1095_run0 : Option (Grid 12) := box27686_21_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1095_run0_eq : (box27686_21_gram1091_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271a62184a092a08490a980a9402130817380739753954391439043615287a152a19571a271543140313270213043a7978352738173a0739143a371537132717031)) = box27686_21_gram1095_run0 := by decide +kernel

private def box27686_21_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1095_run0.bind (run row27686Orientation.signs 22 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271))).map Grid.toRows)
private def box27686_21_gram1095_run32 : Option (Grid 12) := box27686_21_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1095_run32_eq : (box27686_21_gram1095_run0.bind (run row27686Orientation.signs 22 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271)) = box27686_21_gram1095_run32 := by decide +kernel

private theorem box27686_21_gram1095_run : box27686_21_gram1091_right.bind (run row27686Orientation.signs 54 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271a62184a092a08490a980a9402130817380739753954391439043615287a152a19571a271543140313270213043a7978352738173a0739143a371537132717031) = box27686_21_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271a62184a092a08490a980a9402130817380739753954391439043615287a152a19571a271543140313270213043a7978352738173a0739143a371537132717031 box27686_21_gram1095_run0_eq (box27686_21_gram1095_run32_eq)

def box27686_21_gram1095 : Tree 12 := .close 54 0x76217680618086b960a996b89675617581939783a6218621762182a0a980984061a58073769287a19571a271a62184a092a08490a980a9402130817380739753954391439043615287a152a19571a271543140313270213043a7978352738173a0739143a371537132717031
private theorem box27686_21_gram1095_checked : box27686_21_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1095_run (by decide +kernel)

def box27686_21_gram1091 : Tree 12 := .split 8 0x3270607254717051a67575a1a471a051 3 7 (106995350528191) box27686_21_gram1092 box27686_21_gram1095
private theorem box27686_21_gram1091_checked : box27686_21_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1089_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1091_run box27686_21_gram1091_left_eq box27686_21_gram1091_right_eq box27686_21_gram1092_checked box27686_21_gram1095_checked

def box27686_21_gram1089 : Tree 12 := .split 20 0xb083b398984084a08490983021308073507387a14031327087a3a07375a1a471a371437187317031 1 10 (104969822908416) box27686_21_gram1090 box27686_21_gram1091
private theorem box27686_21_gram1089_checked : box27686_21_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1087_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1089_run box27686_21_gram1089_left_eq box27686_21_gram1089_right_eq box27686_21_gram1090_checked box27686_21_gram1091_checked

def box27686_21_gram1087 : Tree 12 := .split 9 0x92303210a051a27321735043a37143713271 1 7 (-59244553927813) box27686_21_gram1088 box27686_21_gram1089
private theorem box27686_21_gram1087_checked : box27686_21_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1079_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1087_run box27686_21_gram1087_left_eq box27686_21_gram1087_right_eq box27686_21_gram1088_checked box27686_21_gram1089_checked

def box27686_21_gram1079 : Tree 12 := .split 2 0x54a1a471 3 7 (101062625376039) box27686_21_gram1080 box27686_21_gram1087
private theorem box27686_21_gram1079_checked : box27686_21_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1073_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1079_run box27686_21_gram1079_left_eq box27686_21_gram1079_right_eq box27686_21_gram1080_checked box27686_21_gram1087_checked

def box27686_21_gram1073 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram1074 box27686_21_gram1079
theorem box27686_21_gram1073_checked : box27686_21_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1072_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1073_run box27686_21_gram1073_left_eq box27686_21_gram1073_right_eq box27686_21_gram1074_checked box27686_21_gram1079_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
