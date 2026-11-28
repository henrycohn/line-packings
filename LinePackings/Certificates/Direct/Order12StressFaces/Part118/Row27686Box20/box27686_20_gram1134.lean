module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1133_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031))).map Grid.toRows)
private def box27686_20_gram1134_run0 : Option (Grid 12) := box27686_20_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1134_run0_eq : (box27686_20_gram1133_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031)) = box27686_20_gram1134_run0 := by decide +kernel

private theorem box27686_20_gram1134_run : box27686_20_gram1133_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031) = box27686_20_gram1134_run0 :=
  box27686_20_gram1134_run0_eq

private def box27686_20_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1134_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram1134_left : Option (Grid 12) := box27686_20_gram1134_leftRows.map Grid.ofRows
private theorem box27686_20_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1134_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1134_left := by decide +kernel

private def box27686_20_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1134_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram1134_right : Option (Grid 12) := box27686_20_gram1134_rightRows.map Grid.ofRows
private theorem box27686_20_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1134_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1134_right := by decide +kernel

private def box27686_20_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1134_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_20_gram1135_run0 : Option (Grid 12) := box27686_20_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1135_run0_eq : (box27686_20_gram1134_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_20_gram1135_run0 := by decide +kernel

private theorem box27686_20_gram1135_run : box27686_20_gram1134_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_20_gram1135_run0 :=
  box27686_20_gram1135_run0_eq

private def box27686_20_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1135_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram1135_left : Option (Grid 12) := box27686_20_gram1135_leftRows.map Grid.ofRows
private theorem box27686_20_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1135_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1135_left := by decide +kernel

private def box27686_20_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1135_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram1135_right : Option (Grid 12) := box27686_20_gram1135_rightRows.map Grid.ofRows
private theorem box27686_20_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1135_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1135_right := by decide +kernel

private def box27686_20_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1135_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_20_gram1136_run0 : Option (Grid 12) := box27686_20_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1136_run0_eq : (box27686_20_gram1135_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_20_gram1136_run0 := by decide +kernel

private theorem box27686_20_gram1136_run : box27686_20_gram1135_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_20_gram1136_run0 :=
  box27686_20_gram1136_run0_eq

private def box27686_20_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1136_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1136_left : Option (Grid 12) := box27686_20_gram1136_leftRows.map Grid.ofRows
private theorem box27686_20_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1136_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1136_left := by decide +kernel

private def box27686_20_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1136_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1136_right : Option (Grid 12) := box27686_20_gram1136_rightRows.map Grid.ofRows
private theorem box27686_20_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1136_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1136_right := by decide +kernel

private def box27686_20_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1136_left.bind (run row27686Orientation.signs 26 0xa094a0848493a98398739073a341a490a9409740981087a3a983a07380739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram1137_run0 : Option (Grid 12) := box27686_20_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1137_run0_eq : (box27686_20_gram1136_left.bind (run row27686Orientation.signs 26 0xa094a0848493a98398739073a341a490a9409740981087a3a983a07380739871a3414031974087a39143a471a371437197417031)) = box27686_20_gram1137_run0 := by decide +kernel

private theorem box27686_20_gram1137_run : box27686_20_gram1136_left.bind (run row27686Orientation.signs 26 0xa094a0848493a98398739073a341a490a9409740981087a3a983a07380739871a3414031974087a39143a471a371437197417031) = box27686_20_gram1137_run0 :=
  box27686_20_gram1137_run0_eq

def box27686_20_gram1137 : Tree 12 := .close 26 0xa094a0848493a98398739073a341a490a9409740981087a3a983a07380739871a3414031974087a39143a471a371437197417031
private theorem box27686_20_gram1137_checked : box27686_20_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1136_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1137_run (by decide +kernel)

private def box27686_20_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1136_right.bind (run row27686Orientation.signs 14 0x87a3a3418793974098108073403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_20_gram1138_run0 : Option (Grid 12) := box27686_20_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1138_run0_eq : (box27686_20_gram1136_right.bind (run row27686Orientation.signs 14 0x87a3a3418793974098108073403187a39143a471a371437197417031)) = box27686_20_gram1138_run0 := by decide +kernel

private theorem box27686_20_gram1138_run : box27686_20_gram1136_right.bind (run row27686Orientation.signs 14 0x87a3a3418793974098108073403187a39143a471a371437197417031) = box27686_20_gram1138_run0 :=
  box27686_20_gram1138_run0_eq

private def box27686_20_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1138_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1138_left : Option (Grid 12) := box27686_20_gram1138_leftRows.map Grid.ofRows
private theorem box27686_20_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1138_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1138_left := by decide +kernel

private def box27686_20_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1138_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1138_right : Option (Grid 12) := box27686_20_gram1138_rightRows.map Grid.ofRows
private theorem box27686_20_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1138_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1138_right := by decide +kernel

private def box27686_20_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1138_left.bind (run row27686Orientation.signs 6 0xa094a9839873a073a471a371))).map Grid.toRows)
private def box27686_20_gram1139_run0 : Option (Grid 12) := box27686_20_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1139_run0_eq : (box27686_20_gram1138_left.bind (run row27686Orientation.signs 6 0xa094a9839873a073a471a371)) = box27686_20_gram1139_run0 := by decide +kernel

private theorem box27686_20_gram1139_run : box27686_20_gram1138_left.bind (run row27686Orientation.signs 6 0xa094a9839873a073a471a371) = box27686_20_gram1139_run0 :=
  box27686_20_gram1139_run0_eq

def box27686_20_gram1139 : Tree 12 := .close 6 0xa094a9839873a073a471a371
private theorem box27686_20_gram1139_checked : box27686_20_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1138_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1139_run (by decide +kernel)

private def box27686_20_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1138_right.bind (run row27686Orientation.signs 18 0xa09490a3a983a073a091a341a490a940917497a3a9839873a0739073a471a051a341a940))).map Grid.toRows)
private def box27686_20_gram1140_run0 : Option (Grid 12) := box27686_20_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1140_run0_eq : (box27686_20_gram1138_right.bind (run row27686Orientation.signs 18 0xa09490a3a983a073a091a341a490a940917497a3a9839873a0739073a471a051a341a940)) = box27686_20_gram1140_run0 := by decide +kernel

private theorem box27686_20_gram1140_run : box27686_20_gram1138_right.bind (run row27686Orientation.signs 18 0xa09490a3a983a073a091a341a490a940917497a3a9839873a0739073a471a051a341a940) = box27686_20_gram1140_run0 :=
  box27686_20_gram1140_run0_eq

def box27686_20_gram1140 : Tree 12 := .close 18 0xa09490a3a983a073a091a341a490a940917497a3a9839873a0739073a471a051a341a940
private theorem box27686_20_gram1140_checked : box27686_20_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1138_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1140_run (by decide +kernel)

def box27686_20_gram1138 : Tree 12 := .split 14 0x87a3a3418793974098108073403187a39143a471a371437197417031 1 10 (127490167093844) box27686_20_gram1139 box27686_20_gram1140
private theorem box27686_20_gram1138_checked : box27686_20_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1136_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1138_run box27686_20_gram1138_left_eq box27686_20_gram1138_right_eq box27686_20_gram1139_checked box27686_20_gram1140_checked

def box27686_20_gram1136 : Tree 12 := .split 1 0x9173 1 7 (-104582511931713) box27686_20_gram1137 box27686_20_gram1138
private theorem box27686_20_gram1136_checked : box27686_20_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1135_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1136_run box27686_20_gram1136_left_eq box27686_20_gram1136_right_eq box27686_20_gram1137_checked box27686_20_gram1138_checked

private def box27686_20_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1135_right.bind (run row27686Orientation.signs 5 0x9741a341403191734371))).map Grid.toRows)
private def box27686_20_gram1141_run0 : Option (Grid 12) := box27686_20_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1141_run0_eq : (box27686_20_gram1135_right.bind (run row27686Orientation.signs 5 0x9741a341403191734371)) = box27686_20_gram1141_run0 := by decide +kernel

private theorem box27686_20_gram1141_run : box27686_20_gram1135_right.bind (run row27686Orientation.signs 5 0x9741a341403191734371) = box27686_20_gram1141_run0 :=
  box27686_20_gram1141_run0_eq

private def box27686_20_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1141_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1141_left : Option (Grid 12) := box27686_20_gram1141_leftRows.map Grid.ofRows
private theorem box27686_20_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1141_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1141_left := by decide +kernel

private def box27686_20_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1141_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1141_right : Option (Grid 12) := box27686_20_gram1141_rightRows.map Grid.ofRows
private theorem box27686_20_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1141_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1141_right := by decide +kernel

private def box27686_20_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1141_left.bind (run row27686Orientation.signs 14 0xa094a9839871a3414031974087a39173a0739143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1142_run0 : Option (Grid 12) := box27686_20_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1142_run0_eq : (box27686_20_gram1141_left.bind (run row27686Orientation.signs 14 0xa094a9839871a3414031974087a39173a0739143a471a37143717031)) = box27686_20_gram1142_run0 := by decide +kernel

private theorem box27686_20_gram1142_run : box27686_20_gram1141_left.bind (run row27686Orientation.signs 14 0xa094a9839871a3414031974087a39173a0739143a471a37143717031) = box27686_20_gram1142_run0 :=
  box27686_20_gram1142_run0_eq

def box27686_20_gram1142 : Tree 12 := .close 14 0xa094a9839871a3414031974087a39173a0739143a471a37143717031
private theorem box27686_20_gram1142_checked : box27686_20_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1141_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1142_run (by decide +kernel)

private def box27686_20_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1141_right.bind (run row27686Orientation.signs 32 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490a940a08484938193a983978398739173907380738471a341a4909740917497a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1143_run0 : Option (Grid 12) := box27686_20_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1143_run0_eq : (box27686_20_gram1141_right.bind (run row27686Orientation.signs 32 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490a940a08484938193a983978398739173907380738471a341a4909740917497a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031)) = box27686_20_gram1143_run0 := by decide +kernel

private def box27686_20_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1143_run0.bind (run row27686Orientation.signs 16 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490))).map Grid.toRows)
private def box27686_20_gram1143_run32 : Option (Grid 12) := box27686_20_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1143_run32_eq : (box27686_20_gram1143_run0.bind (run row27686Orientation.signs 16 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490)) = box27686_20_gram1143_run32 := by decide +kernel

private theorem box27686_20_gram1143_run : box27686_20_gram1141_right.bind (run row27686Orientation.signs 48 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490a940a08484938193a983978398739173907380738471a341a4909740917497a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031) = box27686_20_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490a940a08484938193a983978398739173907380738471a341a4909740917497a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031 box27686_20_gram1143_run0_eq (box27686_20_gram1143_run32_eq)

def box27686_20_gram1143 : Tree 12 := .close 48 0xa094a084a9838073a091a471a3419031a398a174917497839873917387a1a490a940a08484938193a983978398739173907380738471a341a4909740917497a387a387938493a9839871a3414031a940974087a3a0739143a471a37143717031
private theorem box27686_20_gram1143_checked : box27686_20_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1141_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1143_run (by decide +kernel)

def box27686_20_gram1141 : Tree 12 := .split 5 0x9741a341403191734371 1 7 (-104582511931713) box27686_20_gram1142 box27686_20_gram1143
private theorem box27686_20_gram1141_checked : box27686_20_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1135_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1141_run box27686_20_gram1141_left_eq box27686_20_gram1141_right_eq box27686_20_gram1142_checked box27686_20_gram1143_checked

def box27686_20_gram1135 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (29467159600769) box27686_20_gram1136 box27686_20_gram1141
private theorem box27686_20_gram1135_checked : box27686_20_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1134_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1135_run box27686_20_gram1135_left_eq box27686_20_gram1135_right_eq box27686_20_gram1136_checked box27686_20_gram1141_checked

private def box27686_20_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1134_right.bind (run row27686Orientation.signs 4 0xa940a073a471a341))).map Grid.toRows)
private def box27686_20_gram1144_run0 : Option (Grid 12) := box27686_20_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1144_run0_eq : (box27686_20_gram1134_right.bind (run row27686Orientation.signs 4 0xa940a073a471a341)) = box27686_20_gram1144_run0 := by decide +kernel

private theorem box27686_20_gram1144_run : box27686_20_gram1134_right.bind (run row27686Orientation.signs 4 0xa940a073a471a341) = box27686_20_gram1144_run0 :=
  box27686_20_gram1144_run0_eq

private def box27686_20_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1144_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram1144_left : Option (Grid 12) := box27686_20_gram1144_leftRows.map Grid.ofRows
private theorem box27686_20_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1144_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1144_left := by decide +kernel

private def box27686_20_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1144_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram1144_right : Option (Grid 12) := box27686_20_gram1144_rightRows.map Grid.ofRows
private theorem box27686_20_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1144_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1144_right := by decide +kernel

private def box27686_20_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1144_left.bind (run row27686Orientation.signs 6 0x97a34031a94087a3a0737031))).map Grid.toRows)
private def box27686_20_gram1145_run0 : Option (Grid 12) := box27686_20_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1145_run0_eq : (box27686_20_gram1144_left.bind (run row27686Orientation.signs 6 0x97a34031a94087a3a0737031)) = box27686_20_gram1145_run0 := by decide +kernel

private theorem box27686_20_gram1145_run : box27686_20_gram1144_left.bind (run row27686Orientation.signs 6 0x97a34031a94087a3a0737031) = box27686_20_gram1145_run0 :=
  box27686_20_gram1145_run0_eq

private def box27686_20_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1145_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1145_left : Option (Grid 12) := box27686_20_gram1145_leftRows.map Grid.ofRows
private theorem box27686_20_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1145_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1145_left := by decide +kernel

private def box27686_20_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1145_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1145_right : Option (Grid 12) := box27686_20_gram1145_rightRows.map Grid.ofRows
private theorem box27686_20_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1145_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1145_right := by decide +kernel

private def box27686_20_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1145_left.bind (run row27686Orientation.signs 19 0xa9409740984084a787a387938493a3414031327097409810a073807350739143a47143717031))).map Grid.toRows)
private def box27686_20_gram1146_run0 : Option (Grid 12) := box27686_20_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1146_run0_eq : (box27686_20_gram1145_left.bind (run row27686Orientation.signs 19 0xa9409740984084a787a387938493a3414031327097409810a073807350739143a47143717031)) = box27686_20_gram1146_run0 := by decide +kernel

private theorem box27686_20_gram1146_run : box27686_20_gram1145_left.bind (run row27686Orientation.signs 19 0xa9409740984084a787a387938493a3414031327097409810a073807350739143a47143717031) = box27686_20_gram1146_run0 :=
  box27686_20_gram1146_run0_eq

private def box27686_20_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1146_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1146_left : Option (Grid 12) := box27686_20_gram1146_leftRows.map Grid.ofRows
private theorem box27686_20_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1146_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1146_left := by decide +kernel

private def box27686_20_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1146_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1146_right : Option (Grid 12) := box27686_20_gram1146_rightRows.map Grid.ofRows
private theorem box27686_20_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1146_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1146_right := by decide +kernel

private def box27686_20_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1146_left.bind (run row27686Orientation.signs 13 0xa09490a3a983a073a341a490a94090a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_20_gram1147_run0 : Option (Grid 12) := box27686_20_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1147_run0_eq : (box27686_20_gram1146_left.bind (run row27686Orientation.signs 13 0xa09490a3a983a073a341a490a94090a3a983a073a471a051a341)) = box27686_20_gram1147_run0 := by decide +kernel

private theorem box27686_20_gram1147_run : box27686_20_gram1146_left.bind (run row27686Orientation.signs 13 0xa09490a3a983a073a341a490a94090a3a983a073a471a051a341) = box27686_20_gram1147_run0 :=
  box27686_20_gram1147_run0_eq

def box27686_20_gram1147 : Tree 12 := .close 13 0xa09490a3a983a073a341a490a94090a3a983a073a471a051a341
private theorem box27686_20_gram1147_checked : box27686_20_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1146_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1147_run (by decide +kernel)

private def box27686_20_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1146_right.bind (run row27686Orientation.signs 6 0xa34187a375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1148_run0 : Option (Grid 12) := box27686_20_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1148_run0_eq : (box27686_20_gram1146_right.bind (run row27686Orientation.signs 6 0xa34187a375a1a471a051a341)) = box27686_20_gram1148_run0 := by decide +kernel

private theorem box27686_20_gram1148_run : box27686_20_gram1146_right.bind (run row27686Orientation.signs 6 0xa34187a375a1a471a051a341) = box27686_20_gram1148_run0 :=
  box27686_20_gram1148_run0_eq

private def box27686_20_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1148_run0 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1148_left : Option (Grid 12) := box27686_20_gram1148_leftRows.map Grid.ofRows
private theorem box27686_20_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1148_run0 0 0 3 7 (23527166248751) false = box27686_20_gram1148_left := by decide +kernel

private def box27686_20_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1148_run0 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1148_right : Option (Grid 12) := box27686_20_gram1148_rightRows.map Grid.ofRows
private theorem box27686_20_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1148_run0 0 0 3 7 (23527166248751) true = box27686_20_gram1148_right := by decide +kernel

private def box27686_20_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1148_left.bind (run row27686Orientation.signs 28 0xa15252b6b2a3b573a27352732173ba81b781b7a8b398b1988793b1938193ba8398739173a341327097409140b39887a39873907343717031))).map Grid.toRows)
private def box27686_20_gram1149_run0 : Option (Grid 12) := box27686_20_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1149_run0_eq : (box27686_20_gram1148_left.bind (run row27686Orientation.signs 28 0xa15252b6b2a3b573a27352732173ba81b781b7a8b398b1988793b1938193ba8398739173a341327097409140b39887a39873907343717031)) = box27686_20_gram1149_run0 := by decide +kernel

private theorem box27686_20_gram1149_run : box27686_20_gram1148_left.bind (run row27686Orientation.signs 28 0xa15252b6b2a3b573a27352732173ba81b781b7a8b398b1988793b1938193ba8398739173a341327097409140b39887a39873907343717031) = box27686_20_gram1149_run0 :=
  box27686_20_gram1149_run0_eq

def box27686_20_gram1149 : Tree 12 := .close 28 0xa15252b6b2a3b573a27352732173ba81b781b7a8b398b1988793b1938193ba8398739173a341327097409140b39887a39873907343717031
private theorem box27686_20_gram1149_checked : box27686_20_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1148_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1149_run (by decide +kernel)

private def box27686_20_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1148_right.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a2735273b3a9b7a8b39875a3ba83a983b7839873a341a9409740b39887a39873a0739073537143717031))).map Grid.toRows)
private def box27686_20_gram1150_run0 : Option (Grid 12) := box27686_20_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1150_run0_eq : (box27686_20_gram1148_right.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a2735273b3a9b7a8b39875a3ba83a983b7839873a341a9409740b39887a39873a0739073537143717031)) = box27686_20_gram1150_run0 := by decide +kernel

private theorem box27686_20_gram1150_run : box27686_20_gram1148_right.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a2735273b3a9b7a8b39875a3ba83a983b7839873a341a9409740b39887a39873a0739073537143717031) = box27686_20_gram1150_run0 :=
  box27686_20_gram1150_run0_eq

def box27686_20_gram1150 : Tree 12 := .close 25 0x52b6b2a3ba83b573a2735273b3a9b7a8b39875a3ba83a983b7839873a341a9409740b39887a39873a0739073537143717031
private theorem box27686_20_gram1150_checked : box27686_20_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1148_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1150_run (by decide +kernel)

def box27686_20_gram1148 : Tree 12 := .split 6 0xa34187a375a1a471a051a341 3 7 (23527166248751) box27686_20_gram1149 box27686_20_gram1150
private theorem box27686_20_gram1148_checked : box27686_20_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1146_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1148_run box27686_20_gram1148_left_eq box27686_20_gram1148_right_eq box27686_20_gram1149_checked box27686_20_gram1150_checked

def box27686_20_gram1146 : Tree 12 := .split 19 0xa9409740984084a787a387938493a3414031327097409810a073807350739143a47143717031 1 10 (150397822255976) box27686_20_gram1147 box27686_20_gram1148
private theorem box27686_20_gram1146_checked : box27686_20_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1145_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1146_run box27686_20_gram1146_left_eq box27686_20_gram1146_right_eq box27686_20_gram1147_checked box27686_20_gram1148_checked

private def box27686_20_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1145_right.bind (run row27686Orientation.signs 22 0x9273984084a7879390739840974084a787a384932173a34140313270981080735073914375a1a47143717031))).map Grid.toRows)
private def box27686_20_gram1151_run0 : Option (Grid 12) := box27686_20_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1151_run0_eq : (box27686_20_gram1145_right.bind (run row27686Orientation.signs 22 0x9273984084a7879390739840974084a787a384932173a34140313270981080735073914375a1a47143717031)) = box27686_20_gram1151_run0 := by decide +kernel

private theorem box27686_20_gram1151_run : box27686_20_gram1145_right.bind (run row27686Orientation.signs 22 0x9273984084a7879390739840974084a787a384932173a34140313270981080735073914375a1a47143717031) = box27686_20_gram1151_run0 :=
  box27686_20_gram1151_run0_eq

private def box27686_20_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1151_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1151_left : Option (Grid 12) := box27686_20_gram1151_leftRows.map Grid.ofRows
private theorem box27686_20_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1151_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1151_left := by decide +kernel

private def box27686_20_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1151_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1151_right : Option (Grid 12) := box27686_20_gram1151_rightRows.map Grid.ofRows
private theorem box27686_20_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1151_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1151_right := by decide +kernel

private def box27686_20_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1151_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9b39890a38793b7839873a0515031a9409740b398b79497a387a392a390a38793a9839873a2735273a0735371a341a940974087a3a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_20_gram1152_run0 : Option (Grid 12) := box27686_20_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1152_run0_eq : (box27686_20_gram1151_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9b39890a38793b7839873a0515031a9409740b398b79497a387a392a390a38793a9839873a2735273a0735371a341a940974087a3a07375a1a471a371a051a341)) = box27686_20_gram1152_run0 := by decide +kernel

private def box27686_20_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1152_run0.bind (run row27686Orientation.signs 15 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9))).map Grid.toRows)
private def box27686_20_gram1152_run32 : Option (Grid 12) := box27686_20_gram1152_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1152_run32_eq : (box27686_20_gram1152_run0.bind (run row27686Orientation.signs 15 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9)) = box27686_20_gram1152_run32 := by decide +kernel

private theorem box27686_20_gram1152_run : box27686_20_gram1151_left.bind (run row27686Orientation.signs 47 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9b39890a38793b7839873a0515031a9409740b398b79497a387a392a390a38793a9839873a2735273a0735371a341a940974087a3a07375a1a471a371a051a341) = box27686_20_gram1152_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9b39890a38793b7839873a0515031a9409740b398b79497a387a392a390a38793a9839873a2735273a0735371a341a940974087a3a07375a1a471a371a051a341 box27686_20_gram1152_run0_eq (box27686_20_gram1152_run32_eq)

def box27686_20_gram1152 : Tree 12 := .close 47 0xa15252b6b2a3b573b792ba32b3a9b7a8b265b2a3ba83b57392a0a940b3a9b39890a38793b7839873a0515031a9409740b398b79497a387a392a390a38793a9839873a2735273a0735371a341a940974087a3a07375a1a471a371a051a341
private theorem box27686_20_gram1152_checked : box27686_20_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1151_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1152_run (by decide +kernel)

private def box27686_20_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1151_right.bind (run row27686Orientation.signs 5 0xa34161a5a67575a1a471))).map Grid.toRows)
private def box27686_20_gram1153_run0 : Option (Grid 12) := box27686_20_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1153_run0_eq : (box27686_20_gram1151_right.bind (run row27686Orientation.signs 5 0xa34161a5a67575a1a471)) = box27686_20_gram1153_run0 := by decide +kernel

private theorem box27686_20_gram1153_run : box27686_20_gram1151_right.bind (run row27686Orientation.signs 5 0xa34161a5a67575a1a471) = box27686_20_gram1153_run0 :=
  box27686_20_gram1153_run0_eq

private def box27686_20_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1153_run0 0 0 3 7 (23527166248751) false).map Grid.toRows)
private def box27686_20_gram1153_left : Option (Grid 12) := box27686_20_gram1153_leftRows.map Grid.ofRows
private theorem box27686_20_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1153_run0 0 0 3 7 (23527166248751) false = box27686_20_gram1153_left := by decide +kernel

private def box27686_20_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1153_run0 0 0 3 7 (23527166248751) true).map Grid.toRows)
private def box27686_20_gram1153_right : Option (Grid 12) := box27686_20_gram1153_rightRows.map Grid.ofRows
private theorem box27686_20_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1153_run0 0 0 3 7 (23527166248751) true = box27686_20_gram1153_right := by decide +kernel

private def box27686_20_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1153_left.bind (run row27686Orientation.signs 32 0x8162869196719761826176219740914086b996b861a590a3819398739671a651a6218621a9409740914061a590a3819398738273917376a2a621a9409740914061a5a62187a3a2732173a073a3414031327043717031))).map Grid.toRows)
private def box27686_20_gram1154_run0 : Option (Grid 12) := box27686_20_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1154_run0_eq : (box27686_20_gram1153_left.bind (run row27686Orientation.signs 32 0x8162869196719761826176219740914086b996b861a590a3819398739671a651a6218621a9409740914061a590a3819398738273917376a2a621a9409740914061a5a62187a3a2732173a073a3414031327043717031)) = box27686_20_gram1154_run0 := by decide +kernel

private def box27686_20_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1154_run0.bind (run row27686Orientation.signs 11 0x8162869196719761826176219740914086b996b861a5))).map Grid.toRows)
private def box27686_20_gram1154_run32 : Option (Grid 12) := box27686_20_gram1154_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1154_run32_eq : (box27686_20_gram1154_run0.bind (run row27686Orientation.signs 11 0x8162869196719761826176219740914086b996b861a5)) = box27686_20_gram1154_run32 := by decide +kernel

private theorem box27686_20_gram1154_run : box27686_20_gram1153_left.bind (run row27686Orientation.signs 43 0x8162869196719761826176219740914086b996b861a590a3819398739671a651a6218621a9409740914061a590a3819398738273917376a2a621a9409740914061a5a62187a3a2732173a073a3414031327043717031) = box27686_20_gram1154_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8162869196719761826176219740914086b996b861a590a3819398739671a651a6218621a9409740914061a590a3819398738273917376a2a621a9409740914061a5a62187a3a2732173a073a3414031327043717031 box27686_20_gram1154_run0_eq (box27686_20_gram1154_run32_eq)

def box27686_20_gram1154 : Tree 12 := .close 43 0x8162869196719761826176219740914086b996b861a590a3819398739671a651a6218621a9409740914061a590a3819398738273917376a2a621a9409740914061a5a62187a3a2732173a073a3414031327043717031
private theorem box27686_20_gram1154_checked : box27686_20_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1153_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1154_run (by decide +kernel)

private def box27686_20_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1153_right.bind (run row27686Orientation.signs 32 0x5296957395629671762192a0974096b861a5a621862161a58193987382739173907376a2a6219740914061a587a392a3a27352732173a3414031a6213270a940a2732173a0735371437170313270))).map Grid.toRows)
private def box27686_20_gram1155_run0 : Option (Grid 12) := box27686_20_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1155_run0_eq : (box27686_20_gram1153_right.bind (run row27686Orientation.signs 32 0x5296957395629671762192a0974096b861a5a621862161a58193987382739173907376a2a6219740914061a587a392a3a27352732173a3414031a6213270a940a2732173a0735371437170313270)) = box27686_20_gram1155_run0 := by decide +kernel

private def box27686_20_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1155_run0.bind (run row27686Orientation.signs 7 0x5296957395629671762192a09740))).map Grid.toRows)
private def box27686_20_gram1155_run32 : Option (Grid 12) := box27686_20_gram1155_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1155_run32_eq : (box27686_20_gram1155_run0.bind (run row27686Orientation.signs 7 0x5296957395629671762192a09740)) = box27686_20_gram1155_run32 := by decide +kernel

private theorem box27686_20_gram1155_run : box27686_20_gram1153_right.bind (run row27686Orientation.signs 39 0x5296957395629671762192a0974096b861a5a621862161a58193987382739173907376a2a6219740914061a587a392a3a27352732173a3414031a6213270a940a2732173a0735371437170313270) = box27686_20_gram1155_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x5296957395629671762192a0974096b861a5a621862161a58193987382739173907376a2a6219740914061a587a392a3a27352732173a3414031a6213270a940a2732173a0735371437170313270 box27686_20_gram1155_run0_eq (box27686_20_gram1155_run32_eq)

def box27686_20_gram1155 : Tree 12 := .close 39 0x5296957395629671762192a0974096b861a5a621862161a58193987382739173907376a2a6219740914061a587a392a3a27352732173a3414031a6213270a940a2732173a0735371437170313270
private theorem box27686_20_gram1155_checked : box27686_20_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1155_run (by decide +kernel)

def box27686_20_gram1153 : Tree 12 := .split 5 0xa34161a5a67575a1a471 3 7 (23527166248751) box27686_20_gram1154 box27686_20_gram1155
private theorem box27686_20_gram1153_checked : box27686_20_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1151_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1153_run box27686_20_gram1153_left_eq box27686_20_gram1153_right_eq box27686_20_gram1154_checked box27686_20_gram1155_checked

def box27686_20_gram1151 : Tree 12 := .split 22 0x9273984084a7879390739840974084a787a384932173a34140313270981080735073914375a1a47143717031 1 10 (150397822255976) box27686_20_gram1152 box27686_20_gram1153
private theorem box27686_20_gram1151_checked : box27686_20_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1145_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1151_run box27686_20_gram1151_left_eq box27686_20_gram1151_right_eq box27686_20_gram1152_checked box27686_20_gram1153_checked

def box27686_20_gram1145 : Tree 12 := .split 6 0x97a34031a94087a3a0737031 1 7 (-104582511931713) box27686_20_gram1146 box27686_20_gram1151
private theorem box27686_20_gram1145_checked : box27686_20_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1144_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1145_run box27686_20_gram1145_left_eq box27686_20_gram1145_right_eq box27686_20_gram1146_checked box27686_20_gram1151_checked

private def box27686_20_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1144_right.bind (run row27686Orientation.signs 4 0x87a3a341403197a3))).map Grid.toRows)
private def box27686_20_gram1156_run0 : Option (Grid 12) := box27686_20_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1156_run0_eq : (box27686_20_gram1144_right.bind (run row27686Orientation.signs 4 0x87a3a341403197a3)) = box27686_20_gram1156_run0 := by decide +kernel

private theorem box27686_20_gram1156_run : box27686_20_gram1144_right.bind (run row27686Orientation.signs 4 0x87a3a341403197a3) = box27686_20_gram1156_run0 :=
  box27686_20_gram1156_run0_eq

private def box27686_20_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1156_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1156_left : Option (Grid 12) := box27686_20_gram1156_leftRows.map Grid.ofRows
private theorem box27686_20_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1156_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1156_left := by decide +kernel

private def box27686_20_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1156_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1156_right : Option (Grid 12) := box27686_20_gram1156_rightRows.map Grid.ofRows
private theorem box27686_20_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1156_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1156_right := by decide +kernel

private def box27686_20_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1156_left.bind (run row27686Orientation.signs 18 0xb783a94090739840974084a787938493403197409810a073807350739143a47143717031))).map Grid.toRows)
private def box27686_20_gram1157_run0 : Option (Grid 12) := box27686_20_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1157_run0_eq : (box27686_20_gram1156_left.bind (run row27686Orientation.signs 18 0xb783a94090739840974084a787938493403197409810a073807350739143a47143717031)) = box27686_20_gram1157_run0 := by decide +kernel

private theorem box27686_20_gram1157_run : box27686_20_gram1156_left.bind (run row27686Orientation.signs 18 0xb783a94090739840974084a787938493403197409810a073807350739143a47143717031) = box27686_20_gram1157_run0 :=
  box27686_20_gram1157_run0_eq

private def box27686_20_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1157_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1157_left : Option (Grid 12) := box27686_20_gram1157_leftRows.map Grid.ofRows
private theorem box27686_20_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1157_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1157_left := by decide +kernel

private def box27686_20_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1157_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1157_right : Option (Grid 12) := box27686_20_gram1157_rightRows.map Grid.ofRows
private theorem box27686_20_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1157_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1157_right := by decide +kernel

private def box27686_20_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1157_left.bind (run row27686Orientation.signs 7 0xa09490a3a493a983a471a051a341))).map Grid.toRows)
private def box27686_20_gram1158_run0 : Option (Grid 12) := box27686_20_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1158_run0_eq : (box27686_20_gram1157_left.bind (run row27686Orientation.signs 7 0xa09490a3a493a983a471a051a341)) = box27686_20_gram1158_run0 := by decide +kernel

private theorem box27686_20_gram1158_run : box27686_20_gram1157_left.bind (run row27686Orientation.signs 7 0xa09490a3a493a983a471a051a341) = box27686_20_gram1158_run0 :=
  box27686_20_gram1158_run0_eq

def box27686_20_gram1158 : Tree 12 := .close 7 0xa09490a3a493a983a471a051a341
private theorem box27686_20_gram1158_checked : box27686_20_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1157_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1158_run (by decide +kernel)

private def box27686_20_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1157_right.bind (run row27686Orientation.signs 24 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a3413270a94087a375a3a073a471a051a341))).map Grid.toRows)
private def box27686_20_gram1159_run0 : Option (Grid 12) := box27686_20_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1159_run0_eq : (box27686_20_gram1157_right.bind (run row27686Orientation.signs 24 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a3413270a94087a375a3a073a471a051a341)) = box27686_20_gram1159_run0 := by decide +kernel

private theorem box27686_20_gram1159_run : box27686_20_gram1157_right.bind (run row27686Orientation.signs 24 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a3413270a94087a375a3a073a471a051a341) = box27686_20_gram1159_run0 :=
  box27686_20_gram1159_run0_eq

def box27686_20_gram1159 : Tree 12 := .close 24 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a3413270a94087a375a3a073a471a051a341
private theorem box27686_20_gram1159_checked : box27686_20_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1157_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1159_run (by decide +kernel)

def box27686_20_gram1157 : Tree 12 := .split 18 0xb783a94090739840974084a787938493403197409810a073807350739143a47143717031 1 10 (150397822255976) box27686_20_gram1158 box27686_20_gram1159
private theorem box27686_20_gram1157_checked : box27686_20_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1156_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1157_run box27686_20_gram1157_left_eq box27686_20_gram1157_right_eq box27686_20_gram1158_checked box27686_20_gram1159_checked

private def box27686_20_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1156_right.bind (run row27686Orientation.signs 17 0x984084a787a384939273a34140313270a940984084a7849380735073a47143717031))).map Grid.toRows)
private def box27686_20_gram1160_run0 : Option (Grid 12) := box27686_20_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1160_run0_eq : (box27686_20_gram1156_right.bind (run row27686Orientation.signs 17 0x984084a787a384939273a34140313270a940984084a7849380735073a47143717031)) = box27686_20_gram1160_run0 := by decide +kernel

private theorem box27686_20_gram1160_run : box27686_20_gram1156_right.bind (run row27686Orientation.signs 17 0x984084a787a384939273a34140313270a940984084a7849380735073a47143717031) = box27686_20_gram1160_run0 :=
  box27686_20_gram1160_run0_eq

private def box27686_20_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1160_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1160_left : Option (Grid 12) := box27686_20_gram1160_leftRows.map Grid.ofRows
private theorem box27686_20_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1160_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1160_left := by decide +kernel

private def box27686_20_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1160_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1160_right : Option (Grid 12) := box27686_20_gram1160_rightRows.map Grid.ofRows
private theorem box27686_20_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1160_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1160_right := by decide +kernel

private def box27686_20_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1160_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83b573a2735273b79292a032a0a9409740b398b79498a397a390a3a9839873a2735371a341a940974087a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1161_run0 : Option (Grid 12) := box27686_20_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1161_run0_eq : (box27686_20_gram1160_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83b573a2735273b79292a032a0a9409740b398b79498a397a390a3a9839873a2735371a341a940974087a390a3a983a07375a1a471a051a341)) = box27686_20_gram1161_run0 := by decide +kernel

private theorem box27686_20_gram1161_run : box27686_20_gram1160_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93ba83b573a2735273b79292a032a0a9409740b398b79498a397a390a3a9839873a2735371a341a940974087a390a3a983a07375a1a471a051a341) = box27686_20_gram1161_run0 :=
  box27686_20_gram1161_run0_eq

def box27686_20_gram1161 : Tree 12 := .close 32 0x52b6b2a3ba93ba83b573a2735273b79292a032a0a9409740b398b79498a397a390a3a9839873a2735371a341a940974087a390a3a983a07375a1a471a051a341
private theorem box27686_20_gram1161_checked : box27686_20_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1161_run (by decide +kernel)

private def box27686_20_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1160_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b961a58193987321739671a621762132a061a576a2a621914061a5a2738273917321736372a62132a0974061a5a67587a375a390a3a27321735371a34132a0a940a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1162_run0 : Option (Grid 12) := box27686_20_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1162_run0_eq : (box27686_20_gram1160_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b961a58193987321739671a621762132a061a576a2a621914061a5a2738273917321736372a62132a0974061a5a67587a375a390a3a27321735371a34132a0a940a273a07375a1a471a051a341)) = box27686_20_gram1162_run0 := by decide +kernel

private def box27686_20_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1162_run0.bind (run row27686Orientation.signs 14 0x63b8b39898b6967186217621632186b961a58193987321739671a621))).map Grid.toRows)
private def box27686_20_gram1162_run32 : Option (Grid 12) := box27686_20_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1162_run32_eq : (box27686_20_gram1162_run0.bind (run row27686Orientation.signs 14 0x63b8b39898b6967186217621632186b961a58193987321739671a621)) = box27686_20_gram1162_run32 := by decide +kernel

private theorem box27686_20_gram1162_run : box27686_20_gram1160_right.bind (run row27686Orientation.signs 46 0x63b8b39898b6967186217621632186b961a58193987321739671a621762132a061a576a2a621914061a5a2738273917321736372a62132a0974061a5a67587a375a390a3a27321735371a34132a0a940a273a07375a1a471a051a341) = box27686_20_gram1162_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b8b39898b6967186217621632186b961a58193987321739671a621762132a061a576a2a621914061a5a2738273917321736372a62132a0974061a5a67587a375a390a3a27321735371a34132a0a940a273a07375a1a471a051a341 box27686_20_gram1162_run0_eq (box27686_20_gram1162_run32_eq)

def box27686_20_gram1162 : Tree 12 := .close 46 0x63b8b39898b6967186217621632186b961a58193987321739671a621762132a061a576a2a621914061a5a2738273917321736372a62132a0974061a5a67587a375a390a3a27321735371a34132a0a940a273a07375a1a471a051a341
private theorem box27686_20_gram1162_checked : box27686_20_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1162_run (by decide +kernel)

def box27686_20_gram1160 : Tree 12 := .split 17 0x984084a787a384939273a34140313270a940984084a7849380735073a47143717031 1 10 (150397822255976) box27686_20_gram1161 box27686_20_gram1162
private theorem box27686_20_gram1160_checked : box27686_20_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1156_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1160_run box27686_20_gram1160_left_eq box27686_20_gram1160_right_eq box27686_20_gram1161_checked box27686_20_gram1162_checked

def box27686_20_gram1156 : Tree 12 := .split 4 0x87a3a341403197a3 1 7 (-104582511931713) box27686_20_gram1157 box27686_20_gram1160
private theorem box27686_20_gram1156_checked : box27686_20_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1144_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1156_run box27686_20_gram1156_left_eq box27686_20_gram1156_right_eq box27686_20_gram1157_checked box27686_20_gram1160_checked

def box27686_20_gram1144 : Tree 12 := .split 4 0xa940a073a471a341 3 7 (29467159600769) box27686_20_gram1145 box27686_20_gram1156
private theorem box27686_20_gram1144_checked : box27686_20_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1134_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1144_run box27686_20_gram1144_left_eq box27686_20_gram1144_right_eq box27686_20_gram1145_checked box27686_20_gram1156_checked

def box27686_20_gram1134 : Tree 12 := .split 6 0x43714351a941a47154717031 1 10 (138943994674910) box27686_20_gram1135 box27686_20_gram1144
theorem box27686_20_gram1134_checked : box27686_20_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1133_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1134_run box27686_20_gram1134_left_eq box27686_20_gram1134_right_eq box27686_20_gram1135_checked box27686_20_gram1144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
