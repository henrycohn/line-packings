module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds

/-! # Gram checks for row 12864 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram4_right.bind (run row12864Orientation.signs 6 0x70838173b987879686959765))).map Grid.toRows)
private def box12864_14_gram30_run0 : Option (Grid 12) := box12864_14_gram30_run0Rows.map Grid.ofRows
private theorem box12864_14_gram30_run0_eq : (box12864_14_gram4_right.bind (run row12864Orientation.signs 6 0x70838173b987879686959765)) = box12864_14_gram30_run0 := by decide +kernel

private theorem box12864_14_gram30_run : box12864_14_gram4_right.bind (run row12864Orientation.signs 6 0x70838173b987879686959765) = box12864_14_gram30_run0 :=
  box12864_14_gram30_run0_eq

private def box12864_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram30_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box12864_14_gram30_left : Option (Grid 12) := box12864_14_gram30_leftRows.map Grid.ofRows
private theorem box12864_14_gram30_left_eq : splitChild? row12864Orientation.signs box12864_14_gram30_run0 0 0 4 6 (-73916127129659) false = box12864_14_gram30_left := by decide +kernel

private def box12864_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram30_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box12864_14_gram30_right : Option (Grid 12) := box12864_14_gram30_rightRows.map Grid.ofRows
private theorem box12864_14_gram30_right_eq : splitChild? row12864Orientation.signs box12864_14_gram30_run0 0 0 4 6 (-73916127129659) true = box12864_14_gram30_right := by decide +kernel

private def box12864_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram30_left.bind (run row12864Orientation.signs 20 0x312021a992b6b265326565a4a9645364a6546354645353623240403143b77465426563b465a45364))).map Grid.toRows)
private def box12864_14_gram31_run0 : Option (Grid 12) := box12864_14_gram31_run0Rows.map Grid.ofRows
private theorem box12864_14_gram31_run0_eq : (box12864_14_gram30_left.bind (run row12864Orientation.signs 20 0x312021a992b6b265326565a4a9645364a6546354645353623240403143b77465426563b465a45364)) = box12864_14_gram31_run0 := by decide +kernel

private theorem box12864_14_gram31_run : box12864_14_gram30_left.bind (run row12864Orientation.signs 20 0x312021a992b6b265326565a4a9645364a6546354645353623240403143b77465426563b465a45364) = box12864_14_gram31_run0 :=
  box12864_14_gram31_run0_eq

def box12864_14_gram31 : Tree 12 := .close 20 0x312021a992b6b265326565a4a9645364a6546354645353623240403143b77465426563b465a45364
private theorem box12864_14_gram31_checked : box12864_14_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram31_run (by decide +kernel)

private theorem box12864_14_gram32_run : box12864_14_gram30_right.bind (run row12864Orientation.signs 0 0x0) = box12864_14_gram30_right :=
  run_from_zero row12864Orientation.signs 0 box12864_14_gram30_right

private def box12864_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram30_right 0 0 5 6 (131380994893917) false).map Grid.toRows)
private def box12864_14_gram32_left : Option (Grid 12) := box12864_14_gram32_leftRows.map Grid.ofRows
private theorem box12864_14_gram32_left_eq : splitChild? row12864Orientation.signs box12864_14_gram30_right 0 0 5 6 (131380994893917) false = box12864_14_gram32_left := by decide +kernel

private def box12864_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram30_right 0 0 5 6 (131380994893917) true).map Grid.toRows)
private def box12864_14_gram32_right : Option (Grid 12) := box12864_14_gram32_rightRows.map Grid.ofRows
private theorem box12864_14_gram32_right_eq : splitChild? row12864Orientation.signs box12864_14_gram30_right 0 0 5 6 (131380994893917) true = box12864_14_gram32_right := by decide +kernel

private def box12864_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram32_left.bind (run row12864Orientation.signs 11 0x85b6b79686b597b885b6b79686b5b95285b692b6b265))).map Grid.toRows)
private def box12864_14_gram33_run0 : Option (Grid 12) := box12864_14_gram33_run0Rows.map Grid.ofRows
private theorem box12864_14_gram33_run0_eq : (box12864_14_gram32_left.bind (run row12864Orientation.signs 11 0x85b6b79686b597b885b6b79686b5b95285b692b6b265)) = box12864_14_gram33_run0 := by decide +kernel

private theorem box12864_14_gram33_run : box12864_14_gram32_left.bind (run row12864Orientation.signs 11 0x85b6b79686b597b885b6b79686b5b95285b692b6b265) = box12864_14_gram33_run0 :=
  box12864_14_gram33_run0_eq

private def box12864_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram33_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box12864_14_gram33_left : Option (Grid 12) := box12864_14_gram33_leftRows.map Grid.ofRows
private theorem box12864_14_gram33_left_eq : splitChild? row12864Orientation.signs box12864_14_gram33_run0 0 0 4 6 (-51347244694185) false = box12864_14_gram33_left := by decide +kernel

private def box12864_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram33_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box12864_14_gram33_right : Option (Grid 12) := box12864_14_gram33_rightRows.map Grid.ofRows
private theorem box12864_14_gram33_right_eq : splitChild? row12864Orientation.signs box12864_14_gram33_run0 0 0 4 6 (-51347244694185) true = box12864_14_gram33_right := by decide +kernel

private def box12864_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram33_left.bind (run row12864Orientation.signs 15 0x74a575a474a575a4b16474a56194608491a2403184b743b77465b3645364))).map Grid.toRows)
private def box12864_14_gram34_run0 : Option (Grid 12) := box12864_14_gram34_run0Rows.map Grid.ofRows
private theorem box12864_14_gram34_run0_eq : (box12864_14_gram33_left.bind (run row12864Orientation.signs 15 0x74a575a474a575a4b16474a56194608491a2403184b743b77465b3645364)) = box12864_14_gram34_run0 := by decide +kernel

private theorem box12864_14_gram34_run : box12864_14_gram33_left.bind (run row12864Orientation.signs 15 0x74a575a474a575a4b16474a56194608491a2403184b743b77465b3645364) = box12864_14_gram34_run0 :=
  box12864_14_gram34_run0_eq

private def box12864_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram34_run0 0 0 5 6 (116691140778109) false).map Grid.toRows)
private def box12864_14_gram34_left : Option (Grid 12) := box12864_14_gram34_leftRows.map Grid.ofRows
private theorem box12864_14_gram34_left_eq : splitChild? row12864Orientation.signs box12864_14_gram34_run0 0 0 5 6 (116691140778109) false = box12864_14_gram34_left := by decide +kernel

private def box12864_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram34_run0 0 0 5 6 (116691140778109) true).map Grid.toRows)
private def box12864_14_gram34_right : Option (Grid 12) := box12864_14_gram34_rightRows.map Grid.ofRows
private theorem box12864_14_gram34_right_eq : splitChild? row12864Orientation.signs box12864_14_gram34_run0 0 0 5 6 (116691140778109) true = box12864_14_gram34_right := by decide +kernel

private def box12864_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram34_left.bind (run row12864Orientation.signs 32 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420432097b884b792b682b6b79686b5b0824082b952b04232414031432097b884b785b692b682b6b79686b54265b062b95242ba97b885b692b686b5b965b465b265))).map Grid.toRows)
private def box12864_14_gram35_run0 : Option (Grid 12) := box12864_14_gram35_run0Rows.map Grid.ofRows
private theorem box12864_14_gram35_run0_eq : (box12864_14_gram34_left.bind (run row12864Orientation.signs 32 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420432097b884b792b682b6b79686b5b0824082b952b04232414031432097b884b785b692b682b6b79686b54265b062b95242ba97b885b692b686b5b965b465b265)) = box12864_14_gram35_run0 := by decide +kernel

private def box12864_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram35_run0.bind (run row12864Orientation.signs 28 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420))).map Grid.toRows)
private def box12864_14_gram35_run32 : Option (Grid 12) := box12864_14_gram35_run32Rows.map Grid.ofRows
private theorem box12864_14_gram35_run32_eq : (box12864_14_gram35_run0.bind (run row12864Orientation.signs 28 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420)) = box12864_14_gram35_run32 := by decide +kernel

private theorem box12864_14_gram35_run : box12864_14_gram34_left.bind (run row12864Orientation.signs 60 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420432097b884b792b682b6b79686b5b0824082b952b04232414031432097b884b785b692b682b6b79686b54265b062b95242ba97b885b692b686b5b965b465b265) = box12864_14_gram35_run32 :=
  run_from_eq row12864Orientation.signs 32 28 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420432097b884b792b682b6b79686b5b0824082b952b04232414031432097b884b785b692b682b6b79686b54265b062b95242ba97b885b692b686b5b965b465b265 box12864_14_gram35_run0_eq (box12864_14_gram35_run32_eq)

def box12864_14_gram35 : Tree 12 := .close 60 0xb087b7969765b9648753645370535362b062506285b0758032107596708563b4b04360436392508240825042b34082403240214021308420432097b884b792b682b6b79686b5b0824082b952b04232414031432097b884b785b692b682b6b79686b54265b062b95242ba97b885b692b686b5b965b465b265
private theorem box12864_14_gram35_checked : box12864_14_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram35_run (by decide +kernel)

private def box12864_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram34_right.bind (run row12864Orientation.signs 24 0x73217280823021308720321021bab18782b672b6b796879686b572b58695ba75b9659765b26595a4ba64a9647564a654))).map Grid.toRows)
private def box12864_14_gram36_run0 : Option (Grid 12) := box12864_14_gram36_run0Rows.map Grid.ofRows
private theorem box12864_14_gram36_run0_eq : (box12864_14_gram34_right.bind (run row12864Orientation.signs 24 0x73217280823021308720321021bab18782b672b6b796879686b572b58695ba75b9659765b26595a4ba64a9647564a654)) = box12864_14_gram36_run0 := by decide +kernel

private theorem box12864_14_gram36_run : box12864_14_gram34_right.bind (run row12864Orientation.signs 24 0x73217280823021308720321021bab18782b672b6b796879686b572b58695ba75b9659765b26595a4ba64a9647564a654) = box12864_14_gram36_run0 :=
  box12864_14_gram36_run0_eq

def box12864_14_gram36 : Tree 12 := .close 24 0x73217280823021308720321021bab18782b672b6b796879686b572b58695ba75b9659765b26595a4ba64a9647564a654
private theorem box12864_14_gram36_checked : box12864_14_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram36_run (by decide +kernel)

def box12864_14_gram34 : Tree 12 := .split 15 0x74a575a474a575a4b16474a56194608491a2403184b743b77465b3645364 5 6 (116691140778109) box12864_14_gram35 box12864_14_gram36
private theorem box12864_14_gram34_checked : box12864_14_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram34_run box12864_14_gram34_left_eq box12864_14_gram34_right_eq box12864_14_gram35_checked box12864_14_gram36_checked

private def box12864_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram33_right.bind (run row12864Orientation.signs 10 0x93757596403143b7b387b79697b842b6b9645364))).map Grid.toRows)
private def box12864_14_gram37_run0 : Option (Grid 12) := box12864_14_gram37_run0Rows.map Grid.ofRows
private theorem box12864_14_gram37_run0_eq : (box12864_14_gram33_right.bind (run row12864Orientation.signs 10 0x93757596403143b7b387b79697b842b6b9645364)) = box12864_14_gram37_run0 := by decide +kernel

private theorem box12864_14_gram37_run : box12864_14_gram33_right.bind (run row12864Orientation.signs 10 0x93757596403143b7b387b79697b842b6b9645364) = box12864_14_gram37_run0 :=
  box12864_14_gram37_run0_eq

private def box12864_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram37_run0 0 0 5 6 (116691140778109) false).map Grid.toRows)
private def box12864_14_gram37_left : Option (Grid 12) := box12864_14_gram37_leftRows.map Grid.ofRows
private theorem box12864_14_gram37_left_eq : splitChild? row12864Orientation.signs box12864_14_gram37_run0 0 0 5 6 (116691140778109) false = box12864_14_gram37_left := by decide +kernel

private def box12864_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram37_run0 0 0 5 6 (116691140778109) true).map Grid.toRows)
private def box12864_14_gram37_right : Option (Grid 12) := box12864_14_gram37_rightRows.map Grid.ofRows
private theorem box12864_14_gram37_right_eq : splitChild? row12864Orientation.signs box12864_14_gram37_run0 0 0 5 6 (116691140778109) true = box12864_14_gram37_right := by decide +kernel

private def box12864_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram37_left.bind (run row12864Orientation.signs 20 0x312032b52183b3929382536232412130432082b686b5639232414031432085b692b686b5b2654265))).map Grid.toRows)
private def box12864_14_gram38_run0 : Option (Grid 12) := box12864_14_gram38_run0Rows.map Grid.ofRows
private theorem box12864_14_gram38_run0_eq : (box12864_14_gram37_left.bind (run row12864Orientation.signs 20 0x312032b52183b3929382536232412130432082b686b5639232414031432085b692b686b5b2654265)) = box12864_14_gram38_run0 := by decide +kernel

private theorem box12864_14_gram38_run : box12864_14_gram37_left.bind (run row12864Orientation.signs 20 0x312032b52183b3929382536232412130432082b686b5639232414031432085b692b686b5b2654265) = box12864_14_gram38_run0 :=
  box12864_14_gram38_run0_eq

def box12864_14_gram38 : Tree 12 := .close 20 0x312032b52183b3929382536232412130432082b686b5639232414031432085b692b686b5b2654265
private theorem box12864_14_gram38_checked : box12864_14_gram38.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram38_run (by decide +kernel)

private def box12864_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram37_right.bind (run row12864Orientation.signs 10 0x872082b672b6b796879686b572b586959765b265))).map Grid.toRows)
private def box12864_14_gram39_run0 : Option (Grid 12) := box12864_14_gram39_run0Rows.map Grid.ofRows
private theorem box12864_14_gram39_run0_eq : (box12864_14_gram37_right.bind (run row12864Orientation.signs 10 0x872082b672b6b796879686b572b586959765b265)) = box12864_14_gram39_run0 := by decide +kernel

private theorem box12864_14_gram39_run : box12864_14_gram37_right.bind (run row12864Orientation.signs 10 0x872082b672b6b796879686b572b586959765b265) = box12864_14_gram39_run0 :=
  box12864_14_gram39_run0_eq

def box12864_14_gram39 : Tree 12 := .close 10 0x872082b672b6b796879686b572b586959765b265
private theorem box12864_14_gram39_checked : box12864_14_gram39.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram39_run (by decide +kernel)

def box12864_14_gram37 : Tree 12 := .split 10 0x93757596403143b7b387b79697b842b6b9645364 5 6 (116691140778109) box12864_14_gram38 box12864_14_gram39
private theorem box12864_14_gram37_checked : box12864_14_gram37.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram37_run box12864_14_gram37_left_eq box12864_14_gram37_right_eq box12864_14_gram38_checked box12864_14_gram39_checked

def box12864_14_gram33 : Tree 12 := .split 11 0x85b6b79686b597b885b6b79686b5b95285b692b6b265 4 6 (-51347244694185) box12864_14_gram34 box12864_14_gram37
private theorem box12864_14_gram33_checked : box12864_14_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram33_run box12864_14_gram33_left_eq box12864_14_gram33_right_eq box12864_14_gram34_checked box12864_14_gram37_checked

private def box12864_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765))).map Grid.toRows)
private def box12864_14_gram40_run0 : Option (Grid 12) := box12864_14_gram40_run0Rows.map Grid.ofRows
private theorem box12864_14_gram40_run0_eq : (box12864_14_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765)) = box12864_14_gram40_run0 := by decide +kernel

private theorem box12864_14_gram40_run : box12864_14_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765) = box12864_14_gram40_run0 :=
  box12864_14_gram40_run0_eq

def box12864_14_gram40 : Tree 12 := .close 3 0x879686959765
private theorem box12864_14_gram40_checked : box12864_14_gram40.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram40_run (by decide +kernel)

def box12864_14_gram32 : Tree 12 := .split 0 0x0 5 6 (131380994893917) box12864_14_gram33 box12864_14_gram40
private theorem box12864_14_gram32_checked : box12864_14_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram32_run box12864_14_gram32_left_eq box12864_14_gram32_right_eq box12864_14_gram33_checked box12864_14_gram40_checked

def box12864_14_gram30 : Tree 12 := .split 6 0x70838173b987879686959765 4 6 (-73916127129659) box12864_14_gram31 box12864_14_gram32
theorem box12864_14_gram30_checked : box12864_14_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram30_run box12864_14_gram30_left_eq box12864_14_gram30_right_eq box12864_14_gram31_checked box12864_14_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
