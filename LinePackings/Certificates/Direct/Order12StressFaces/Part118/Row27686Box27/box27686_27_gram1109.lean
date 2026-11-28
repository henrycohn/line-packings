module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1109_run : box27686_27_gram1108_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1108_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1108_left

private def box27686_27_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1108_left 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram1109_left : Option (Grid 12) := box27686_27_gram1109_leftRows.map Grid.ofRows
private theorem box27686_27_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1108_left 0 0 1 10 (96003797649717) false = box27686_27_gram1109_left := by decide +kernel

private def box27686_27_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1108_left 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram1109_right : Option (Grid 12) := box27686_27_gram1109_rightRows.map Grid.ofRows
private theorem box27686_27_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1108_left 0 0 1 10 (96003797649717) true = box27686_27_gram1109_right := by decide +kernel

private theorem box27686_27_gram1110_run : box27686_27_gram1109_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1109_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1109_left

private def box27686_27_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1109_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1110_left : Option (Grid 12) := box27686_27_gram1110_leftRows.map Grid.ofRows
private theorem box27686_27_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1109_left 0 0 1 7 (-95348848973888) false = box27686_27_gram1110_left := by decide +kernel

private def box27686_27_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1109_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1110_right : Option (Grid 12) := box27686_27_gram1110_rightRows.map Grid.ofRows
private theorem box27686_27_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1109_left 0 0 1 7 (-95348848973888) true = box27686_27_gram1110_right := by decide +kernel

private def box27686_27_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1110_left.bind (run row27686Orientation.signs 19 0x981091748174849397838471984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_27_gram1111_run0 : Option (Grid 12) := box27686_27_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1111_run0_eq : (box27686_27_gram1110_left.bind (run row27686Orientation.signs 19 0x981091748174849397838471984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_27_gram1111_run0 := by decide +kernel

private theorem box27686_27_gram1111_run : box27686_27_gram1110_left.bind (run row27686Orientation.signs 19 0x981091748174849397838471984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_27_gram1111_run0 :=
  box27686_27_gram1111_run0_eq

def box27686_27_gram1111 : Tree 12 := .close 19 0x981091748174849397838471984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_27_gram1111_checked : box27686_27_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1111_run (by decide +kernel)

private def box27686_27_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1110_right.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
private def box27686_27_gram1112_run0 : Option (Grid 12) := box27686_27_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1112_run0_eq : (box27686_27_gram1110_right.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_27_gram1112_run0 := by decide +kernel

private theorem box27686_27_gram1112_run : box27686_27_gram1110_right.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_27_gram1112_run0 :=
  box27686_27_gram1112_run0_eq

private def box27686_27_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1112_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1112_left : Option (Grid 12) := box27686_27_gram1112_leftRows.map Grid.ofRows
private theorem box27686_27_gram1112_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1112_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1112_left := by decide +kernel

private def box27686_27_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1112_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1112_right : Option (Grid 12) := box27686_27_gram1112_rightRows.map Grid.ofRows
private theorem box27686_27_gram1112_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1112_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1112_right := by decide +kernel

private def box27686_27_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1112_left.bind (run row27686Orientation.signs 29 0x978387a19731819098107194917497839173807387a1903191809810917497838173807387a1981081738073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_27_gram1113_run0 : Option (Grid 12) := box27686_27_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1113_run0_eq : (box27686_27_gram1112_left.bind (run row27686Orientation.signs 29 0x978387a19731819098107194917497839173807387a1903191809810917497838173807387a1981081738073914387a14371437587a3a3717031)) = box27686_27_gram1113_run0 := by decide +kernel

private theorem box27686_27_gram1113_run : box27686_27_gram1112_left.bind (run row27686Orientation.signs 29 0x978387a19731819098107194917497839173807387a1903191809810917497838173807387a1981081738073914387a14371437587a3a3717031) = box27686_27_gram1113_run0 :=
  box27686_27_gram1113_run0_eq

def box27686_27_gram1113 : Tree 12 := .close 29 0x978387a19731819098107194917497839173807387a1903191809810917497838173807387a1981081738073914387a14371437587a3a3717031
private theorem box27686_27_gram1113_checked : box27686_27_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1112_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1113_run (by decide +kernel)

private def box27686_27_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1112_right.bind (run row27686Orientation.signs 23 0xa981a97197317194917481939783917387a1819098109174978398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_27_gram1114_run0 : Option (Grid 12) := box27686_27_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1114_run0_eq : (box27686_27_gram1112_right.bind (run row27686Orientation.signs 23 0xa981a97197317194917481939783917387a1819098109174978398408473807387a1403187a38493a37143717031)) = box27686_27_gram1114_run0 := by decide +kernel

private theorem box27686_27_gram1114_run : box27686_27_gram1112_right.bind (run row27686Orientation.signs 23 0xa981a97197317194917481939783917387a1819098109174978398408473807387a1403187a38493a37143717031) = box27686_27_gram1114_run0 :=
  box27686_27_gram1114_run0_eq

def box27686_27_gram1114 : Tree 12 := .close 23 0xa981a97197317194917481939783917387a1819098109174978398408473807387a1403187a38493a37143717031
private theorem box27686_27_gram1114_checked : box27686_27_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1112_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1114_run (by decide +kernel)

def box27686_27_gram1112 : Tree 12 := .split 3 0x4375547175a1 3 7 (32307654408944) box27686_27_gram1113 box27686_27_gram1114
private theorem box27686_27_gram1112_checked : box27686_27_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1110_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1112_run box27686_27_gram1112_left_eq box27686_27_gram1112_right_eq box27686_27_gram1113_checked box27686_27_gram1114_checked

def box27686_27_gram1110 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram1111 box27686_27_gram1112
private theorem box27686_27_gram1110_checked : box27686_27_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1109_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1110_run box27686_27_gram1110_left_eq box27686_27_gram1110_right_eq box27686_27_gram1111_checked box27686_27_gram1112_checked

private def box27686_27_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1109_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_27_gram1115_run0 : Option (Grid 12) := box27686_27_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1115_run0_eq : (box27686_27_gram1109_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_27_gram1115_run0 := by decide +kernel

private theorem box27686_27_gram1115_run : box27686_27_gram1109_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_27_gram1115_run0 :=
  box27686_27_gram1115_run0_eq

private def box27686_27_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1115_run0 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram1115_left : Option (Grid 12) := box27686_27_gram1115_leftRows.map Grid.ofRows
private theorem box27686_27_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1115_run0 0 0 1 7 (-95348848973888) false = box27686_27_gram1115_left := by decide +kernel

private def box27686_27_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1115_run0 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram1115_right : Option (Grid 12) := box27686_27_gram1115_rightRows.map Grid.ofRows
private theorem box27686_27_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1115_run0 0 0 1 7 (-95348848973888) true = box27686_27_gram1115_right := by decide +kernel

private def box27686_27_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1115_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_27_gram1116_run0 : Option (Grid 12) := box27686_27_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1116_run0_eq : (box27686_27_gram1115_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_27_gram1116_run0 := by decide +kernel

private theorem box27686_27_gram1116_run : box27686_27_gram1115_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_27_gram1116_run0 :=
  box27686_27_gram1116_run0_eq

private def box27686_27_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1116_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1116_left : Option (Grid 12) := box27686_27_gram1116_leftRows.map Grid.ofRows
private theorem box27686_27_gram1116_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1116_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1116_left := by decide +kernel

private def box27686_27_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1116_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1116_right : Option (Grid 12) := box27686_27_gram1116_rightRows.map Grid.ofRows
private theorem box27686_27_gram1116_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1116_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1116_right := by decide +kernel

private def box27686_27_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1116_left.bind (run row27686Orientation.signs 17 0x9840849398408430849380739871974087a39741a341403191735073914343717031))).map Grid.toRows)
private def box27686_27_gram1117_run0 : Option (Grid 12) := box27686_27_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1117_run0_eq : (box27686_27_gram1116_left.bind (run row27686Orientation.signs 17 0x9840849398408430849380739871974087a39741a341403191735073914343717031)) = box27686_27_gram1117_run0 := by decide +kernel

private theorem box27686_27_gram1117_run : box27686_27_gram1116_left.bind (run row27686Orientation.signs 17 0x9840849398408430849380739871974087a39741a341403191735073914343717031) = box27686_27_gram1117_run0 :=
  box27686_27_gram1117_run0_eq

private def box27686_27_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1117_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1117_left : Option (Grid 12) := box27686_27_gram1117_leftRows.map Grid.ofRows
private theorem box27686_27_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1117_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1117_left := by decide +kernel

private def box27686_27_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1117_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1117_right : Option (Grid 12) := box27686_27_gram1117_rightRows.map Grid.ofRows
private theorem box27686_27_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1117_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1117_right := by decide +kernel

private def box27686_27_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1117_left.bind (run row27686Orientation.signs 11 0xa094a983a073a34198a0a940a983807387a1a471a051))).map Grid.toRows)
private def box27686_27_gram1118_run0 : Option (Grid 12) := box27686_27_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1118_run0_eq : (box27686_27_gram1117_left.bind (run row27686Orientation.signs 11 0xa094a983a073a34198a0a940a983807387a1a471a051)) = box27686_27_gram1118_run0 := by decide +kernel

private theorem box27686_27_gram1118_run : box27686_27_gram1117_left.bind (run row27686Orientation.signs 11 0xa094a983a073a34198a0a940a983807387a1a471a051) = box27686_27_gram1118_run0 :=
  box27686_27_gram1118_run0_eq

def box27686_27_gram1118 : Tree 12 := .close 11 0xa094a983a073a34198a0a940a983807387a1a471a051
private theorem box27686_27_gram1118_checked : box27686_27_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1117_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1118_run (by decide +kernel)

private def box27686_27_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1117_right.bind (run row27686Orientation.signs 32 0x917397a1a98080a991a490a4a094a98398739173a0738073a0918091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram1119_run0 : Option (Grid 12) := box27686_27_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1119_run0_eq : (box27686_27_gram1117_right.bind (run row27686Orientation.signs 32 0x917397a1a98080a991a490a4a094a98398739173a0738073a0918091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341)) = box27686_27_gram1119_run0 := by decide +kernel

private theorem box27686_27_gram1119_run : box27686_27_gram1117_right.bind (run row27686Orientation.signs 32 0x917397a1a98080a991a490a4a094a98398739173a0738073a0918091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341) = box27686_27_gram1119_run0 :=
  box27686_27_gram1119_run0_eq

def box27686_27_gram1119 : Tree 12 := .close 32 0x917397a1a98080a991a490a4a094a98398739173a0738073a0918091a341a490917497a387a38793a983a34198a0a940984084a787a3a983a073a471a051a341
private theorem box27686_27_gram1119_checked : box27686_27_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1117_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1119_run (by decide +kernel)

def box27686_27_gram1117 : Tree 12 := .split 17 0x9840849398408430849380739871974087a39741a341403191735073914343717031 1 10 (107299416468302) box27686_27_gram1118 box27686_27_gram1119
private theorem box27686_27_gram1117_checked : box27686_27_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1116_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1117_run box27686_27_gram1117_left_eq box27686_27_gram1117_right_eq box27686_27_gram1118_checked box27686_27_gram1119_checked

private def box27686_27_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1116_right.bind (run row27686Orientation.signs 25 0x31979174978387a18193917391749783987398a0a98380739871a940974087a3a073a051a341973140315073914343717031))).map Grid.toRows)
private def box27686_27_gram1120_run0 : Option (Grid 12) := box27686_27_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1120_run0_eq : (box27686_27_gram1116_right.bind (run row27686Orientation.signs 25 0x31979174978387a18193917391749783987398a0a98380739871a940974087a3a073a051a341973140315073914343717031)) = box27686_27_gram1120_run0 := by decide +kernel

private theorem box27686_27_gram1120_run : box27686_27_gram1116_right.bind (run row27686Orientation.signs 25 0x31979174978387a18193917391749783987398a0a98380739871a940974087a3a073a051a341973140315073914343717031) = box27686_27_gram1120_run0 :=
  box27686_27_gram1120_run0_eq

def box27686_27_gram1120 : Tree 12 := .close 25 0x31979174978387a18193917391749783987398a0a98380739871a940974087a3a073a051a341973140315073914343717031
private theorem box27686_27_gram1120_checked : box27686_27_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1116_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1120_run (by decide +kernel)

def box27686_27_gram1116 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (32307654408944) box27686_27_gram1117 box27686_27_gram1120
private theorem box27686_27_gram1116_checked : box27686_27_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1115_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1116_run box27686_27_gram1116_left_eq box27686_27_gram1116_right_eq box27686_27_gram1117_checked box27686_27_gram1120_checked

private def box27686_27_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1115_right.bind (run row27686Orientation.signs 10 0x9541a34191435471437143a775a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1121_run0 : Option (Grid 12) := box27686_27_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1121_run0_eq : (box27686_27_gram1115_right.bind (run row27686Orientation.signs 10 0x9541a34191435471437143a775a1a471a3717031)) = box27686_27_gram1121_run0 := by decide +kernel

private theorem box27686_27_gram1121_run : box27686_27_gram1115_right.bind (run row27686Orientation.signs 10 0x9541a34191435471437143a775a1a471a3717031) = box27686_27_gram1121_run0 :=
  box27686_27_gram1121_run0_eq

private def box27686_27_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1121_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1121_left : Option (Grid 12) := box27686_27_gram1121_leftRows.map Grid.ofRows
private theorem box27686_27_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1121_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1121_left := by decide +kernel

private def box27686_27_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1121_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1121_right : Option (Grid 12) := box27686_27_gram1121_rightRows.map Grid.ofRows
private theorem box27686_27_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1121_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1121_right := by decide +kernel

private def box27686_27_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1121_left.bind (run row27686Orientation.signs 10 0x87a3a341403192308493a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1122_run0 : Option (Grid 12) := box27686_27_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1122_run0_eq : (box27686_27_gram1121_left.bind (run row27686Orientation.signs 10 0x87a3a341403192308493a3715371437170313270)) = box27686_27_gram1122_run0 := by decide +kernel

private theorem box27686_27_gram1122_run : box27686_27_gram1121_left.bind (run row27686Orientation.signs 10 0x87a3a341403192308493a3715371437170313270) = box27686_27_gram1122_run0 :=
  box27686_27_gram1122_run0_eq

private def box27686_27_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1122_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1122_left : Option (Grid 12) := box27686_27_gram1122_leftRows.map Grid.ofRows
private theorem box27686_27_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1122_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1122_left := by decide +kernel

private def box27686_27_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1122_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1122_right : Option (Grid 12) := box27686_27_gram1122_rightRows.map Grid.ofRows
private theorem box27686_27_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1122_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1122_right := by decide +kernel

private def box27686_27_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1122_left.bind (run row27686Orientation.signs 32 0x7193978387a181909810719491749783807387a1809181939873917387a1973191749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471))).map Grid.toRows)
private def box27686_27_gram1123_run0 : Option (Grid 12) := box27686_27_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1123_run0_eq : (box27686_27_gram1122_left.bind (run row27686Orientation.signs 32 0x7193978387a181909810719491749783807387a1809181939873917387a1973191749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471)) = box27686_27_gram1123_run0 := by decide +kernel

private def box27686_27_gram1123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1123_run0.bind (run row27686Orientation.signs 3 0x7193978387a1))).map Grid.toRows)
private def box27686_27_gram1123_run32 : Option (Grid 12) := box27686_27_gram1123_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1123_run32_eq : (box27686_27_gram1123_run0.bind (run row27686Orientation.signs 3 0x7193978387a1)) = box27686_27_gram1123_run32 := by decide +kernel

private theorem box27686_27_gram1123_run : box27686_27_gram1122_left.bind (run row27686Orientation.signs 35 0x7193978387a181909810719491749783807387a1809181939873917387a1973191749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471) = box27686_27_gram1123_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x7193978387a181909810719491749783807387a1809181939873917387a1973191749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471 box27686_27_gram1123_run0_eq (box27686_27_gram1123_run32_eq)

def box27686_27_gram1123 : Tree 12 := .close 35 0x7193978387a181909810719491749783807387a1809181939873917387a1973191749783817387a1984084a584938173807387a185a19840857384738173807387a154a1a471
private theorem box27686_27_gram1123_checked : box27686_27_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1122_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1123_run (by decide +kernel)

private def box27686_27_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1122_right.bind (run row27686Orientation.signs 17 0x9840849398408493984084938073985395435371a3418573847387a175a154a1a471))).map Grid.toRows)
private def box27686_27_gram1124_run0 : Option (Grid 12) := box27686_27_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1124_run0_eq : (box27686_27_gram1122_right.bind (run row27686Orientation.signs 17 0x9840849398408493984084938073985395435371a3418573847387a175a154a1a471)) = box27686_27_gram1124_run0 := by decide +kernel

private theorem box27686_27_gram1124_run : box27686_27_gram1122_right.bind (run row27686Orientation.signs 17 0x9840849398408493984084938073985395435371a3418573847387a175a154a1a471) = box27686_27_gram1124_run0 :=
  box27686_27_gram1124_run0_eq

private def box27686_27_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1124_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1124_left : Option (Grid 12) := box27686_27_gram1124_leftRows.map Grid.ofRows
private theorem box27686_27_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1124_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1124_left := by decide +kernel

private def box27686_27_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1124_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1124_right : Option (Grid 12) := box27686_27_gram1124_rightRows.map Grid.ofRows
private theorem box27686_27_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1124_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1124_right := by decide +kernel

private def box27686_27_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1124_left.bind (run row27686Orientation.signs 31 0xa09890a480a4a09498a390a3a4938493a983a0738073984384717051a3415031403198a084a0a94087a38493a983a07380735073a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram1125_run0 : Option (Grid 12) := box27686_27_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1125_run0_eq : (box27686_27_gram1124_left.bind (run row27686Orientation.signs 31 0xa09890a480a4a09498a390a3a4938493a983a0738073984384717051a3415031403198a084a0a94087a38493a983a07380735073a471a371537143717031)) = box27686_27_gram1125_run0 := by decide +kernel

private theorem box27686_27_gram1125_run : box27686_27_gram1124_left.bind (run row27686Orientation.signs 31 0xa09890a480a4a09498a390a3a4938493a983a0738073984384717051a3415031403198a084a0a94087a38493a983a07380735073a471a371537143717031) = box27686_27_gram1125_run0 :=
  box27686_27_gram1125_run0_eq

def box27686_27_gram1125 : Tree 12 := .close 31 0xa09890a480a4a09498a390a3a4938493a983a0738073984384717051a3415031403198a084a0a94087a38493a983a07380735073a471a371537143717031
private theorem box27686_27_gram1125_checked : box27686_27_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1124_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1125_run (by decide +kernel)

private def box27686_27_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1124_right.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b39898a390a38493a9838173a073705187415041a940984087a384938173847154715371a3414031984084a787a38493a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1126_run0 : Option (Grid 12) := box27686_27_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1126_run0_eq : (box27686_27_gram1124_right.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b39898a390a38493a9838173a073705187415041a940984087a384938173847154715371a3414031984084a787a38493a0738073914387a175a1a471a37143717031)) = box27686_27_gram1126_run0 := by decide +kernel

private def box27686_27_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1126_run0.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b398))).map Grid.toRows)
private def box27686_27_gram1126_run32 : Option (Grid 12) := box27686_27_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1126_run32_eq : (box27686_27_gram1126_run0.bind (run row27686Orientation.signs 32 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b398)) = box27686_27_gram1126_run32 := by decide +kernel

private def box27686_27_gram1126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1126_run32.bind (run row27686Orientation.signs 11 0x735252b6b573b273b792973192a0a940b2a8b398b785))).map Grid.toRows)
private def box27686_27_gram1126_run64 : Option (Grid 12) := box27686_27_gram1126_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1126_run64_eq : (box27686_27_gram1126_run32.bind (run row27686Orientation.signs 11 0x735252b6b573b273b792973192a0a940b2a8b398b785)) = box27686_27_gram1126_run64 := by decide +kernel

private theorem box27686_27_gram1126_run : box27686_27_gram1124_right.bind (run row27686Orientation.signs 75 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b39898a390a38493a9838173a073705187415041a940984087a384938173847154715371a3414031984084a787a38493a0738073914387a175a1a471a37143717031) = box27686_27_gram1126_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b39898a390a38493a9838173a073705187415041a940984087a384938173847154715371a3414031984084a787a38493a0738073914387a175a1a471a37143717031 box27686_27_gram1126_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b398 box27686_27_gram1126_run32_eq (box27686_27_gram1126_run64_eq))

def box27686_27_gram1126 : Tree 12 := .close 75 0x735252b6b573b273b792973192a0a940b2a8b398b785b265917498a392a39783b5738573827387a1a091ba81b78185718741a940b398b198b794917498a390a3b1939783a2735273817387a184a187413270a940b39898a390a38493a9838173a073705187415041a940984087a384938173847154715371a3414031984084a787a38493a0738073914387a175a1a471a37143717031
private theorem box27686_27_gram1126_checked : box27686_27_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1124_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1126_run (by decide +kernel)

def box27686_27_gram1124 : Tree 12 := .split 17 0x9840849398408493984084938073985395435371a3418573847387a175a154a1a471 1 7 (-84162388267941) box27686_27_gram1125 box27686_27_gram1126
private theorem box27686_27_gram1124_checked : box27686_27_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1122_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1124_run box27686_27_gram1124_left_eq box27686_27_gram1124_right_eq box27686_27_gram1125_checked box27686_27_gram1126_checked

def box27686_27_gram1122 : Tree 12 := .split 10 0x87a3a341403192308493a3715371437170313270 1 10 (107299416468302) box27686_27_gram1123 box27686_27_gram1124
private theorem box27686_27_gram1122_checked : box27686_27_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1121_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1122_run box27686_27_gram1122_left_eq box27686_27_gram1122_right_eq box27686_27_gram1123_checked box27686_27_gram1124_checked

private def box27686_27_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1121_right.bind (run row27686Orientation.signs 7 0x4031923087a3a371437170313270))).map Grid.toRows)
private def box27686_27_gram1127_run0 : Option (Grid 12) := box27686_27_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1127_run0_eq : (box27686_27_gram1121_right.bind (run row27686Orientation.signs 7 0x4031923087a3a371437170313270)) = box27686_27_gram1127_run0 := by decide +kernel

private theorem box27686_27_gram1127_run : box27686_27_gram1121_right.bind (run row27686Orientation.signs 7 0x4031923087a3a371437170313270) = box27686_27_gram1127_run0 :=
  box27686_27_gram1127_run0_eq

private def box27686_27_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1127_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1127_left : Option (Grid 12) := box27686_27_gram1127_leftRows.map Grid.ofRows
private theorem box27686_27_gram1127_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1127_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1127_left := by decide +kernel

private def box27686_27_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1127_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1127_right : Option (Grid 12) := box27686_27_gram1127_rightRows.map Grid.ofRows
private theorem box27686_27_gram1127_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1127_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1127_right := by decide +kernel

private def box27686_27_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1127_left.bind (run row27686Orientation.signs 24 0x981091749783807387a1809181939873917397319174978398109174978398a0a9409830a983a073807387a1a471a371))).map Grid.toRows)
private def box27686_27_gram1128_run0 : Option (Grid 12) := box27686_27_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1128_run0_eq : (box27686_27_gram1127_left.bind (run row27686Orientation.signs 24 0x981091749783807387a1809181939873917397319174978398109174978398a0a9409830a983a073807387a1a471a371)) = box27686_27_gram1128_run0 := by decide +kernel

private theorem box27686_27_gram1128_run : box27686_27_gram1127_left.bind (run row27686Orientation.signs 24 0x981091749783807387a1809181939873917397319174978398109174978398a0a9409830a983a073807387a1a471a371) = box27686_27_gram1128_run0 :=
  box27686_27_gram1128_run0_eq

def box27686_27_gram1128 : Tree 12 := .close 24 0x981091749783807387a1809181939873917397319174978398109174978398a0a9409830a983a073807387a1a471a371
private theorem box27686_27_gram1128_checked : box27686_27_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1127_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1128_run (by decide +kernel)

private def box27686_27_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1127_right.bind (run row27686Orientation.signs 12 0x9840849384a098308430a073807387a1a051504187a3a341))).map Grid.toRows)
private def box27686_27_gram1129_run0 : Option (Grid 12) := box27686_27_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1129_run0_eq : (box27686_27_gram1127_right.bind (run row27686Orientation.signs 12 0x9840849384a098308430a073807387a1a051504187a3a341)) = box27686_27_gram1129_run0 := by decide +kernel

private theorem box27686_27_gram1129_run : box27686_27_gram1127_right.bind (run row27686Orientation.signs 12 0x9840849384a098308430a073807387a1a051504187a3a341) = box27686_27_gram1129_run0 :=
  box27686_27_gram1129_run0_eq

private def box27686_27_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1129_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1129_left : Option (Grid 12) := box27686_27_gram1129_leftRows.map Grid.ofRows
private theorem box27686_27_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1129_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1129_left := by decide +kernel

private def box27686_27_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1129_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1129_right : Option (Grid 12) := box27686_27_gram1129_rightRows.map Grid.ofRows
private theorem box27686_27_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1129_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1129_right := by decide +kernel

private def box27686_27_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1129_left.bind (run row27686Orientation.signs 12 0xa094a983a073a3414031a940984084938473a47143717031))).map Grid.toRows)
private def box27686_27_gram1130_run0 : Option (Grid 12) := box27686_27_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1130_run0_eq : (box27686_27_gram1129_left.bind (run row27686Orientation.signs 12 0xa094a983a073a3414031a940984084938473a47143717031)) = box27686_27_gram1130_run0 := by decide +kernel

private theorem box27686_27_gram1130_run : box27686_27_gram1129_left.bind (run row27686Orientation.signs 12 0xa094a983a073a3414031a940984084938473a47143717031) = box27686_27_gram1130_run0 :=
  box27686_27_gram1130_run0_eq

def box27686_27_gram1130 : Tree 12 := .close 12 0xa094a983a073a3414031a940984084938473a47143717031
private theorem box27686_27_gram1130_checked : box27686_27_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1129_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1130_run (by decide +kernel)

private def box27686_27_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1129_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031a9409140b398917498a387a38493a9839783a07398438471547153717051a34150414031a940984084a787a38493a073807387a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1131_run0 : Option (Grid 12) := box27686_27_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1131_run0_eq : (box27686_27_gram1129_right.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031a9409140b398917498a387a38493a9839783a07398438471547153717051a34150414031a940984084a787a38493a073807387a175a154a1a471a37143717031)) = box27686_27_gram1131_run0 := by decide +kernel

private def box27686_27_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1131_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031))).map Grid.toRows)
private def box27686_27_gram1131_run32 : Option (Grid 12) := box27686_27_gram1131_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1131_run32_eq : (box27686_27_gram1131_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031)) = box27686_27_gram1131_run32 := by decide +kernel

private def box27686_27_gram1131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1131_run32.bind (run row27686Orientation.signs 26 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031))).map Grid.toRows)
private def box27686_27_gram1131_run64 : Option (Grid 12) := box27686_27_gram1131_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1131_run64_eq : (box27686_27_gram1131_run32.bind (run row27686Orientation.signs 26 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031)) = box27686_27_gram1131_run64 := by decide +kernel

private theorem box27686_27_gram1131_run : box27686_27_gram1129_right.bind (run row27686Orientation.signs 90 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031a9409140b398917498a387a38493a9839783a07398438471547153717051a34150414031a940984084a787a38493a073807387a175a154a1a471a37143717031) = box27686_27_gram1131_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031a9409140b398917498a387a38493a9839783a07398438471547153717051a34150414031a940984084a787a38493a073807387a175a154a1a471a37143717031 box27686_27_gram1131_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031 box27686_27_gram1131_run32_eq (box27686_27_gram1131_run64_eq))

def box27686_27_gram1131 : Tree 12 := .close 90 0xb25353b2b562b281b5713270b398b19852b6b2657094b1849174819397839873b573b27382739173b79287a184a1b78197319031b398b265b184917492a3819397839873b573a27352739173217387a184a1b781874192a03270a9409740b398b198b794917498a3b19381939783705150419031a9409140b398917498a387a38493a9839783a07398438471547153717051a34150414031a940984084a787a38493a073807387a175a154a1a471a37143717031
private theorem box27686_27_gram1131_checked : box27686_27_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1129_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1131_run (by decide +kernel)

def box27686_27_gram1129 : Tree 12 := .split 12 0x9840849384a098308430a073807387a1a051504187a3a341 1 7 (-84162388267941) box27686_27_gram1130 box27686_27_gram1131
private theorem box27686_27_gram1129_checked : box27686_27_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1127_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1129_run box27686_27_gram1129_left_eq box27686_27_gram1129_right_eq box27686_27_gram1130_checked box27686_27_gram1131_checked

def box27686_27_gram1127 : Tree 12 := .split 7 0x4031923087a3a371437170313270 1 10 (107299416468302) box27686_27_gram1128 box27686_27_gram1129
private theorem box27686_27_gram1127_checked : box27686_27_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1121_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1127_run box27686_27_gram1127_left_eq box27686_27_gram1127_right_eq box27686_27_gram1128_checked box27686_27_gram1129_checked

def box27686_27_gram1121 : Tree 12 := .split 10 0x9541a34191435471437143a775a1a471a3717031 3 7 (32307654408944) box27686_27_gram1122 box27686_27_gram1127
private theorem box27686_27_gram1121_checked : box27686_27_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1115_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1121_run box27686_27_gram1121_left_eq box27686_27_gram1121_right_eq box27686_27_gram1122_checked box27686_27_gram1127_checked

def box27686_27_gram1115 : Tree 12 := .split 2 0xa941a471 1 7 (-95348848973888) box27686_27_gram1116 box27686_27_gram1121
private theorem box27686_27_gram1115_checked : box27686_27_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1109_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1115_run box27686_27_gram1115_left_eq box27686_27_gram1115_right_eq box27686_27_gram1116_checked box27686_27_gram1121_checked

def box27686_27_gram1109 : Tree 12 := .split 0 0x0 1 10 (96003797649717) box27686_27_gram1110 box27686_27_gram1115
theorem box27686_27_gram1109_checked : box27686_27_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1108_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1109_run box27686_27_gram1109_left_eq box27686_27_gram1109_right_eq box27686_27_gram1110_checked box27686_27_gram1115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
