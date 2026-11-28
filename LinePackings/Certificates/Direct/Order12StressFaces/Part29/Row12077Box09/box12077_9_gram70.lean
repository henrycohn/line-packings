module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09.Bounds

/-! # Gram checks for row 12077 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9))).map Grid.toRows)
private def box12077_9_gram70_run0 : Option (Grid 12) := box12077_9_gram70_run0Rows.map Grid.ofRows
private theorem box12077_9_gram70_run0_eq : (box12077_9_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9)) = box12077_9_gram70_run0 := by decide +kernel

private theorem box12077_9_gram70_run : box12077_9_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9) = box12077_9_gram70_run0 :=
  box12077_9_gram70_run0_eq

private def box12077_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram70_run0 0 0 8 10 (-108730427570369) false).map Grid.toRows)
private def box12077_9_gram70_left : Option (Grid 12) := box12077_9_gram70_leftRows.map Grid.ofRows
private theorem box12077_9_gram70_left_eq : splitChild? row12077Orientation.signs box12077_9_gram70_run0 0 0 8 10 (-108730427570369) false = box12077_9_gram70_left := by decide +kernel

private def box12077_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram70_run0 0 0 8 10 (-108730427570369) true).map Grid.toRows)
private def box12077_9_gram70_right : Option (Grid 12) := box12077_9_gram70_rightRows.map Grid.ofRows
private theorem box12077_9_gram70_right_eq : splitChild? row12077Orientation.signs box12077_9_gram70_run0 0 0 8 10 (-108730427570369) true = box12077_9_gram70_right := by decide +kernel

private def box12077_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram70_left.bind (run row12077Orientation.signs 32 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b682b6a8b5a295ba85a8b9b2a9a9b892b6b586a295ba85b5926582b2a9a9b892b682b6a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285))).map Grid.toRows)
private def box12077_9_gram71_run0 : Option (Grid 12) := box12077_9_gram71_run0Rows.map Grid.ofRows
private theorem box12077_9_gram71_run0_eq : (box12077_9_gram70_left.bind (run row12077Orientation.signs 32 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b682b6a8b5a295ba85a8b9b2a9a9b892b6b586a295ba85b5926582b2a9a9b892b682b6a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285)) = box12077_9_gram71_run0 := by decide +kernel

private def box12077_9_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram71_run0.bind (run row12077Orientation.signs 13 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b6))).map Grid.toRows)
private def box12077_9_gram71_run32 : Option (Grid 12) := box12077_9_gram71_run32Rows.map Grid.ofRows
private theorem box12077_9_gram71_run32_eq : (box12077_9_gram71_run0.bind (run row12077Orientation.signs 13 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b6)) = box12077_9_gram71_run32 := by decide +kernel

private theorem box12077_9_gram71_run : box12077_9_gram70_left.bind (run row12077Orientation.signs 45 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b682b6a8b5a295ba85a8b9b2a9a9b892b6b586a295ba85b5926582b2a9a9b892b682b6a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285) = box12077_9_gram71_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b682b6a8b5a295ba85a8b9b2a9a9b892b6b586a295ba85b5926582b2a9a9b892b682b6a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285 box12077_9_gram71_run0_eq (box12077_9_gram71_run32_eq)

def box12077_9_gram71 : Tree 12 := .close 45 0xba98a9b6ba96a986a8b5a685b5926582a8b9a6b9b2a9a9b892b682b6a8b5a295ba85a8b9b2a9a9b892b6b586a295ba85b5926582b2a9a9b892b682b6a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285
private theorem box12077_9_gram71_checked : box12077_9_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram71_run (by decide +kernel)

private theorem box12077_9_gram72_run : box12077_9_gram70_right.bind (run row12077Orientation.signs 0 0x0) = box12077_9_gram70_right :=
  run_from_zero row12077Orientation.signs 0 box12077_9_gram70_right

private def box12077_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram70_right 0 0 10 11 (-69358615698396) false).map Grid.toRows)
private def box12077_9_gram72_left : Option (Grid 12) := box12077_9_gram72_leftRows.map Grid.ofRows
private theorem box12077_9_gram72_left_eq : splitChild? row12077Orientation.signs box12077_9_gram70_right 0 0 10 11 (-69358615698396) false = box12077_9_gram72_left := by decide +kernel

private def box12077_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram70_right 0 0 10 11 (-69358615698396) true).map Grid.toRows)
private def box12077_9_gram72_right : Option (Grid 12) := box12077_9_gram72_rightRows.map Grid.ofRows
private theorem box12077_9_gram72_right_eq : splitChild? row12077Orientation.signs box12077_9_gram70_right 0 0 10 11 (-69358615698396) true = box12077_9_gram72_right := by decide +kernel

private def box12077_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram72_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_9_gram73_run0 : Option (Grid 12) := box12077_9_gram73_run0Rows.map Grid.ofRows
private theorem box12077_9_gram73_run0_eq : (box12077_9_gram72_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_9_gram73_run0 := by decide +kernel

private theorem box12077_9_gram73_run : box12077_9_gram72_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_9_gram73_run0 :=
  box12077_9_gram73_run0_eq

private def box12077_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram73_run0 0 0 8 10 (-66023917216142) false).map Grid.toRows)
private def box12077_9_gram73_left : Option (Grid 12) := box12077_9_gram73_leftRows.map Grid.ofRows
private theorem box12077_9_gram73_left_eq : splitChild? row12077Orientation.signs box12077_9_gram73_run0 0 0 8 10 (-66023917216142) false = box12077_9_gram73_left := by decide +kernel

private def box12077_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram73_run0 0 0 8 10 (-66023917216142) true).map Grid.toRows)
private def box12077_9_gram73_right : Option (Grid 12) := box12077_9_gram73_rightRows.map Grid.ofRows
private theorem box12077_9_gram73_right_eq : splitChild? row12077Orientation.signs box12077_9_gram73_run0 0 0 8 10 (-66023917216142) true = box12077_9_gram73_right := by decide +kernel

private def box12077_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram73_left.bind (run row12077Orientation.signs 8 0xb9a6a986a685658282a6a6b8a685a285))).map Grid.toRows)
private def box12077_9_gram74_run0 : Option (Grid 12) := box12077_9_gram74_run0Rows.map Grid.ofRows
private theorem box12077_9_gram74_run0_eq : (box12077_9_gram73_left.bind (run row12077Orientation.signs 8 0xb9a6a986a685658282a6a6b8a685a285)) = box12077_9_gram74_run0 := by decide +kernel

private theorem box12077_9_gram74_run : box12077_9_gram73_left.bind (run row12077Orientation.signs 8 0xb9a6a986a685658282a6a6b8a685a285) = box12077_9_gram74_run0 :=
  box12077_9_gram74_run0_eq

def box12077_9_gram74 : Tree 12 := .close 8 0xb9a6a986a685658282a6a6b8a685a285
private theorem box12077_9_gram74_checked : box12077_9_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram74_run (by decide +kernel)

private def box12077_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram73_right.bind (run row12077Orientation.signs 5 0xa083a376a6b875a8a085))).map Grid.toRows)
private def box12077_9_gram75_run0 : Option (Grid 12) := box12077_9_gram75_run0Rows.map Grid.ofRows
private theorem box12077_9_gram75_run0_eq : (box12077_9_gram73_right.bind (run row12077Orientation.signs 5 0xa083a376a6b875a8a085)) = box12077_9_gram75_run0 := by decide +kernel

private theorem box12077_9_gram75_run : box12077_9_gram73_right.bind (run row12077Orientation.signs 5 0xa083a376a6b875a8a085) = box12077_9_gram75_run0 :=
  box12077_9_gram75_run0_eq

private def box12077_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram75_run0 0 0 10 11 (-92379220116637) false).map Grid.toRows)
private def box12077_9_gram75_left : Option (Grid 12) := box12077_9_gram75_leftRows.map Grid.ofRows
private theorem box12077_9_gram75_left_eq : splitChild? row12077Orientation.signs box12077_9_gram75_run0 0 0 10 11 (-92379220116637) false = box12077_9_gram75_left := by decide +kernel

private def box12077_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram75_run0 0 0 10 11 (-92379220116637) true).map Grid.toRows)
private def box12077_9_gram75_right : Option (Grid 12) := box12077_9_gram75_rightRows.map Grid.ofRows
private theorem box12077_9_gram75_right_eq : splitChild? row12077Orientation.signs box12077_9_gram75_run0 0 0 10 11 (-92379220116637) true = box12077_9_gram75_right := by decide +kernel

private def box12077_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram75_left.bind (run row12077Orientation.signs 14 0xb58665b8b5a765b975a8b5a775b487ba74ba54ba54b9b4a9a9b8b5a7))).map Grid.toRows)
private def box12077_9_gram76_run0 : Option (Grid 12) := box12077_9_gram76_run0Rows.map Grid.ofRows
private theorem box12077_9_gram76_run0_eq : (box12077_9_gram75_left.bind (run row12077Orientation.signs 14 0xb58665b8b5a765b975a8b5a775b487ba74ba54ba54b9b4a9a9b8b5a7)) = box12077_9_gram76_run0 := by decide +kernel

private theorem box12077_9_gram76_run : box12077_9_gram75_left.bind (run row12077Orientation.signs 14 0xb58665b8b5a765b975a8b5a775b487ba74ba54ba54b9b4a9a9b8b5a7) = box12077_9_gram76_run0 :=
  box12077_9_gram76_run0_eq

private def box12077_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram76_run0 0 0 8 10 (-44670662039028) false).map Grid.toRows)
private def box12077_9_gram76_left : Option (Grid 12) := box12077_9_gram76_leftRows.map Grid.ofRows
private theorem box12077_9_gram76_left_eq : splitChild? row12077Orientation.signs box12077_9_gram76_run0 0 0 8 10 (-44670662039028) false = box12077_9_gram76_left := by decide +kernel

private def box12077_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram76_run0 0 0 8 10 (-44670662039028) true).map Grid.toRows)
private def box12077_9_gram76_right : Option (Grid 12) := box12077_9_gram76_rightRows.map Grid.ofRows
private theorem box12077_9_gram76_right_eq : splitChild? row12077Orientation.signs box12077_9_gram76_run0 0 0 8 10 (-44670662039028) true = box12077_9_gram76_right := by decide +kernel

private def box12077_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram76_left.bind (run row12077Orientation.signs 2 0xb8a5b5a8))).map Grid.toRows)
private def box12077_9_gram77_run0 : Option (Grid 12) := box12077_9_gram77_run0Rows.map Grid.ofRows
private theorem box12077_9_gram77_run0_eq : (box12077_9_gram76_left.bind (run row12077Orientation.signs 2 0xb8a5b5a8)) = box12077_9_gram77_run0 := by decide +kernel

private theorem box12077_9_gram77_run : box12077_9_gram76_left.bind (run row12077Orientation.signs 2 0xb8a5b5a8) = box12077_9_gram77_run0 :=
  box12077_9_gram77_run0_eq

def box12077_9_gram77 : Tree 12 := .close 2 0xb8a5b5a8
private theorem box12077_9_gram77_checked : box12077_9_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram77_run (by decide +kernel)

private def box12077_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram76_right.bind (run row12077Orientation.signs 17 0x304143bab3a8a3b740b55062b3a860a8a3b7b5a7b4a9a9b8a6b8a0b875a8b3a8a387))).map Grid.toRows)
private def box12077_9_gram78_run0 : Option (Grid 12) := box12077_9_gram78_run0Rows.map Grid.ofRows
private theorem box12077_9_gram78_run0_eq : (box12077_9_gram76_right.bind (run row12077Orientation.signs 17 0x304143bab3a8a3b740b55062b3a860a8a3b7b5a7b4a9a9b8a6b8a0b875a8b3a8a387)) = box12077_9_gram78_run0 := by decide +kernel

private theorem box12077_9_gram78_run : box12077_9_gram76_right.bind (run row12077Orientation.signs 17 0x304143bab3a8a3b740b55062b3a860a8a3b7b5a7b4a9a9b8a6b8a0b875a8b3a8a387) = box12077_9_gram78_run0 :=
  box12077_9_gram78_run0_eq

def box12077_9_gram78 : Tree 12 := .close 17 0x304143bab3a8a3b740b55062b3a860a8a3b7b5a7b4a9a9b8a6b8a0b875a8b3a8a387
private theorem box12077_9_gram78_checked : box12077_9_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram78_run (by decide +kernel)

def box12077_9_gram76 : Tree 12 := .split 14 0xb58665b8b5a765b975a8b5a775b487ba74ba54ba54b9b4a9a9b8b5a7 8 10 (-44670662039028) box12077_9_gram77 box12077_9_gram78
private theorem box12077_9_gram76_checked : box12077_9_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram76_run box12077_9_gram76_left_eq box12077_9_gram76_right_eq box12077_9_gram77_checked box12077_9_gram78_checked

private def box12077_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram75_right.bind (run row12077Orientation.signs 32 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586a2864095506260324031326065b890b8b0a860a8b5a790b6a08360324371326065b975a860a8b5a774a6a37675b487ba74ba54bab4a9a9b8a6b8a0b8b0a8b5a7))).map Grid.toRows)
private def box12077_9_gram79_run0 : Option (Grid 12) := box12077_9_gram79_run0Rows.map Grid.ofRows
private theorem box12077_9_gram79_run0_eq : (box12077_9_gram75_right.bind (run row12077Orientation.signs 32 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586a2864095506260324031326065b890b8b0a860a8b5a790b6a08360324371326065b975a860a8b5a774a6a37675b487ba74ba54bab4a9a9b8a6b8a0b8b0a8b5a7)) = box12077_9_gram79_run0 := by decide +kernel

private def box12077_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram79_run0.bind (run row12077Orientation.signs 32 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586))).map Grid.toRows)
private def box12077_9_gram79_run32 : Option (Grid 12) := box12077_9_gram79_run32Rows.map Grid.ofRows
private theorem box12077_9_gram79_run32_eq : (box12077_9_gram79_run0.bind (run row12077Orientation.signs 32 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586)) = box12077_9_gram79_run32 := by decide +kernel

private def box12077_9_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram79_run32.bind (run row12077Orientation.signs 32 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b096))).map Grid.toRows)
private def box12077_9_gram79_run64 : Option (Grid 12) := box12077_9_gram79_run64Rows.map Grid.ofRows
private theorem box12077_9_gram79_run64_eq : (box12077_9_gram79_run32.bind (run row12077Orientation.signs 32 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b096)) = box12077_9_gram79_run64 := by decide +kernel

private def box12077_9_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram79_run64.bind (run row12077Orientation.signs 15 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095))).map Grid.toRows)
private def box12077_9_gram79_run96 : Option (Grid 12) := box12077_9_gram79_run96Rows.map Grid.ofRows
private theorem box12077_9_gram79_run96_eq : (box12077_9_gram79_run64.bind (run row12077Orientation.signs 15 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095)) = box12077_9_gram79_run96 := by decide +kernel

private theorem box12077_9_gram79_run : box12077_9_gram75_right.bind (run row12077Orientation.signs 111 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586a2864095506260324031326065b890b8b0a860a8b5a790b6a08360324371326065b975a860a8b5a774a6a37675b487ba74ba54bab4a9a9b8a6b8a0b8b0a8b5a7) = box12077_9_gram79_run96 :=
  run_from_eq row12077Orientation.signs 32 79 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586a2864095506260324031326065b890b8b0a860a8b5a790b6a08360324371326065b975a860a8b5a774a6a37675b487ba74ba54bab4a9a9b8a6b8a0b8b0a8b5a7 box12077_9_gram79_run0_eq (run_from_eq row12077Orientation.signs 32 47 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586 box12077_9_gram79_run32_eq (run_from_eq row12077Orientation.signs 32 15 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b096 box12077_9_gram79_run64_eq (box12077_9_gram79_run96_eq)))

def box12077_9_gram79 : Tree 12 := .close 111 0x93a4a954935454909580431054ba53ba93b890b8b3a8a3b7b3a780964095a394905450926032403195803260b4509340b320431054ba90b860b8b0968096b286b295829540959054509260324031829095803260b450431090b860b8b0964095905450926032403195803260431060b8609890b6b0964095905460545092603240313260431060a890b640959054a652603240313260431054ba90b6b586a2864095506260324031326065b890b8b0a860a8b5a790b6a08360324371326065b975a860a8b5a774a6a37675b487ba74ba54bab4a9a9b8a6b8a0b8b0a8b5a7
private theorem box12077_9_gram79_checked : box12077_9_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram79_run (by decide +kernel)

def box12077_9_gram75 : Tree 12 := .split 5 0xa083a376a6b875a8a085 10 11 (-92379220116637) box12077_9_gram76 box12077_9_gram79
private theorem box12077_9_gram75_checked : box12077_9_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram73_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram75_run box12077_9_gram75_left_eq box12077_9_gram75_right_eq box12077_9_gram76_checked box12077_9_gram79_checked

def box12077_9_gram73 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-66023917216142) box12077_9_gram74 box12077_9_gram75
private theorem box12077_9_gram73_checked : box12077_9_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box12077_9_gram73_run box12077_9_gram73_left_eq box12077_9_gram73_right_eq box12077_9_gram74_checked box12077_9_gram75_checked

private def box12077_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram72_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_9_gram80_run0 : Option (Grid 12) := box12077_9_gram80_run0Rows.map Grid.ofRows
private theorem box12077_9_gram80_run0_eq : (box12077_9_gram72_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_9_gram80_run0 := by decide +kernel

private theorem box12077_9_gram80_run : box12077_9_gram72_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_9_gram80_run0 :=
  box12077_9_gram80_run0_eq

private def box12077_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram80_run0 0 0 8 10 (-66023917216142) false).map Grid.toRows)
private def box12077_9_gram80_left : Option (Grid 12) := box12077_9_gram80_leftRows.map Grid.ofRows
private theorem box12077_9_gram80_left_eq : splitChild? row12077Orientation.signs box12077_9_gram80_run0 0 0 8 10 (-66023917216142) false = box12077_9_gram80_left := by decide +kernel

private def box12077_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_9_gram80_run0 0 0 8 10 (-66023917216142) true).map Grid.toRows)
private def box12077_9_gram80_right : Option (Grid 12) := box12077_9_gram80_rightRows.map Grid.ofRows
private theorem box12077_9_gram80_right_eq : splitChild? row12077Orientation.signs box12077_9_gram80_run0 0 0 8 10 (-66023917216142) true = box12077_9_gram80_right := by decide +kernel

private def box12077_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram80_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_9_gram81_run0 : Option (Grid 12) := box12077_9_gram81_run0Rows.map Grid.ofRows
private theorem box12077_9_gram81_run0_eq : (box12077_9_gram80_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_9_gram81_run0 := by decide +kernel

private theorem box12077_9_gram81_run : box12077_9_gram80_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_9_gram81_run0 :=
  box12077_9_gram81_run0_eq

def box12077_9_gram81 : Tree 12 := .close 2 0xba86a685
private theorem box12077_9_gram81_checked : box12077_9_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram80_left = true :=
  Tree.checkToFrom_close_eq box12077_9_gram81_run (by decide +kernel)

private def box12077_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram80_right.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b650926032b580a380326076b982b990b860b8b0a860a897b690b6a083b26376b9b3a860a897b6a376a38097ba54b9b4a9a9b8a6b8a0b876a8b0a8a685a085a083))).map Grid.toRows)
private def box12077_9_gram82_run0 : Option (Grid 12) := box12077_9_gram82_run0Rows.map Grid.ofRows
private theorem box12077_9_gram82_run0_eq : (box12077_9_gram80_right.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b650926032b580a380326076b982b990b860b8b0a860a897b690b6a083b26376b9b3a860a897b6a376a38097ba54b9b4a9a9b8a6b8a0b876a8b0a8a685a085a083)) = box12077_9_gram82_run0 := by decide +kernel

private def box12077_9_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram82_run0.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b6))).map Grid.toRows)
private def box12077_9_gram82_run32 : Option (Grid 12) := box12077_9_gram82_run32Rows.map Grid.ofRows
private theorem box12077_9_gram82_run32_eq : (box12077_9_gram82_run0.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b6)) = box12077_9_gram82_run32 := by decide +kernel

private def box12077_9_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram82_run32.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a286))).map Grid.toRows)
private def box12077_9_gram82_run64 : Option (Grid 12) := box12077_9_gram82_run64Rows.map Grid.ofRows
private theorem box12077_9_gram82_run64_eq : (box12077_9_gram82_run32.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a286)) = box12077_9_gram82_run64 := by decide +kernel

private def box12077_9_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram82_run64.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9))).map Grid.toRows)
private def box12077_9_gram82_run96 : Option (Grid 12) := box12077_9_gram82_run96Rows.map Grid.ofRows
private theorem box12077_9_gram82_run96_eq : (box12077_9_gram82_run64.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9)) = box12077_9_gram82_run96 := by decide +kernel

private def box12077_9_gram82_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram82_run96.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031))).map Grid.toRows)
private def box12077_9_gram82_run128 : Option (Grid 12) := box12077_9_gram82_run128Rows.map Grid.ofRows
private theorem box12077_9_gram82_run128_eq : (box12077_9_gram82_run96.bind (run row12077Orientation.signs 32 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031)) = box12077_9_gram82_run128 := by decide +kernel

private def box12077_9_gram82_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_9_gram82_run128.bind (run row12077Orientation.signs 18 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba86))).map Grid.toRows)
private def box12077_9_gram82_run160 : Option (Grid 12) := box12077_9_gram82_run160Rows.map Grid.ofRows
private theorem box12077_9_gram82_run160_eq : (box12077_9_gram82_run128.bind (run row12077Orientation.signs 18 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba86)) = box12077_9_gram82_run160 := by decide +kernel

private theorem box12077_9_gram82_run : box12077_9_gram80_right.bind (run row12077Orientation.signs 178 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b650926032b580a380326076b982b990b860b8b0a860a897b690b6a083b26376b9b3a860a897b6a376a38097ba54b9b4a9a9b8a6b8a0b876a8b0a8a685a085a083) = box12077_9_gram82_run160 :=
  run_from_eq row12077Orientation.signs 32 146 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b650926032b580a380326076b982b990b860b8b0a860a897b690b6a083b26376b9b3a860a897b6a376a38097ba54b9b4a9a9b8a6b8a0b876a8b0a8a685a085a083 box12077_9_gram82_run0_eq (run_from_eq row12077Orientation.signs 32 114 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b6 box12077_9_gram82_run32_eq (run_from_eq row12077Orientation.signs 32 82 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a286 box12077_9_gram82_run64_eq (run_from_eq row12077Orientation.signs 32 50 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9 box12077_9_gram82_run96_eq (run_from_eq row12077Orientation.signs 32 18 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031 box12077_9_gram82_run128_eq (box12077_9_gram82_run160_eq)))))

def box12077_9_gram82 : Tree 12 := .close 178 0x40a5a09550a4a0945094403154909580a950431054bab4a990b8b598a9b797b68096ba864095a06490545092a6526032403195803260a950431054ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986b586a28682954095a06490545092a65260324031659095803260431097ba54ba76b9b4a990b860b8b0a8a9b797b680a6ba86a986a2864095a0649054a0835092a65260324031b5803260431097ba54ba76b9b4a9b0a860a8a3b797b6ba86a986a286b376409590545092a062a65260324031b5803260431097ba54ba76b9b4a9a9b890b8b0a860a897b640a6ba86a986b586a2864095a062a6526032403165a0b58097ba54ba43ba76b9b4a960b8b0a8a3b797b6a986a286b37682a5a062a65265a0326076b997b6a286a25076b9b3a897b690b650926032b580a380326076b982b990b860b8b0a860a897b690b6a083b26376b9b3a860a897b6a376a38097ba54b9b4a9a9b8a6b8a0b876a8b0a8a685a085a083
private theorem box12077_9_gram82_checked : box12077_9_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box12077_9_gram82_run (by decide +kernel)

def box12077_9_gram80 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-66023917216142) box12077_9_gram81 box12077_9_gram82
private theorem box12077_9_gram80_checked : box12077_9_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram80_run box12077_9_gram80_left_eq box12077_9_gram80_right_eq box12077_9_gram81_checked box12077_9_gram82_checked

def box12077_9_gram72 : Tree 12 := .split 0 0x0 10 11 (-69358615698396) box12077_9_gram73 box12077_9_gram80
private theorem box12077_9_gram72_checked : box12077_9_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram72_run box12077_9_gram72_left_eq box12077_9_gram72_right_eq box12077_9_gram73_checked box12077_9_gram80_checked

def box12077_9_gram70 : Tree 12 := .split 1 0xa8b9 8 10 (-108730427570369) box12077_9_gram71 box12077_9_gram72
theorem box12077_9_gram70_checked : box12077_9_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_9_gram70_run box12077_9_gram70_left_eq box12077_9_gram70_right_eq box12077_9_gram71_checked box12077_9_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
