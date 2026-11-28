module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box14.Bounds

/-! # Gram checks for row 12263 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_14_gram92_run : box12263_14_gram22_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram22_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram22_right

private def box12263_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram22_right 0 0 6 8 (-73916127129659) false).map Grid.toRows)
private def box12263_14_gram92_left : Option (Grid 12) := box12263_14_gram92_leftRows.map Grid.ofRows
private theorem box12263_14_gram92_left_eq : splitChild? row12263Orientation.signs box12263_14_gram22_right 0 0 6 8 (-73916127129659) false = box12263_14_gram92_left := by decide +kernel

private def box12263_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram22_right 0 0 6 8 (-73916127129659) true).map Grid.toRows)
private def box12263_14_gram92_right : Option (Grid 12) := box12263_14_gram92_rightRows.map Grid.ofRows
private theorem box12263_14_gram92_right_eq : splitChild? row12263Orientation.signs box12263_14_gram22_right 0 0 6 8 (-73916127129659) true = box12263_14_gram92_right := by decide +kernel

private def box12263_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram92_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_14_gram93_run0 : Option (Grid 12) := box12263_14_gram93_run0Rows.map Grid.ofRows
private theorem box12263_14_gram93_run0_eq : (box12263_14_gram92_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_14_gram93_run0 := by decide +kernel

private theorem box12263_14_gram93_run : box12263_14_gram92_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_14_gram93_run0 :=
  box12263_14_gram93_run0_eq

private def box12263_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram93_run0 0 0 8 11 (-73916127129659) false).map Grid.toRows)
private def box12263_14_gram93_left : Option (Grid 12) := box12263_14_gram93_leftRows.map Grid.ofRows
private theorem box12263_14_gram93_left_eq : splitChild? row12263Orientation.signs box12263_14_gram93_run0 0 0 8 11 (-73916127129659) false = box12263_14_gram93_left := by decide +kernel

private def box12263_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram93_run0 0 0 8 11 (-73916127129659) true).map Grid.toRows)
private def box12263_14_gram93_right : Option (Grid 12) := box12263_14_gram93_rightRows.map Grid.ofRows
private theorem box12263_14_gram93_right_eq : splitChild? row12263Orientation.signs box12263_14_gram93_run0 0 0 8 11 (-73916127129659) true = box12263_14_gram93_right := by decide +kernel

private def box12263_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram93_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_14_gram94_run0 : Option (Grid 12) := box12263_14_gram94_run0Rows.map Grid.ofRows
private theorem box12263_14_gram94_run0_eq : (box12263_14_gram93_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_14_gram94_run0 := by decide +kernel

private theorem box12263_14_gram94_run : box12263_14_gram93_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_14_gram94_run0 :=
  box12263_14_gram94_run0_eq

private def box12263_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram94_run0 0 0 6 8 (-96485009565134) false).map Grid.toRows)
private def box12263_14_gram94_left : Option (Grid 12) := box12263_14_gram94_leftRows.map Grid.ofRows
private theorem box12263_14_gram94_left_eq : splitChild? row12263Orientation.signs box12263_14_gram94_run0 0 0 6 8 (-96485009565134) false = box12263_14_gram94_left := by decide +kernel

private def box12263_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram94_run0 0 0 6 8 (-96485009565134) true).map Grid.toRows)
private def box12263_14_gram94_right : Option (Grid 12) := box12263_14_gram94_rightRows.map Grid.ofRows
private theorem box12263_14_gram94_right_eq : splitChild? row12263Orientation.signs box12263_14_gram94_run0 0 0 6 8 (-96485009565134) true = box12263_14_gram94_right := by decide +kernel

private def box12263_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram94_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986))).map Grid.toRows)
private def box12263_14_gram95_run0 : Option (Grid 12) := box12263_14_gram95_run0Rows.map Grid.ofRows
private theorem box12263_14_gram95_run0_eq : (box12263_14_gram94_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986)) = box12263_14_gram95_run0 := by decide +kernel

private theorem box12263_14_gram95_run : box12263_14_gram94_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986) = box12263_14_gram95_run0 :=
  box12263_14_gram95_run0_eq

def box12263_14_gram95 : Tree 12 := .close 9 0x64a9649884b7b497a9b687b6b8a6a896b986
private theorem box12263_14_gram95_checked : box12263_14_gram95.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram95_run (by decide +kernel)

private def box12263_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram94_right.bind (run row12263Orientation.signs 10 0xa894a96464a9649884b7b497a9b6a8b687b6b986))).map Grid.toRows)
private def box12263_14_gram96_run0 : Option (Grid 12) := box12263_14_gram96_run0Rows.map Grid.ofRows
private theorem box12263_14_gram96_run0_eq : (box12263_14_gram94_right.bind (run row12263Orientation.signs 10 0xa894a96464a9649884b7b497a9b6a8b687b6b986)) = box12263_14_gram96_run0 := by decide +kernel

private theorem box12263_14_gram96_run : box12263_14_gram94_right.bind (run row12263Orientation.signs 10 0xa894a96464a9649884b7b497a9b6a8b687b6b986) = box12263_14_gram96_run0 :=
  box12263_14_gram96_run0_eq

def box12263_14_gram96 : Tree 12 := .close 10 0xa894a96464a9649884b7b497a9b6a8b687b6b986
private theorem box12263_14_gram96_checked : box12263_14_gram96.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram96_run (by decide +kernel)

def box12263_14_gram94 : Tree 12 := .split 1 0xa8b6 6 8 (-96485009565134) box12263_14_gram95 box12263_14_gram96
private theorem box12263_14_gram94_checked : box12263_14_gram94.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram94_run box12263_14_gram94_left_eq box12263_14_gram94_right_eq box12263_14_gram95_checked box12263_14_gram96_checked

private def box12263_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram93_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986))).map Grid.toRows)
private def box12263_14_gram97_run0 : Option (Grid 12) := box12263_14_gram97_run0Rows.map Grid.ofRows
private theorem box12263_14_gram97_run0_eq : (box12263_14_gram93_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986)) = box12263_14_gram97_run0 := by decide +kernel

private theorem box12263_14_gram97_run : box12263_14_gram93_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986) = box12263_14_gram97_run0 :=
  box12263_14_gram97_run0_eq

def box12263_14_gram97 : Tree 12 := .close 4 0xa896a9b6a8b6b986
private theorem box12263_14_gram97_checked : box12263_14_gram97.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram97_run (by decide +kernel)

def box12263_14_gram93 : Tree 12 := .split 2 0xa8b787b6 8 11 (-73916127129659) box12263_14_gram94 box12263_14_gram97
private theorem box12263_14_gram93_checked : box12263_14_gram93.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram93_run box12263_14_gram93_left_eq box12263_14_gram93_right_eq box12263_14_gram94_checked box12263_14_gram97_checked

private def box12263_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram92_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_14_gram98_run0 : Option (Grid 12) := box12263_14_gram98_run0Rows.map Grid.ofRows
private theorem box12263_14_gram98_run0_eq : (box12263_14_gram92_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_14_gram98_run0 := by decide +kernel

private theorem box12263_14_gram98_run : box12263_14_gram92_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_14_gram98_run0 :=
  box12263_14_gram98_run0_eq

private def box12263_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram98_run0 0 0 8 11 (-73916127129659) false).map Grid.toRows)
private def box12263_14_gram98_left : Option (Grid 12) := box12263_14_gram98_leftRows.map Grid.ofRows
private theorem box12263_14_gram98_left_eq : splitChild? row12263Orientation.signs box12263_14_gram98_run0 0 0 8 11 (-73916127129659) false = box12263_14_gram98_left := by decide +kernel

private def box12263_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram98_run0 0 0 8 11 (-73916127129659) true).map Grid.toRows)
private def box12263_14_gram98_right : Option (Grid 12) := box12263_14_gram98_rightRows.map Grid.ofRows
private theorem box12263_14_gram98_right_eq : splitChild? row12263Orientation.signs box12263_14_gram98_run0 0 0 8 11 (-73916127129659) true = box12263_14_gram98_right := by decide +kernel

private theorem box12263_14_gram99_run : box12263_14_gram98_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram98_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram98_left

private def box12263_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram98_left 0 0 6 8 (-51347244694185) false).map Grid.toRows)
private def box12263_14_gram99_left : Option (Grid 12) := box12263_14_gram99_leftRows.map Grid.ofRows
private theorem box12263_14_gram99_left_eq : splitChild? row12263Orientation.signs box12263_14_gram98_left 0 0 6 8 (-51347244694185) false = box12263_14_gram99_left := by decide +kernel

private def box12263_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram98_left 0 0 6 8 (-51347244694185) true).map Grid.toRows)
private def box12263_14_gram99_right : Option (Grid 12) := box12263_14_gram99_rightRows.map Grid.ofRows
private theorem box12263_14_gram99_right_eq : splitChild? row12263Orientation.signs box12263_14_gram98_left 0 0 6 8 (-51347244694185) true = box12263_14_gram99_right := by decide +kernel

private def box12263_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram99_left.bind (run row12263Orientation.signs 9 0x958665a8a896a9b7b985958665b865a8a8b6))).map Grid.toRows)
private def box12263_14_gram100_run0 : Option (Grid 12) := box12263_14_gram100_run0Rows.map Grid.ofRows
private theorem box12263_14_gram100_run0_eq : (box12263_14_gram99_left.bind (run row12263Orientation.signs 9 0x958665a8a896a9b7b985958665b865a8a8b6)) = box12263_14_gram100_run0 := by decide +kernel

private theorem box12263_14_gram100_run : box12263_14_gram99_left.bind (run row12263Orientation.signs 9 0x958665a8a896a9b7b985958665b865a8a8b6) = box12263_14_gram100_run0 :=
  box12263_14_gram100_run0_eq

private def box12263_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram100_run0 0 0 8 11 (-96485009565134) false).map Grid.toRows)
private def box12263_14_gram100_left : Option (Grid 12) := box12263_14_gram100_leftRows.map Grid.ofRows
private theorem box12263_14_gram100_left_eq : splitChild? row12263Orientation.signs box12263_14_gram100_run0 0 0 8 11 (-96485009565134) false = box12263_14_gram100_left := by decide +kernel

private def box12263_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram100_run0 0 0 8 11 (-96485009565134) true).map Grid.toRows)
private def box12263_14_gram100_right : Option (Grid 12) := box12263_14_gram100_rightRows.map Grid.ofRows
private theorem box12263_14_gram100_right_eq : splitChild? row12263Orientation.signs box12263_14_gram100_run0 0 0 8 11 (-96485009565134) true = box12263_14_gram100_right := by decide +kernel

private def box12263_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram100_left.bind (run row12263Orientation.signs 20 0x3120219772b6b286928682b5917474ba86b9b49797b6b986b28682b5b2a5b9858265a586958665b8))).map Grid.toRows)
private def box12263_14_gram101_run0 : Option (Grid 12) := box12263_14_gram101_run0Rows.map Grid.ofRows
private theorem box12263_14_gram101_run0_eq : (box12263_14_gram100_left.bind (run row12263Orientation.signs 20 0x3120219772b6b286928682b5917474ba86b9b49797b6b986b28682b5b2a5b9858265a586958665b8)) = box12263_14_gram101_run0 := by decide +kernel

private theorem box12263_14_gram101_run : box12263_14_gram100_left.bind (run row12263Orientation.signs 20 0x3120219772b6b286928682b5917474ba86b9b49797b6b986b28682b5b2a5b9858265a586958665b8) = box12263_14_gram101_run0 :=
  box12263_14_gram101_run0_eq

def box12263_14_gram101 : Tree 12 := .close 20 0x3120219772b6b286928682b5917474ba86b9b49797b6b986b28682b5b2a5b9858265a586958665b8
private theorem box12263_14_gram101_checked : box12263_14_gram101.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram101_run (by decide +kernel)

private def box12263_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram100_right.bind (run row12263Orientation.signs 14 0xb986b98595b386ba93b853b8b38787a6a896958665a8a9b7a8b6b985))).map Grid.toRows)
private def box12263_14_gram102_run0 : Option (Grid 12) := box12263_14_gram102_run0Rows.map Grid.ofRows
private theorem box12263_14_gram102_run0_eq : (box12263_14_gram100_right.bind (run row12263Orientation.signs 14 0xb986b98595b386ba93b853b8b38787a6a896958665a8a9b7a8b6b985)) = box12263_14_gram102_run0 := by decide +kernel

private theorem box12263_14_gram102_run : box12263_14_gram100_right.bind (run row12263Orientation.signs 14 0xb986b98595b386ba93b853b8b38787a6a896958665a8a9b7a8b6b985) = box12263_14_gram102_run0 :=
  box12263_14_gram102_run0_eq

def box12263_14_gram102 : Tree 12 := .close 14 0xb986b98595b386ba93b853b8b38787a6a896958665a8a9b7a8b6b985
private theorem box12263_14_gram102_checked : box12263_14_gram102.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram102_run (by decide +kernel)

def box12263_14_gram100 : Tree 12 := .split 9 0x958665a8a896a9b7b985958665b865a8a8b6 8 11 (-96485009565134) box12263_14_gram101 box12263_14_gram102
private theorem box12263_14_gram100_checked : box12263_14_gram100.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram100_run box12263_14_gram100_left_eq box12263_14_gram100_right_eq box12263_14_gram101_checked box12263_14_gram102_checked

private def box12263_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram99_right.bind (run row12263Orientation.signs 4 0xa986a5869586a8b6))).map Grid.toRows)
private def box12263_14_gram103_run0 : Option (Grid 12) := box12263_14_gram103_run0Rows.map Grid.ofRows
private theorem box12263_14_gram103_run0_eq : (box12263_14_gram99_right.bind (run row12263Orientation.signs 4 0xa986a5869586a8b6)) = box12263_14_gram103_run0 := by decide +kernel

private theorem box12263_14_gram103_run : box12263_14_gram99_right.bind (run row12263Orientation.signs 4 0xa986a5869586a8b6) = box12263_14_gram103_run0 :=
  box12263_14_gram103_run0_eq

private def box12263_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram103_run0 0 0 8 11 (-96485009565134) false).map Grid.toRows)
private def box12263_14_gram103_left : Option (Grid 12) := box12263_14_gram103_leftRows.map Grid.ofRows
private theorem box12263_14_gram103_left_eq : splitChild? row12263Orientation.signs box12263_14_gram103_run0 0 0 8 11 (-96485009565134) false = box12263_14_gram103_left := by decide +kernel

private def box12263_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram103_run0 0 0 8 11 (-96485009565134) true).map Grid.toRows)
private def box12263_14_gram103_right : Option (Grid 12) := box12263_14_gram103_rightRows.map Grid.ofRows
private theorem box12263_14_gram103_right_eq : splitChild? row12263Orientation.signs box12263_14_gram103_run0 0 0 8 11 (-96485009565134) true = box12263_14_gram103_right := by decide +kernel

private def box12263_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram103_left.bind (run row12263Orientation.signs 32 0x312032b8219772b6b28682b5b285917482733210219772b697a6b28682b59271213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b28682b5b2a5826591a465b865a8b387a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_14_gram104_run0 : Option (Grid 12) := box12263_14_gram104_run0Rows.map Grid.ofRows
private theorem box12263_14_gram104_run0_eq : (box12263_14_gram103_left.bind (run row12263Orientation.signs 32 0x312032b8219772b6b28682b5b285917482733210219772b697a6b28682b59271213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b28682b5b2a5826591a465b865a8b387a9b6a8b687b6b985)) = box12263_14_gram104_run0 := by decide +kernel

private def box12263_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram104_run0.bind (run row12263Orientation.signs 10 0x312032b8219772b6b28682b5b285917482733210))).map Grid.toRows)
private def box12263_14_gram104_run32 : Option (Grid 12) := box12263_14_gram104_run32Rows.map Grid.ofRows
private theorem box12263_14_gram104_run32_eq : (box12263_14_gram104_run0.bind (run row12263Orientation.signs 10 0x312032b8219772b6b28682b5b285917482733210)) = box12263_14_gram104_run32 := by decide +kernel

private theorem box12263_14_gram104_run : box12263_14_gram103_left.bind (run row12263Orientation.signs 42 0x312032b8219772b6b28682b5b285917482733210219772b697a6b28682b59271213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b28682b5b2a5826591a465b865a8b387a9b6a8b687b6b985) = box12263_14_gram104_run32 :=
  run_from_eq row12263Orientation.signs 32 10 0x312032b8219772b6b28682b5b285917482733210219772b697a6b28682b59271213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b28682b5b2a5826591a465b865a8b387a9b6a8b687b6b985 box12263_14_gram104_run0_eq (box12263_14_gram104_run32_eq)

def box12263_14_gram104 : Tree 12 := .close 42 0x312032b8219772b6b28682b5b285917482733210219772b697a6b28682b59271213032102197a9b672b6b286928682b5b2a5b985917497a6a5869586b28682b5b2a5826591a465b865a8b387a9b6a8b687b6b985
private theorem box12263_14_gram104_checked : box12263_14_gram104.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram104_run (by decide +kernel)

private def box12263_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram103_right.bind (run row12263Orientation.signs 14 0x917497a6a9b6b985a5869586826591a4708365b8a9b6a8b6b985b085))).map Grid.toRows)
private def box12263_14_gram105_run0 : Option (Grid 12) := box12263_14_gram105_run0Rows.map Grid.ofRows
private theorem box12263_14_gram105_run0_eq : (box12263_14_gram103_right.bind (run row12263Orientation.signs 14 0x917497a6a9b6b985a5869586826591a4708365b8a9b6a8b6b985b085)) = box12263_14_gram105_run0 := by decide +kernel

private theorem box12263_14_gram105_run : box12263_14_gram103_right.bind (run row12263Orientation.signs 14 0x917497a6a9b6b985a5869586826591a4708365b8a9b6a8b6b985b085) = box12263_14_gram105_run0 :=
  box12263_14_gram105_run0_eq

private def box12263_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram105_run0 0 0 6 8 (-40062803476448) false).map Grid.toRows)
private def box12263_14_gram105_left : Option (Grid 12) := box12263_14_gram105_leftRows.map Grid.ofRows
private theorem box12263_14_gram105_left_eq : splitChild? row12263Orientation.signs box12263_14_gram105_run0 0 0 6 8 (-40062803476448) false = box12263_14_gram105_left := by decide +kernel

private def box12263_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram105_run0 0 0 6 8 (-40062803476448) true).map Grid.toRows)
private def box12263_14_gram105_right : Option (Grid 12) := box12263_14_gram105_rightRows.map Grid.ofRows
private theorem box12263_14_gram105_right_eq : splitChild? row12263Orientation.signs box12263_14_gram105_run0 0 0 6 8 (-40062803476448) true = box12263_14_gram105_right := by decide +kernel

private def box12263_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram105_left.bind (run row12263Orientation.signs 32 0xb641b120612064ba64b960b9b497b1972197b09797b672b6b296b096b9869286b98582657083906290312130321065b893b860b865a82197b387b087a8b687b672b6b8a687a6a8969586b286928682b5b2a5))).map Grid.toRows)
private def box12263_14_gram106_run0 : Option (Grid 12) := box12263_14_gram106_run0Rows.map Grid.ofRows
private theorem box12263_14_gram106_run0_eq : (box12263_14_gram105_left.bind (run row12263Orientation.signs 32 0xb641b120612064ba64b960b9b497b1972197b09797b672b6b296b096b9869286b98582657083906290312130321065b893b860b865a82197b387b087a8b687b672b6b8a687a6a8969586b286928682b5b2a5)) = box12263_14_gram106_run0 := by decide +kernel

private def box12263_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram106_run0.bind (run row12263Orientation.signs 9 0xb641b120612064ba64b960b9b497b1972197))).map Grid.toRows)
private def box12263_14_gram106_run32 : Option (Grid 12) := box12263_14_gram106_run32Rows.map Grid.ofRows
private theorem box12263_14_gram106_run32_eq : (box12263_14_gram106_run0.bind (run row12263Orientation.signs 9 0xb641b120612064ba64b960b9b497b1972197)) = box12263_14_gram106_run32 := by decide +kernel

private theorem box12263_14_gram106_run : box12263_14_gram105_left.bind (run row12263Orientation.signs 41 0xb641b120612064ba64b960b9b497b1972197b09797b672b6b296b096b9869286b98582657083906290312130321065b893b860b865a82197b387b087a8b687b672b6b8a687a6a8969586b286928682b5b2a5) = box12263_14_gram106_run32 :=
  run_from_eq row12263Orientation.signs 32 9 0xb641b120612064ba64b960b9b497b1972197b09797b672b6b296b096b9869286b98582657083906290312130321065b893b860b865a82197b387b087a8b687b672b6b8a687a6a8969586b286928682b5b2a5 box12263_14_gram106_run0_eq (box12263_14_gram106_run32_eq)

def box12263_14_gram106 : Tree 12 := .close 41 0xb641b120612064ba64b960b9b497b1972197b09797b672b6b296b096b9869286b98582657083906290312130321065b893b860b865a82197b387b087a8b687b672b6b8a687a6a8969586b286928682b5b2a5
private theorem box12263_14_gram106_checked : box12263_14_gram106.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram106_run (by decide +kernel)

private def box12263_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram105_right.bind (run row12263Orientation.signs 32 0x72b672a6b286a28682b5b28572858273321075baa5b72197b286728682b5b2a52130321075ba2197a5b672b6a586b286a286928682b5b2a5826575b865b865a8a8b687b6))).map Grid.toRows)
private def box12263_14_gram107_run0 : Option (Grid 12) := box12263_14_gram107_run0Rows.map Grid.ofRows
private theorem box12263_14_gram107_run0_eq : (box12263_14_gram105_right.bind (run row12263Orientation.signs 32 0x72b672a6b286a28682b5b28572858273321075baa5b72197b286728682b5b2a52130321075ba2197a5b672b6a586b286a286928682b5b2a5826575b865b865a8a8b687b6)) = box12263_14_gram107_run0 := by decide +kernel

private def box12263_14_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram107_run0.bind (run row12263Orientation.signs 2 0x72b672a6))).map Grid.toRows)
private def box12263_14_gram107_run32 : Option (Grid 12) := box12263_14_gram107_run32Rows.map Grid.ofRows
private theorem box12263_14_gram107_run32_eq : (box12263_14_gram107_run0.bind (run row12263Orientation.signs 2 0x72b672a6)) = box12263_14_gram107_run32 := by decide +kernel

private theorem box12263_14_gram107_run : box12263_14_gram105_right.bind (run row12263Orientation.signs 34 0x72b672a6b286a28682b5b28572858273321075baa5b72197b286728682b5b2a52130321075ba2197a5b672b6a586b286a286928682b5b2a5826575b865b865a8a8b687b6) = box12263_14_gram107_run32 :=
  run_from_eq row12263Orientation.signs 32 2 0x72b672a6b286a28682b5b28572858273321075baa5b72197b286728682b5b2a52130321075ba2197a5b672b6a586b286a286928682b5b2a5826575b865b865a8a8b687b6 box12263_14_gram107_run0_eq (box12263_14_gram107_run32_eq)

def box12263_14_gram107 : Tree 12 := .close 34 0x72b672a6b286a28682b5b28572858273321075baa5b72197b286728682b5b2a52130321075ba2197a5b672b6a586b286a286928682b5b2a5826575b865b865a8a8b687b6
private theorem box12263_14_gram107_checked : box12263_14_gram107.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram107_run (by decide +kernel)

def box12263_14_gram105 : Tree 12 := .split 14 0x917497a6a9b6b985a5869586826591a4708365b8a9b6a8b6b985b085 6 8 (-40062803476448) box12263_14_gram106 box12263_14_gram107
private theorem box12263_14_gram105_checked : box12263_14_gram105.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram105_run box12263_14_gram105_left_eq box12263_14_gram105_right_eq box12263_14_gram106_checked box12263_14_gram107_checked

def box12263_14_gram103 : Tree 12 := .split 4 0xa986a5869586a8b6 8 11 (-96485009565134) box12263_14_gram104 box12263_14_gram105
private theorem box12263_14_gram103_checked : box12263_14_gram103.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram103_run box12263_14_gram103_left_eq box12263_14_gram103_right_eq box12263_14_gram104_checked box12263_14_gram105_checked

def box12263_14_gram99 : Tree 12 := .split 0 0x0 6 8 (-51347244694185) box12263_14_gram100 box12263_14_gram103
private theorem box12263_14_gram99_checked : box12263_14_gram99.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram99_run box12263_14_gram99_left_eq box12263_14_gram99_right_eq box12263_14_gram100_checked box12263_14_gram103_checked

private def box12263_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram98_right.bind (run row12263Orientation.signs 2 0xa8b6b085))).map Grid.toRows)
private def box12263_14_gram108_run0 : Option (Grid 12) := box12263_14_gram108_run0Rows.map Grid.ofRows
private theorem box12263_14_gram108_run0_eq : (box12263_14_gram98_right.bind (run row12263Orientation.signs 2 0xa8b6b085)) = box12263_14_gram108_run0 := by decide +kernel

private theorem box12263_14_gram108_run : box12263_14_gram98_right.bind (run row12263Orientation.signs 2 0xa8b6b085) = box12263_14_gram108_run0 :=
  box12263_14_gram108_run0_eq

private def box12263_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram108_run0 0 0 6 8 (-51347244694185) false).map Grid.toRows)
private def box12263_14_gram108_left : Option (Grid 12) := box12263_14_gram108_leftRows.map Grid.ofRows
private theorem box12263_14_gram108_left_eq : splitChild? row12263Orientation.signs box12263_14_gram108_run0 0 0 6 8 (-51347244694185) false = box12263_14_gram108_left := by decide +kernel

private def box12263_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram108_run0 0 0 6 8 (-51347244694185) true).map Grid.toRows)
private def box12263_14_gram108_right : Option (Grid 12) := box12263_14_gram108_rightRows.map Grid.ofRows
private theorem box12263_14_gram108_right_eq : splitChild? row12263Orientation.signs box12263_14_gram108_run0 0 0 6 8 (-51347244694185) true = box12263_14_gram108_right := by decide +kernel

private def box12263_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram108_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_14_gram109_run0 : Option (Grid 12) := box12263_14_gram109_run0Rows.map Grid.ofRows
private theorem box12263_14_gram109_run0_eq : (box12263_14_gram108_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_14_gram109_run0 := by decide +kernel

private theorem box12263_14_gram109_run : box12263_14_gram108_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_14_gram109_run0 :=
  box12263_14_gram109_run0_eq

def box12263_14_gram109 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_14_gram109_checked : box12263_14_gram109.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram109_run (by decide +kernel)

private def box12263_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram108_right.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5a0b5b2a5403175baa5b765b750a2439175baa5b7a28682b5a0b5b2a5917475baa5b791a4a08375ba75b865b893b7b387a8b687b6b9a682a6b986a986a586b086))).map Grid.toRows)
private def box12263_14_gram110_run0 : Option (Grid 12) := box12263_14_gram110_run0Rows.map Grid.ofRows
private theorem box12263_14_gram110_run0_eq : (box12263_14_gram108_right.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5a0b5b2a5403175baa5b765b750a2439175baa5b7a28682b5a0b5b2a5917475baa5b791a4a08375ba75b865b893b7b387a8b687b6b9a682a6b986a986a586b086)) = box12263_14_gram110_run0 := by decide +kernel

private def box12263_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram110_run0.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5))).map Grid.toRows)
private def box12263_14_gram110_run32 : Option (Grid 12) := box12263_14_gram110_run32Rows.map Grid.ofRows
private theorem box12263_14_gram110_run32_eq : (box12263_14_gram110_run0.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5)) = box12263_14_gram110_run32 := by decide +kernel

private def box12263_14_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram110_run32.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5))).map Grid.toRows)
private def box12263_14_gram110_run64 : Option (Grid 12) := box12263_14_gram110_run64Rows.map Grid.ofRows
private theorem box12263_14_gram110_run64_eq : (box12263_14_gram110_run32.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5)) = box12263_14_gram110_run64 := by decide +kernel

private def box12263_14_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram110_run64.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b6))).map Grid.toRows)
private def box12263_14_gram110_run96 : Option (Grid 12) := box12263_14_gram110_run96Rows.map Grid.ofRows
private theorem box12263_14_gram110_run96_eq : (box12263_14_gram110_run64.bind (run row12263Orientation.signs 32 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b6)) = box12263_14_gram110_run96 := by decide +kernel

private def box12263_14_gram110_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram110_run96.bind (run row12263Orientation.signs 3 0x80a480a2a042))).map Grid.toRows)
private def box12263_14_gram110_run128 : Option (Grid 12) := box12263_14_gram110_run128Rows.map Grid.ofRows
private theorem box12263_14_gram110_run128_eq : (box12263_14_gram110_run96.bind (run row12263Orientation.signs 3 0x80a480a2a042)) = box12263_14_gram110_run128 := by decide +kernel

private theorem box12263_14_gram110_run : box12263_14_gram108_right.bind (run row12263Orientation.signs 131 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5a0b5b2a5403175baa5b765b750a2439175baa5b7a28682b5a0b5b2a5917475baa5b791a4a08375ba75b865b893b7b387a8b687b6b9a682a6b986a986a586b086) = box12263_14_gram110_run128 :=
  run_from_eq row12263Orientation.signs 32 99 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5a0b5b2a5403175baa5b765b750a2439175baa5b7a28682b5a0b5b2a5917475baa5b791a4a08375ba75b865b893b7b387a8b687b6b9a682a6b986a986a586b086 box12263_14_gram110_run0_eq (run_from_eq row12263Orientation.signs 32 67 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5 box12263_14_gram110_run32_eq (run_from_eq row12263Orientation.signs 32 35 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5 box12263_14_gram110_run64_eq (run_from_eq row12263Orientation.signs 32 3 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b6 box12263_14_gram110_run96_eq (box12263_14_gram110_run128_eq))))

def box12263_14_gram110 : Tree 12 := .close 131 0x80a480a2a04242714031213043103210a2867286a08687b582b5b2a58265a89484a243a2a3724271403121304310321075ba65b860b8a5b765b7439742972197b087a8b687b675b6a286728687b582b5b2a5b865826570834031213043104210321075ba65b893b892b8a5b765b743972197b38787b675b672b6b986b286a286928687b582b5b2a5b86582654031431075ba93b8a5b765b74397b38775b6a28687b575ba93b8a5b765b7b38775b687b582b5b2a540312130431075ba32b8a5b765b775b682b5a0b5b2a5403175baa5b765b750a2439175baa5b7a28682b5a0b5b2a5917475baa5b791a4a08375ba75b865b893b7b387a8b687b6b9a682a6b986a986a586b086
private theorem box12263_14_gram110_checked : box12263_14_gram110.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram110_run (by decide +kernel)

def box12263_14_gram108 : Tree 12 := .split 2 0xa8b6b085 6 8 (-51347244694185) box12263_14_gram109 box12263_14_gram110
private theorem box12263_14_gram108_checked : box12263_14_gram108.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram108_run box12263_14_gram108_left_eq box12263_14_gram108_right_eq box12263_14_gram109_checked box12263_14_gram110_checked

def box12263_14_gram98 : Tree 12 := .split 2 0xa8b787b6 8 11 (-73916127129659) box12263_14_gram99 box12263_14_gram108
private theorem box12263_14_gram98_checked : box12263_14_gram98.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram98_run box12263_14_gram98_left_eq box12263_14_gram98_right_eq box12263_14_gram99_checked box12263_14_gram108_checked

def box12263_14_gram92 : Tree 12 := .split 0 0x0 6 8 (-73916127129659) box12263_14_gram93 box12263_14_gram98
theorem box12263_14_gram92_checked : box12263_14_gram92.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram92_run box12263_14_gram92_left_eq box12263_14_gram92_right_eq box12263_14_gram93_checked box12263_14_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
