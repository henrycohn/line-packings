module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

/-! # Gram checks for row 12077 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_13_gram84_run : box12077_13_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram0_right

private def box12077_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram0_right 0 0 8 10 (-108472532860173) false).map Grid.toRows)
private def box12077_13_gram84_left : Option (Grid 12) := box12077_13_gram84_leftRows.map Grid.ofRows
private theorem box12077_13_gram84_left_eq : splitChild? row12077Orientation.signs box12077_13_gram0_right 0 0 8 10 (-108472532860173) false = box12077_13_gram84_left := by decide +kernel

private def box12077_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram0_right 0 0 8 10 (-108472532860173) true).map Grid.toRows)
private def box12077_13_gram84_right : Option (Grid 12) := box12077_13_gram84_rightRows.map Grid.ofRows
private theorem box12077_13_gram84_right_eq : splitChild? row12077Orientation.signs box12077_13_gram0_right 0 0 8 10 (-108472532860173) true = box12077_13_gram84_right := by decide +kernel

private def box12077_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram84_left.bind (run row12077Orientation.signs 16 0xa9b8a8b9a6b9b2a9a9b892b682b6ba92b2a992b6b28682b682b9b2a9a9b8a285))).map Grid.toRows)
private def box12077_13_gram85_run0 : Option (Grid 12) := box12077_13_gram85_run0Rows.map Grid.ofRows
private theorem box12077_13_gram85_run0_eq : (box12077_13_gram84_left.bind (run row12077Orientation.signs 16 0xa9b8a8b9a6b9b2a9a9b892b682b6ba92b2a992b6b28682b682b9b2a9a9b8a285)) = box12077_13_gram85_run0 := by decide +kernel

private theorem box12077_13_gram85_run : box12077_13_gram84_left.bind (run row12077Orientation.signs 16 0xa9b8a8b9a6b9b2a9a9b892b682b6ba92b2a992b6b28682b682b9b2a9a9b8a285) = box12077_13_gram85_run0 :=
  box12077_13_gram85_run0_eq

private def box12077_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram85_run0 0 0 8 10 (-148532400250948) false).map Grid.toRows)
private def box12077_13_gram85_left : Option (Grid 12) := box12077_13_gram85_leftRows.map Grid.ofRows
private theorem box12077_13_gram85_left_eq : splitChild? row12077Orientation.signs box12077_13_gram85_run0 0 0 8 10 (-148532400250948) false = box12077_13_gram85_left := by decide +kernel

private def box12077_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram85_run0 0 0 8 10 (-148532400250948) true).map Grid.toRows)
private def box12077_13_gram85_right : Option (Grid 12) := box12077_13_gram85_rightRows.map Grid.ofRows
private theorem box12077_13_gram85_right_eq : splitChild? row12077Orientation.signs box12077_13_gram85_run0 0 0 8 10 (-148532400250948) true = box12077_13_gram85_right := by decide +kernel

private def box12077_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram85_left.bind (run row12077Orientation.signs 19 0xb5a995b8b5a8ba96a986a8b5a685b592658292baa8b9a6b9a2b9b2a9a9b8ba9892b682b6a285))).map Grid.toRows)
private def box12077_13_gram86_run0 : Option (Grid 12) := box12077_13_gram86_run0Rows.map Grid.ofRows
private theorem box12077_13_gram86_run0_eq : (box12077_13_gram85_left.bind (run row12077Orientation.signs 19 0xb5a995b8b5a8ba96a986a8b5a685b592658292baa8b9a6b9a2b9b2a9a9b8ba9892b682b6a285)) = box12077_13_gram86_run0 := by decide +kernel

private theorem box12077_13_gram86_run : box12077_13_gram85_left.bind (run row12077Orientation.signs 19 0xb5a995b8b5a8ba96a986a8b5a685b592658292baa8b9a6b9a2b9b2a9a9b8ba9892b682b6a285) = box12077_13_gram86_run0 :=
  box12077_13_gram86_run0_eq

def box12077_13_gram86 : Tree 12 := .close 19 0xb5a995b8b5a8ba96a986a8b5a685b592658292baa8b9a6b9a2b9b2a9a9b8ba9892b682b6a285
private theorem box12077_13_gram86_checked : box12077_13_gram86.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram86_run (by decide +kernel)

private def box12077_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram85_right.bind (run row12077Orientation.signs 4 0xb9a6ba86a6856582))).map Grid.toRows)
private def box12077_13_gram87_run0 : Option (Grid 12) := box12077_13_gram87_run0Rows.map Grid.ofRows
private theorem box12077_13_gram87_run0_eq : (box12077_13_gram85_right.bind (run row12077Orientation.signs 4 0xb9a6ba86a6856582)) = box12077_13_gram87_run0 := by decide +kernel

private theorem box12077_13_gram87_run : box12077_13_gram85_right.bind (run row12077Orientation.signs 4 0xb9a6ba86a6856582) = box12077_13_gram87_run0 :=
  box12077_13_gram87_run0_eq

def box12077_13_gram87 : Tree 12 := .close 4 0xb9a6ba86a6856582
private theorem box12077_13_gram87_checked : box12077_13_gram87.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram87_run (by decide +kernel)

def box12077_13_gram85 : Tree 12 := .split 16 0xa9b8a8b9a6b9b2a9a9b892b682b6ba92b2a992b6b28682b682b9b2a9a9b8a285 8 10 (-148532400250948) box12077_13_gram86 box12077_13_gram87
private theorem box12077_13_gram85_checked : box12077_13_gram85.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram85_run box12077_13_gram85_left_eq box12077_13_gram85_right_eq box12077_13_gram86_checked box12077_13_gram87_checked

private theorem box12077_13_gram88_run : box12077_13_gram84_right.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram84_right :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram84_right

private def box12077_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram84_right 0 0 10 11 (-73001715535640) false).map Grid.toRows)
private def box12077_13_gram88_left : Option (Grid 12) := box12077_13_gram88_leftRows.map Grid.ofRows
private theorem box12077_13_gram88_left_eq : splitChild? row12077Orientation.signs box12077_13_gram84_right 0 0 10 11 (-73001715535640) false = box12077_13_gram88_left := by decide +kernel

private def box12077_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram84_right 0 0 10 11 (-73001715535640) true).map Grid.toRows)
private def box12077_13_gram88_right : Option (Grid 12) := box12077_13_gram88_rightRows.map Grid.ofRows
private theorem box12077_13_gram88_right_eq : splitChild? row12077Orientation.signs box12077_13_gram84_right 0 0 10 11 (-73001715535640) true = box12077_13_gram88_right := by decide +kernel

private def box12077_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram88_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_13_gram89_run0 : Option (Grid 12) := box12077_13_gram89_run0Rows.map Grid.ofRows
private theorem box12077_13_gram89_run0_eq : (box12077_13_gram88_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_13_gram89_run0 := by decide +kernel

private theorem box12077_13_gram89_run : box12077_13_gram88_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_13_gram89_run0 :=
  box12077_13_gram89_run0_eq

private def box12077_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram89_run0 0 0 8 10 (-68077412481251) false).map Grid.toRows)
private def box12077_13_gram89_left : Option (Grid 12) := box12077_13_gram89_leftRows.map Grid.ofRows
private theorem box12077_13_gram89_left_eq : splitChild? row12077Orientation.signs box12077_13_gram89_run0 0 0 8 10 (-68077412481251) false = box12077_13_gram89_left := by decide +kernel

private def box12077_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram89_run0 0 0 8 10 (-68077412481251) true).map Grid.toRows)
private def box12077_13_gram89_right : Option (Grid 12) := box12077_13_gram89_rightRows.map Grid.ofRows
private theorem box12077_13_gram89_right_eq : splitChild? row12077Orientation.signs box12077_13_gram89_run0 0 0 8 10 (-68077412481251) true = box12077_13_gram89_right := by decide +kernel

private def box12077_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram89_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285))).map Grid.toRows)
private def box12077_13_gram90_run0 : Option (Grid 12) := box12077_13_gram90_run0Rows.map Grid.ofRows
private theorem box12077_13_gram90_run0_eq : (box12077_13_gram89_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285)) = box12077_13_gram90_run0 := by decide +kernel

private theorem box12077_13_gram90_run : box12077_13_gram89_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285) = box12077_13_gram90_run0 :=
  box12077_13_gram90_run0_eq

def box12077_13_gram90 : Tree 12 := .close 7 0xa8b6a685658282a6a6b8a685a285
private theorem box12077_13_gram90_checked : box12077_13_gram90.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram90_run (by decide +kernel)

private def box12077_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram89_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085))).map Grid.toRows)
private def box12077_13_gram91_run0 : Option (Grid 12) := box12077_13_gram91_run0Rows.map Grid.ofRows
private theorem box12077_13_gram91_run0_eq : (box12077_13_gram89_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085)) = box12077_13_gram91_run0 := by decide +kernel

private theorem box12077_13_gram91_run : box12077_13_gram89_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085) = box12077_13_gram91_run0 :=
  box12077_13_gram91_run0_eq

private def box12077_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram91_run0 0 0 10 11 (-95661427252296) false).map Grid.toRows)
private def box12077_13_gram91_left : Option (Grid 12) := box12077_13_gram91_leftRows.map Grid.ofRows
private theorem box12077_13_gram91_left_eq : splitChild? row12077Orientation.signs box12077_13_gram91_run0 0 0 10 11 (-95661427252296) false = box12077_13_gram91_left := by decide +kernel

private def box12077_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram91_run0 0 0 10 11 (-95661427252296) true).map Grid.toRows)
private def box12077_13_gram91_right : Option (Grid 12) := box12077_13_gram91_rightRows.map Grid.ofRows
private theorem box12077_13_gram91_right_eq : splitChild? row12077Orientation.signs box12077_13_gram91_run0 0 0 10 11 (-95661427252296) true = box12077_13_gram91_right := by decide +kernel

private def box12077_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram91_left.bind (run row12077Orientation.signs 5 0x65b865b9b5a775a887ba))).map Grid.toRows)
private def box12077_13_gram92_run0 : Option (Grid 12) := box12077_13_gram92_run0Rows.map Grid.ofRows
private theorem box12077_13_gram92_run0_eq : (box12077_13_gram91_left.bind (run row12077Orientation.signs 5 0x65b865b9b5a775a887ba)) = box12077_13_gram92_run0 := by decide +kernel

private theorem box12077_13_gram92_run : box12077_13_gram91_left.bind (run row12077Orientation.signs 5 0x65b865b9b5a775a887ba) = box12077_13_gram92_run0 :=
  box12077_13_gram92_run0_eq

private def box12077_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram92_run0 0 0 8 10 (-47879852291790) false).map Grid.toRows)
private def box12077_13_gram92_left : Option (Grid 12) := box12077_13_gram92_leftRows.map Grid.ofRows
private theorem box12077_13_gram92_left_eq : splitChild? row12077Orientation.signs box12077_13_gram92_run0 0 0 8 10 (-47879852291790) false = box12077_13_gram92_left := by decide +kernel

private def box12077_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram92_run0 0 0 8 10 (-47879852291790) true).map Grid.toRows)
private def box12077_13_gram92_right : Option (Grid 12) := box12077_13_gram92_rightRows.map Grid.ofRows
private theorem box12077_13_gram92_right_eq : splitChild? row12077Orientation.signs box12077_13_gram92_run0 0 0 8 10 (-47879852291790) true = box12077_13_gram92_right := by decide +kernel

private def box12077_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram92_left.bind (run row12077Orientation.signs 32 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85b085908550626052403176ba54bab4a9a9b895b865b876a8b5a8b3a863a860a8a38787a643a6ba86a986b586a376506287baa6b876a865a860a8ba86a685a083))).map Grid.toRows)
private def box12077_13_gram93_run0 : Option (Grid 12) := box12077_13_gram93_run0Rows.map Grid.ofRows
private theorem box12077_13_gram93_run0_eq : (box12077_13_gram92_left.bind (run row12077Orientation.signs 32 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85b085908550626052403176ba54bab4a9a9b895b865b876a8b5a8b3a863a860a8a38787a643a6ba86a986b586a376506287baa6b876a865a860a8ba86a685a083)) = box12077_13_gram93_run0 := by decide +kernel

private def box12077_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram93_run0.bind (run row12077Orientation.signs 20 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85))).map Grid.toRows)
private def box12077_13_gram93_run32 : Option (Grid 12) := box12077_13_gram93_run32Rows.map Grid.ofRows
private theorem box12077_13_gram93_run32_eq : (box12077_13_gram93_run0.bind (run row12077Orientation.signs 20 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85)) = box12077_13_gram93_run32 := by decide +kernel

private theorem box12077_13_gram93_run : box12077_13_gram92_left.bind (run row12077Orientation.signs 52 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85b085908550626052403176ba54bab4a9a9b895b865b876a8b5a8b3a863a860a8a38787a643a6ba86a986b586a376506287baa6b876a865a860a8ba86a685a083) = box12077_13_gram93_run32 :=
  run_from_eq row12077Orientation.signs 32 20 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85b085908550626052403176ba54bab4a9a9b895b865b876a8b5a8b3a863a860a8a38787a643a6ba86a986b586a376506287baa6b876a865a860a8ba86a685a083 box12077_13_gram93_run0_eq (box12077_13_gram93_run32_eq)

def box12077_13_gram93 : Tree 12 := .close 52 0xa094a06360524031431043bab4a9a9b865b8b5a8b3a863a860a8a3b7b376a8b5a0b590b540b5ba85b085908550626052403176ba54bab4a9a9b895b865b876a8b5a8b3a863a860a8a38787a643a6ba86a986b586a376506287baa6b876a865a860a8ba86a685a083
private theorem box12077_13_gram93_checked : box12077_13_gram93.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram93_run (by decide +kernel)

private def box12077_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram92_right.bind (run row12077Orientation.signs 30 0xa194a18391ba81baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083))).map Grid.toRows)
private def box12077_13_gram94_run0 : Option (Grid 12) := box12077_13_gram94_run0Rows.map Grid.ofRows
private theorem box12077_13_gram94_run0_eq : (box12077_13_gram92_right.bind (run row12077Orientation.signs 30 0xa194a18391ba81baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083)) = box12077_13_gram94_run0 := by decide +kernel

private theorem box12077_13_gram94_run : box12077_13_gram92_right.bind (run row12077Orientation.signs 30 0xa194a18391ba81baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083) = box12077_13_gram94_run0 :=
  box12077_13_gram94_run0_eq

def box12077_13_gram94 : Tree 12 := .close 30 0xa194a18391ba81baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083
private theorem box12077_13_gram94_checked : box12077_13_gram94.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram94_run (by decide +kernel)

def box12077_13_gram92 : Tree 12 := .split 5 0x65b865b9b5a775a887ba 8 10 (-47879852291790) box12077_13_gram93 box12077_13_gram94
private theorem box12077_13_gram92_checked : box12077_13_gram92.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram92_run box12077_13_gram92_left_eq box12077_13_gram92_right_eq box12077_13_gram93_checked box12077_13_gram94_checked

private def box12077_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram91_right.bind (run row12077Orientation.signs 13 0x90b6603265b9b0a860a8b5a7a083403175a8a37687baa6b8a0b8))).map Grid.toRows)
private def box12077_13_gram95_run0 : Option (Grid 12) := box12077_13_gram95_run0Rows.map Grid.ofRows
private theorem box12077_13_gram95_run0_eq : (box12077_13_gram91_right.bind (run row12077Orientation.signs 13 0x90b6603265b9b0a860a8b5a7a083403175a8a37687baa6b8a0b8)) = box12077_13_gram95_run0 := by decide +kernel

private theorem box12077_13_gram95_run : box12077_13_gram91_right.bind (run row12077Orientation.signs 13 0x90b6603265b9b0a860a8b5a7a083403175a8a37687baa6b8a0b8) = box12077_13_gram95_run0 :=
  box12077_13_gram95_run0_eq

private def box12077_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram95_run0 0 0 8 10 (-47879852291790) false).map Grid.toRows)
private def box12077_13_gram95_left : Option (Grid 12) := box12077_13_gram95_leftRows.map Grid.ofRows
private theorem box12077_13_gram95_left_eq : splitChild? row12077Orientation.signs box12077_13_gram95_run0 0 0 8 10 (-47879852291790) false = box12077_13_gram95_left := by decide +kernel

private def box12077_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram95_run0 0 0 8 10 (-47879852291790) true).map Grid.toRows)
private def box12077_13_gram95_right : Option (Grid 12) := box12077_13_gram95_rightRows.map Grid.ofRows
private theorem box12077_13_gram95_right_eq : splitChild? row12077Orientation.signs box12077_13_gram95_run0 0 0 8 10 (-47879852291790) true = box12077_13_gram95_right := by decide +kernel

private def box12077_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram95_left.bind (run row12077Orientation.signs 2 0xa8b6a685))).map Grid.toRows)
private def box12077_13_gram96_run0 : Option (Grid 12) := box12077_13_gram96_run0Rows.map Grid.ofRows
private theorem box12077_13_gram96_run0_eq : (box12077_13_gram95_left.bind (run row12077Orientation.signs 2 0xa8b6a685)) = box12077_13_gram96_run0 := by decide +kernel

private theorem box12077_13_gram96_run : box12077_13_gram95_left.bind (run row12077Orientation.signs 2 0xa8b6a685) = box12077_13_gram96_run0 :=
  box12077_13_gram96_run0_eq

def box12077_13_gram96 : Tree 12 := .close 2 0xa8b6a685
private theorem box12077_13_gram96_checked : box12077_13_gram96.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram96_run (by decide +kernel)

private def box12077_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram95_right.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b893b890b876a875a8b3a853a860a8b5a7a38790b680a6b586a286a376409550626032326097ba87ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a083))).map Grid.toRows)
private def box12077_13_gram97_run0 : Option (Grid 12) := box12077_13_gram97_run0Rows.map Grid.ofRows
private theorem box12077_13_gram97_run0_eq : (box12077_13_gram95_right.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b893b890b876a875a8b3a853a860a8b5a7a38790b680a6b586a286a376409550626032326097ba87ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a083)) = box12077_13_gram97_run0 := by decide +kernel

private def box12077_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram97_run0.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b8))).map Grid.toRows)
private def box12077_13_gram97_run32 : Option (Grid 12) := box12077_13_gram97_run32Rows.map Grid.ofRows
private theorem box12077_13_gram97_run32_eq : (box12077_13_gram97_run0.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b8)) = box12077_13_gram97_run32 := by decide +kernel

private def box12077_13_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram97_run32.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b6))).map Grid.toRows)
private def box12077_13_gram97_run64 : Option (Grid 12) := box12077_13_gram97_run64Rows.map Grid.ofRows
private theorem box12077_13_gram97_run64_eq : (box12077_13_gram97_run32.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b6)) = box12077_13_gram97_run64 := by decide +kernel

private def box12077_13_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram97_run64.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a0949054509260324031))).map Grid.toRows)
private def box12077_13_gram97_run96 : Option (Grid 12) := box12077_13_gram97_run96Rows.map Grid.ofRows
private theorem box12077_13_gram97_run96_eq : (box12077_13_gram97_run64.bind (run row12077Orientation.signs 32 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a0949054509260324031)) = box12077_13_gram97_run96 := by decide +kernel

private def box12077_13_gram97_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram97_run96.bind (run row12077Orientation.signs 22 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054))).map Grid.toRows)
private def box12077_13_gram97_run128 : Option (Grid 12) := box12077_13_gram97_run128Rows.map Grid.ofRows
private theorem box12077_13_gram97_run128_eq : (box12077_13_gram97_run96.bind (run row12077Orientation.signs 22 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054)) = box12077_13_gram97_run128 := by decide +kernel

private theorem box12077_13_gram97_run : box12077_13_gram95_right.bind (run row12077Orientation.signs 150 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b893b890b876a875a8b3a853a860a8b5a7a38790b680a6b586a286a376409550626032326097ba87ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a083) = box12077_13_gram97_run128 :=
  run_from_eq row12077Orientation.signs 32 118 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b893b890b876a875a8b3a853a860a8b5a7a38790b680a6b586a286a376409550626032326097ba87ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a083 box12077_13_gram97_run0_eq (run_from_eq row12077Orientation.signs 32 86 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b8 box12077_13_gram97_run32_eq (run_from_eq row12077Orientation.signs 32 54 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b6 box12077_13_gram97_run64_eq (run_from_eq row12077Orientation.signs 32 22 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a0949054509260324031 box12077_13_gram97_run96_eq (box12077_13_gram97_run128_eq))))

def box12077_13_gram97 : Tree 12 := .close 150 0xb1a8b1a7a194913232b1b230b1302130b32093b8b3a8b1a8a3b7b3a792b6b096b286829591a4a394a1949054509291326032403195803260b2302130b3206320431054ba93b890b8b3a860a8a3b7a18792b680a6b096b286b376829532954095a394a09490545092603240319580b450b230b3206320431081ba76b993b8b3a860a8a3b790b680a6b096b286b376829532954095a194b364a06490545092917240319580431060a897b682b690b680a640959054a083b2635062603240313260431076b965b860a8b5a797b690b680a6b27682a572a540959054a0835062603240313260b130431054ba65b893b890b876a875a8b3a853a860a8b5a7a38790b680a6b586a286a376409550626032326097ba87ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a083
private theorem box12077_13_gram97_checked : box12077_13_gram97.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram97_run (by decide +kernel)

def box12077_13_gram95 : Tree 12 := .split 13 0x90b6603265b9b0a860a8b5a7a083403175a8a37687baa6b8a0b8 8 10 (-47879852291790) box12077_13_gram96 box12077_13_gram97
private theorem box12077_13_gram95_checked : box12077_13_gram95.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram91_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram95_run box12077_13_gram95_left_eq box12077_13_gram95_right_eq box12077_13_gram96_checked box12077_13_gram97_checked

def box12077_13_gram91 : Tree 12 := .split 3 0xa376a6b8a085 10 11 (-95661427252296) box12077_13_gram92 box12077_13_gram95
private theorem box12077_13_gram91_checked : box12077_13_gram91.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram91_run box12077_13_gram91_left_eq box12077_13_gram91_right_eq box12077_13_gram92_checked box12077_13_gram95_checked

def box12077_13_gram89 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-68077412481251) box12077_13_gram90 box12077_13_gram91
private theorem box12077_13_gram89_checked : box12077_13_gram89.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram89_run box12077_13_gram89_left_eq box12077_13_gram89_right_eq box12077_13_gram90_checked box12077_13_gram91_checked

private def box12077_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram88_right.bind (run row12077Orientation.signs 4 0xa6b8a6b9a9b8a3b7))).map Grid.toRows)
private def box12077_13_gram98_run0 : Option (Grid 12) := box12077_13_gram98_run0Rows.map Grid.ofRows
private theorem box12077_13_gram98_run0_eq : (box12077_13_gram88_right.bind (run row12077Orientation.signs 4 0xa6b8a6b9a9b8a3b7)) = box12077_13_gram98_run0 := by decide +kernel

private theorem box12077_13_gram98_run : box12077_13_gram88_right.bind (run row12077Orientation.signs 4 0xa6b8a6b9a9b8a3b7) = box12077_13_gram98_run0 :=
  box12077_13_gram98_run0_eq

private def box12077_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram98_run0 0 0 8 10 (-68077412481251) false).map Grid.toRows)
private def box12077_13_gram98_left : Option (Grid 12) := box12077_13_gram98_leftRows.map Grid.ofRows
private theorem box12077_13_gram98_left_eq : splitChild? row12077Orientation.signs box12077_13_gram98_run0 0 0 8 10 (-68077412481251) false = box12077_13_gram98_left := by decide +kernel

private def box12077_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram98_run0 0 0 8 10 (-68077412481251) true).map Grid.toRows)
private def box12077_13_gram98_right : Option (Grid 12) := box12077_13_gram98_rightRows.map Grid.ofRows
private theorem box12077_13_gram98_right_eq : splitChild? row12077Orientation.signs box12077_13_gram98_run0 0 0 8 10 (-68077412481251) true = box12077_13_gram98_right := by decide +kernel

private def box12077_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram98_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_13_gram99_run0 : Option (Grid 12) := box12077_13_gram99_run0Rows.map Grid.ofRows
private theorem box12077_13_gram99_run0_eq : (box12077_13_gram98_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_13_gram99_run0 := by decide +kernel

private theorem box12077_13_gram99_run : box12077_13_gram98_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_13_gram99_run0 :=
  box12077_13_gram99_run0_eq

def box12077_13_gram99 : Tree 12 := .close 2 0xba86a685
private theorem box12077_13_gram99_checked : box12077_13_gram99.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram99_run (by decide +kernel)

private def box12077_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram98_right.bind (run row12077Orientation.signs 32 0x76b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b69085a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_13_gram100_run0 : Option (Grid 12) := box12077_13_gram100_run0Rows.map Grid.ofRows
private theorem box12077_13_gram100_run0_eq : (box12077_13_gram98_right.bind (run row12077Orientation.signs 32 0x76b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b69085a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083)) = box12077_13_gram100_run0 := by decide +kernel

private def box12077_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram100_run0.bind (run row12077Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box12077_13_gram100_run32 : Option (Grid 12) := box12077_13_gram100_run32Rows.map Grid.ofRows
private theorem box12077_13_gram100_run32_eq : (box12077_13_gram100_run0.bind (run row12077Orientation.signs 1 0x76b9)) = box12077_13_gram100_run32 := by decide +kernel

private theorem box12077_13_gram100_run : box12077_13_gram98_right.bind (run row12077Orientation.signs 33 0x76b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b69085a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083) = box12077_13_gram100_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x76b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b69085a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083 box12077_13_gram100_run0_eq (box12077_13_gram100_run32_eq)

private def box12077_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram100_run32 0 0 10 11 (-50342003818984) false).map Grid.toRows)
private def box12077_13_gram100_left : Option (Grid 12) := box12077_13_gram100_leftRows.map Grid.ofRows
private theorem box12077_13_gram100_left_eq : splitChild? row12077Orientation.signs box12077_13_gram100_run32 0 0 10 11 (-50342003818984) false = box12077_13_gram100_left := by decide +kernel

private def box12077_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram100_run32 0 0 10 11 (-50342003818984) true).map Grid.toRows)
private def box12077_13_gram100_right : Option (Grid 12) := box12077_13_gram100_rightRows.map Grid.ofRows
private theorem box12077_13_gram100_right_eq : splitChild? row12077Orientation.signs box12077_13_gram100_run32 0 0 10 11 (-50342003818984) true = box12077_13_gram100_right := by decide +kernel

private def box12077_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram100_left.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a250431054ba87b976b9a3b7b5a797b690b6b376409590545092603240313260431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6))).map Grid.toRows)
private def box12077_13_gram101_run0 : Option (Grid 12) := box12077_13_gram101_run0Rows.map Grid.ofRows
private theorem box12077_13_gram101_run0_eq : (box12077_13_gram100_left.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a250431054ba87b976b9a3b7b5a797b690b6b376409590545092603240313260431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6)) = box12077_13_gram101_run0 := by decide +kernel

private def box12077_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run0.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a2504310))).map Grid.toRows)
private def box12077_13_gram101_run32 : Option (Grid 12) := box12077_13_gram101_run32Rows.map Grid.ofRows
private theorem box12077_13_gram101_run32_eq : (box12077_13_gram101_run0.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a2504310)) = box12077_13_gram101_run32 := by decide +kernel

private def box12077_13_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run32.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b3768295))).map Grid.toRows)
private def box12077_13_gram101_run64 : Option (Grid 12) := box12077_13_gram101_run64Rows.map Grid.ofRows
private theorem box12077_13_gram101_run64_eq : (box12077_13_gram101_run32.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b3768295)) = box12077_13_gram101_run64 := by decide +kernel

private def box12077_13_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run64.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a7))).map Grid.toRows)
private def box12077_13_gram101_run96 : Option (Grid 12) := box12077_13_gram101_run96Rows.map Grid.ofRows
private theorem box12077_13_gram101_run96_eq : (box12077_13_gram101_run64.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a7)) = box12077_13_gram101_run96 := by decide +kernel

private def box12077_13_gram101_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run96.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8))).map Grid.toRows)
private def box12077_13_gram101_run128 : Option (Grid 12) := box12077_13_gram101_run128Rows.map Grid.ofRows
private theorem box12077_13_gram101_run128_eq : (box12077_13_gram101_run96.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8)) = box12077_13_gram101_run128 := by decide +kernel

private def box12077_13_gram101_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run128.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba))).map Grid.toRows)
private def box12077_13_gram101_run160 : Option (Grid 12) := box12077_13_gram101_run160Rows.map Grid.ofRows
private theorem box12077_13_gram101_run160_eq : (box12077_13_gram101_run128.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba)) = box12077_13_gram101_run160 := by decide +kernel

private def box12077_13_gram101_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run160.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8))).map Grid.toRows)
private def box12077_13_gram101_run192 : Option (Grid 12) := box12077_13_gram101_run192Rows.map Grid.ofRows
private theorem box12077_13_gram101_run192_eq : (box12077_13_gram101_run160.bind (run row12077Orientation.signs 32 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8)) = box12077_13_gram101_run192 := by decide +kernel

private def box12077_13_gram101_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram101_run192.bind (run row12077Orientation.signs 28 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a295))).map Grid.toRows)
private def box12077_13_gram101_run224 : Option (Grid 12) := box12077_13_gram101_run224Rows.map Grid.ofRows
private theorem box12077_13_gram101_run224_eq : (box12077_13_gram101_run192.bind (run row12077Orientation.signs 28 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a295)) = box12077_13_gram101_run224 := by decide +kernel

private theorem box12077_13_gram101_run : box12077_13_gram100_left.bind (run row12077Orientation.signs 252 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a250431054ba87b976b9a3b7b5a797b690b6b376409590545092603240313260431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6) = box12077_13_gram101_run224 :=
  run_from_eq row12077Orientation.signs 32 220 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a250431054ba87b976b9a3b7b5a797b690b6b376409590545092603240313260431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6 box12077_13_gram101_run0_eq (run_from_eq row12077Orientation.signs 32 188 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a2504310 box12077_13_gram101_run32_eq (run_from_eq row12077Orientation.signs 32 156 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b3768295 box12077_13_gram101_run64_eq (run_from_eq row12077Orientation.signs 32 124 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a7 box12077_13_gram101_run96_eq (run_from_eq row12077Orientation.signs 32 92 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8 box12077_13_gram101_run128_eq (run_from_eq row12077Orientation.signs 32 60 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba box12077_13_gram101_run160_eq (run_from_eq row12077Orientation.signs 32 28 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8 box12077_13_gram101_run192_eq (box12077_13_gram101_run224_eq)))))))

def box12077_13_gram101 : Tree 12 := .close 252 0x9154549351835392937291723291932172909580723021304310321054bab4a9b598a9b7219797b692b690b680967096b28672a570a5a2958295409553949154905451838143539250929172603240319580b450934032405140b23072304310421084ba54ba53ba51ba76b975b972b9b4a9a2b890b860b8b598a9b7a3b7a38797b692b682b6b09680967096b286b376a0b5829542954095a194905450929172603240319580b4503250b2307230b13051302130431097ba54ba53ba87b976b9b4a960b8b598a9b7a3b7b3a7a38797b6b0967096b37632954095905450926032403195803260431097ba54ba53ba87b976b9b4a993b890b8b3a872a860a8a9b7a3b7b5a7a38797b682b6b096b37682a540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a975a860a8a9b7a3b7b5a797b642b690b6a286b376b2958295409590545092a6526032403195803260b230431097ba54ba87b976b9b4a975a8b0a860a8a9b7b5a797b690b6a286b376829540959054a0835092a6526032403195803260431097ba54ba87b976b9b4a960b875a8b0a860a8a9b7a3b797b6a286b37640959054a083509240318290a250431054ba87b976b9a3b7b5a797b690b6b376409590545092603240313260431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6
private theorem box12077_13_gram101_checked : box12077_13_gram101.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram101_run (by decide +kernel)

private def box12077_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram100_right.bind (run row12077Orientation.signs 23 0xb9a7ba9797b6a986a8b5a652b5a0b58076b997b8a286b0a5a0835092a290b58087baa6b8a0b890b8b0a8a9b7a3b7))).map Grid.toRows)
private def box12077_13_gram102_run0 : Option (Grid 12) := box12077_13_gram102_run0Rows.map Grid.ofRows
private theorem box12077_13_gram102_run0_eq : (box12077_13_gram100_right.bind (run row12077Orientation.signs 23 0xb9a7ba9797b6a986a8b5a652b5a0b58076b997b8a286b0a5a0835092a290b58087baa6b8a0b890b8b0a8a9b7a3b7)) = box12077_13_gram102_run0 := by decide +kernel

private theorem box12077_13_gram102_run : box12077_13_gram100_right.bind (run row12077Orientation.signs 23 0xb9a7ba9797b6a986a8b5a652b5a0b58076b997b8a286b0a5a0835092a290b58087baa6b8a0b890b8b0a8a9b7a3b7) = box12077_13_gram102_run0 :=
  box12077_13_gram102_run0_eq

def box12077_13_gram102 : Tree 12 := .close 23 0xb9a7ba9797b6a986a8b5a652b5a0b58076b997b8a286b0a5a0835092a290b58087baa6b8a0b890b8b0a8a9b7a3b7
private theorem box12077_13_gram102_checked : box12077_13_gram102.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram102_run (by decide +kernel)

def box12077_13_gram100 : Tree 12 := .split 33 0x76b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b69085a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083 10 11 (-50342003818984) box12077_13_gram101 box12077_13_gram102
private theorem box12077_13_gram100_checked : box12077_13_gram100.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram98_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram100_run box12077_13_gram100_left_eq box12077_13_gram100_right_eq box12077_13_gram101_checked box12077_13_gram102_checked

def box12077_13_gram98 : Tree 12 := .split 4 0xa6b8a6b9a9b8a3b7 8 10 (-68077412481251) box12077_13_gram99 box12077_13_gram100
private theorem box12077_13_gram98_checked : box12077_13_gram98.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram98_run box12077_13_gram98_left_eq box12077_13_gram98_right_eq box12077_13_gram99_checked box12077_13_gram100_checked

def box12077_13_gram88 : Tree 12 := .split 0 0x0 10 11 (-73001715535640) box12077_13_gram89 box12077_13_gram98
private theorem box12077_13_gram88_checked : box12077_13_gram88.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram88_run box12077_13_gram88_left_eq box12077_13_gram88_right_eq box12077_13_gram89_checked box12077_13_gram98_checked

def box12077_13_gram84 : Tree 12 := .split 0 0x0 8 10 (-108472532860173) box12077_13_gram85 box12077_13_gram88
theorem box12077_13_gram84_checked : box12077_13_gram84.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram84_run box12077_13_gram84_left_eq box12077_13_gram84_right_eq box12077_13_gram85_checked box12077_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
