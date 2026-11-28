module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12.Bounds

/-! # Gram checks for row 12077 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9))).map Grid.toRows)
private def box12077_12_gram78_run0 : Option (Grid 12) := box12077_12_gram78_run0Rows.map Grid.ofRows
private theorem box12077_12_gram78_run0_eq : (box12077_12_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9)) = box12077_12_gram78_run0 := by decide +kernel

private theorem box12077_12_gram78_run : box12077_12_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9) = box12077_12_gram78_run0 :=
  box12077_12_gram78_run0_eq

private def box12077_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram78_run0 0 0 8 10 (-108543342980146) false).map Grid.toRows)
private def box12077_12_gram78_left : Option (Grid 12) := box12077_12_gram78_leftRows.map Grid.ofRows
private theorem box12077_12_gram78_left_eq : splitChild? row12077Orientation.signs box12077_12_gram78_run0 0 0 8 10 (-108543342980146) false = box12077_12_gram78_left := by decide +kernel

private def box12077_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram78_run0 0 0 8 10 (-108543342980146) true).map Grid.toRows)
private def box12077_12_gram78_right : Option (Grid 12) := box12077_12_gram78_rightRows.map Grid.ofRows
private theorem box12077_12_gram78_right_eq : splitChild? row12077Orientation.signs box12077_12_gram78_run0 0 0 8 10 (-108543342980146) true = box12077_12_gram78_right := by decide +kernel

private def box12077_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram78_left.bind (run row12077Orientation.signs 22 0xa8b982b6a6b9b2a9a9b892b6ba92a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285))).map Grid.toRows)
private def box12077_12_gram79_run0 : Option (Grid 12) := box12077_12_gram79_run0Rows.map Grid.ofRows
private theorem box12077_12_gram79_run0_eq : (box12077_12_gram78_left.bind (run row12077Orientation.signs 22 0xa8b982b6a6b9b2a9a9b892b6ba92a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285)) = box12077_12_gram79_run0 := by decide +kernel

private theorem box12077_12_gram79_run : box12077_12_gram78_left.bind (run row12077Orientation.signs 22 0xa8b982b6a6b9b2a9a9b892b6ba92a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285) = box12077_12_gram79_run0 :=
  box12077_12_gram79_run0_eq

private def box12077_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram79_run0 0 0 8 10 (-149058547532635) false).map Grid.toRows)
private def box12077_12_gram79_left : Option (Grid 12) := box12077_12_gram79_leftRows.map Grid.ofRows
private theorem box12077_12_gram79_left_eq : splitChild? row12077Orientation.signs box12077_12_gram79_run0 0 0 8 10 (-149058547532635) false = box12077_12_gram79_left := by decide +kernel

private def box12077_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram79_run0 0 0 8 10 (-149058547532635) true).map Grid.toRows)
private def box12077_12_gram79_right : Option (Grid 12) := box12077_12_gram79_rightRows.map Grid.ofRows
private theorem box12077_12_gram79_right_eq : splitChild? row12077Orientation.signs box12077_12_gram79_run0 0 0 8 10 (-149058547532635) true = box12077_12_gram79_right := by decide +kernel

private def box12077_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram79_left.bind (run row12077Orientation.signs 17 0xb9a6ba96a986a8b5a685b59292baa8b9a6b9a2b9b2a9a9b8ba96a985a685a2856582))).map Grid.toRows)
private def box12077_12_gram80_run0 : Option (Grid 12) := box12077_12_gram80_run0Rows.map Grid.ofRows
private theorem box12077_12_gram80_run0_eq : (box12077_12_gram79_left.bind (run row12077Orientation.signs 17 0xb9a6ba96a986a8b5a685b59292baa8b9a6b9a2b9b2a9a9b8ba96a985a685a2856582)) = box12077_12_gram80_run0 := by decide +kernel

private theorem box12077_12_gram80_run : box12077_12_gram79_left.bind (run row12077Orientation.signs 17 0xb9a6ba96a986a8b5a685b59292baa8b9a6b9a2b9b2a9a9b8ba96a985a685a2856582) = box12077_12_gram80_run0 :=
  box12077_12_gram80_run0_eq

def box12077_12_gram80 : Tree 12 := .close 17 0xb9a6ba96a986a8b5a685b59292baa8b9a6b9a2b9b2a9a9b8ba96a985a685a2856582
private theorem box12077_12_gram80_checked : box12077_12_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram80_run (by decide +kernel)

private def box12077_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram79_right.bind (run row12077Orientation.signs 3 0xb9a6ba86a685))).map Grid.toRows)
private def box12077_12_gram81_run0 : Option (Grid 12) := box12077_12_gram81_run0Rows.map Grid.ofRows
private theorem box12077_12_gram81_run0_eq : (box12077_12_gram79_right.bind (run row12077Orientation.signs 3 0xb9a6ba86a685)) = box12077_12_gram81_run0 := by decide +kernel

private theorem box12077_12_gram81_run : box12077_12_gram79_right.bind (run row12077Orientation.signs 3 0xb9a6ba86a685) = box12077_12_gram81_run0 :=
  box12077_12_gram81_run0_eq

def box12077_12_gram81 : Tree 12 := .close 3 0xb9a6ba86a685
private theorem box12077_12_gram81_checked : box12077_12_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram81_run (by decide +kernel)

def box12077_12_gram79 : Tree 12 := .split 22 0xa8b982b6a6b9b2a9a9b892b6ba92a8b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285 8 10 (-149058547532635) box12077_12_gram80 box12077_12_gram81
private theorem box12077_12_gram79_checked : box12077_12_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram79_run box12077_12_gram79_left_eq box12077_12_gram79_right_eq box12077_12_gram80_checked box12077_12_gram81_checked

private theorem box12077_12_gram82_run : box12077_12_gram78_right.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram78_right :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram78_right

private def box12077_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram78_right 0 0 10 11 (-72088758595504) false).map Grid.toRows)
private def box12077_12_gram82_left : Option (Grid 12) := box12077_12_gram82_leftRows.map Grid.ofRows
private theorem box12077_12_gram82_left_eq : splitChild? row12077Orientation.signs box12077_12_gram78_right 0 0 10 11 (-72088758595504) false = box12077_12_gram82_left := by decide +kernel

private def box12077_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram78_right 0 0 10 11 (-72088758595504) true).map Grid.toRows)
private def box12077_12_gram82_right : Option (Grid 12) := box12077_12_gram82_rightRows.map Grid.ofRows
private theorem box12077_12_gram82_right_eq : splitChild? row12077Orientation.signs box12077_12_gram78_right 0 0 10 11 (-72088758595504) true = box12077_12_gram82_right := by decide +kernel

private def box12077_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram82_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_12_gram83_run0 : Option (Grid 12) := box12077_12_gram83_run0Rows.map Grid.ofRows
private theorem box12077_12_gram83_run0_eq : (box12077_12_gram82_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_12_gram83_run0 := by decide +kernel

private theorem box12077_12_gram83_run : box12077_12_gram82_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_12_gram83_run0 :=
  box12077_12_gram83_run0_eq

private def box12077_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram83_run0 0 0 8 10 (-67565752232302) false).map Grid.toRows)
private def box12077_12_gram83_left : Option (Grid 12) := box12077_12_gram83_leftRows.map Grid.ofRows
private theorem box12077_12_gram83_left_eq : splitChild? row12077Orientation.signs box12077_12_gram83_run0 0 0 8 10 (-67565752232302) false = box12077_12_gram83_left := by decide +kernel

private def box12077_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram83_run0 0 0 8 10 (-67565752232302) true).map Grid.toRows)
private def box12077_12_gram83_right : Option (Grid 12) := box12077_12_gram83_rightRows.map Grid.ofRows
private theorem box12077_12_gram83_right_eq : splitChild? row12077Orientation.signs box12077_12_gram83_run0 0 0 8 10 (-67565752232302) true = box12077_12_gram83_right := by decide +kernel

private def box12077_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram83_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285))).map Grid.toRows)
private def box12077_12_gram84_run0 : Option (Grid 12) := box12077_12_gram84_run0Rows.map Grid.ofRows
private theorem box12077_12_gram84_run0_eq : (box12077_12_gram83_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285)) = box12077_12_gram84_run0 := by decide +kernel

private theorem box12077_12_gram84_run : box12077_12_gram83_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285) = box12077_12_gram84_run0 :=
  box12077_12_gram84_run0_eq

def box12077_12_gram84 : Tree 12 := .close 7 0xa8b6a685658282a6a6b8a685a285
private theorem box12077_12_gram84_checked : box12077_12_gram84.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram84_run (by decide +kernel)

private def box12077_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram83_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085))).map Grid.toRows)
private def box12077_12_gram85_run0 : Option (Grid 12) := box12077_12_gram85_run0Rows.map Grid.ofRows
private theorem box12077_12_gram85_run0_eq : (box12077_12_gram83_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085)) = box12077_12_gram85_run0 := by decide +kernel

private theorem box12077_12_gram85_run : box12077_12_gram83_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085) = box12077_12_gram85_run0 :=
  box12077_12_gram85_run0_eq

private def box12077_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram85_run0 0 0 10 11 (-94839057151027) false).map Grid.toRows)
private def box12077_12_gram85_left : Option (Grid 12) := box12077_12_gram85_leftRows.map Grid.ofRows
private theorem box12077_12_gram85_left_eq : splitChild? row12077Orientation.signs box12077_12_gram85_run0 0 0 10 11 (-94839057151027) false = box12077_12_gram85_left := by decide +kernel

private def box12077_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram85_run0 0 0 10 11 (-94839057151027) true).map Grid.toRows)
private def box12077_12_gram85_right : Option (Grid 12) := box12077_12_gram85_rightRows.map Grid.ofRows
private theorem box12077_12_gram85_right_eq : splitChild? row12077Orientation.signs box12077_12_gram85_run0 0 0 10 11 (-94839057151027) true = box12077_12_gram85_right := by decide +kernel

private def box12077_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram85_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba))).map Grid.toRows)
private def box12077_12_gram86_run0 : Option (Grid 12) := box12077_12_gram86_run0Rows.map Grid.ofRows
private theorem box12077_12_gram86_run0_eq : (box12077_12_gram85_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba)) = box12077_12_gram86_run0 := by decide +kernel

private theorem box12077_12_gram86_run : box12077_12_gram85_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba) = box12077_12_gram86_run0 :=
  box12077_12_gram86_run0_eq

private def box12077_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram86_run0 0 0 8 10 (-47076956858380) false).map Grid.toRows)
private def box12077_12_gram86_left : Option (Grid 12) := box12077_12_gram86_leftRows.map Grid.ofRows
private theorem box12077_12_gram86_left_eq : splitChild? row12077Orientation.signs box12077_12_gram86_run0 0 0 8 10 (-47076956858380) false = box12077_12_gram86_left := by decide +kernel

private def box12077_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram86_run0 0 0 8 10 (-47076956858380) true).map Grid.toRows)
private def box12077_12_gram86_right : Option (Grid 12) := box12077_12_gram86_rightRows.map Grid.ofRows
private theorem box12077_12_gram86_right_eq : splitChild? row12077Orientation.signs box12077_12_gram86_run0 0 0 8 10 (-47076956858380) true = box12077_12_gram86_right := by decide +kernel

private def box12077_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram86_left.bind (run row12077Orientation.signs 32 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7a38787a674a6a986a376a8b5a0b540b587a5b495ba857685b085506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a860a843a6ba86a986a685a083))).map Grid.toRows)
private def box12077_12_gram87_run0 : Option (Grid 12) := box12077_12_gram87_run0Rows.map Grid.ofRows
private theorem box12077_12_gram87_run0_eq : (box12077_12_gram86_left.bind (run row12077Orientation.signs 32 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7a38787a674a6a986a376a8b5a0b540b587a5b495ba857685b085506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a860a843a6ba86a986a685a083)) = box12077_12_gram87_run0 := by decide +kernel

private def box12077_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram87_run0.bind (run row12077Orientation.signs 18 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7))).map Grid.toRows)
private def box12077_12_gram87_run32 : Option (Grid 12) := box12077_12_gram87_run32Rows.map Grid.ofRows
private theorem box12077_12_gram87_run32_eq : (box12077_12_gram87_run0.bind (run row12077Orientation.signs 18 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7)) = box12077_12_gram87_run32 := by decide +kernel

private theorem box12077_12_gram87_run : box12077_12_gram86_left.bind (run row12077Orientation.signs 50 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7a38787a674a6a986a376a8b5a0b540b587a5b495ba857685b085506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a860a843a6ba86a986a685a083) = box12077_12_gram87_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7a38787a674a6a986a376a8b5a0b540b587a5b495ba857685b085506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a860a843a6ba86a986a685a083 box12077_12_gram87_run0_eq (box12077_12_gram87_run32_eq)

def box12077_12_gram87 : Tree 12 := .close 50 0x70647063406360524031431076ba74ba43bab4a9a9b8a6b865b8b5a8b3a863a860a8b3a7a38787a674a6a986a376a8b5a0b540b587a5b495ba857685b085506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a860a843a6ba86a986a685a083
private theorem box12077_12_gram87_checked : box12077_12_gram87.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram87_run (by decide +kernel)

private def box12077_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram86_right.bind (run row12077Orientation.signs 29 0xa83181baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083))).map Grid.toRows)
private def box12077_12_gram88_run0 : Option (Grid 12) := box12077_12_gram88_run0Rows.map Grid.ofRows
private theorem box12077_12_gram88_run0_eq : (box12077_12_gram86_right.bind (run row12077Orientation.signs 29 0xa83181baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083)) = box12077_12_gram88_run0 := by decide +kernel

private theorem box12077_12_gram88_run : box12077_12_gram86_right.bind (run row12077Orientation.signs 29 0xa83181baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083) = box12077_12_gram88_run0 :=
  box12077_12_gram88_run0_eq

def box12077_12_gram88 : Tree 12 := .close 29 0xa83181baa1b8b1a8a3b7b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787a6a37687baa9b8a6b8a0b876a8a083
private theorem box12077_12_gram88_checked : box12077_12_gram88.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram88_run (by decide +kernel)

def box12077_12_gram86 : Tree 12 := .split 5 0xb58665b9b5a775a887ba 8 10 (-47076956858380) box12077_12_gram87 box12077_12_gram88
private theorem box12077_12_gram86_checked : box12077_12_gram86.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram86_run box12077_12_gram86_left_eq box12077_12_gram86_right_eq box12077_12_gram87_checked box12077_12_gram88_checked

private def box12077_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram85_right.bind (run row12077Orientation.signs 15 0xb58665b890b66032326065b9b0a860a8b5a7a08375a8a37687baa6b8a0b8))).map Grid.toRows)
private def box12077_12_gram89_run0 : Option (Grid 12) := box12077_12_gram89_run0Rows.map Grid.ofRows
private theorem box12077_12_gram89_run0_eq : (box12077_12_gram85_right.bind (run row12077Orientation.signs 15 0xb58665b890b66032326065b9b0a860a8b5a7a08375a8a37687baa6b8a0b8)) = box12077_12_gram89_run0 := by decide +kernel

private theorem box12077_12_gram89_run : box12077_12_gram85_right.bind (run row12077Orientation.signs 15 0xb58665b890b66032326065b9b0a860a8b5a7a08375a8a37687baa6b8a0b8) = box12077_12_gram89_run0 :=
  box12077_12_gram89_run0_eq

private def box12077_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram89_run0 0 0 8 10 (-47076956858380) false).map Grid.toRows)
private def box12077_12_gram89_left : Option (Grid 12) := box12077_12_gram89_leftRows.map Grid.ofRows
private theorem box12077_12_gram89_left_eq : splitChild? row12077Orientation.signs box12077_12_gram89_run0 0 0 8 10 (-47076956858380) false = box12077_12_gram89_left := by decide +kernel

private def box12077_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram89_run0 0 0 8 10 (-47076956858380) true).map Grid.toRows)
private def box12077_12_gram89_right : Option (Grid 12) := box12077_12_gram89_rightRows.map Grid.ofRows
private theorem box12077_12_gram89_right_eq : splitChild? row12077Orientation.signs box12077_12_gram89_run0 0 0 8 10 (-47076956858380) true = box12077_12_gram89_right := by decide +kernel

private def box12077_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram89_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_12_gram90_run0 : Option (Grid 12) := box12077_12_gram90_run0Rows.map Grid.ofRows
private theorem box12077_12_gram90_run0_eq : (box12077_12_gram89_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_12_gram90_run0 := by decide +kernel

private theorem box12077_12_gram90_run : box12077_12_gram89_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_12_gram90_run0 :=
  box12077_12_gram90_run0_eq

def box12077_12_gram90 : Tree 12 := .close 2 0xba86a685
private theorem box12077_12_gram90_checked : box12077_12_gram90.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram90_run (by decide +kernel)

private def box12077_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram89_right.bind (run row12077Orientation.signs 32 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062603240313260431065b890b875a8b3a860a8b5a790b680a6a3764095506260324031a380326087ba54ba43bab4a9a9b8a6b8a0b890b875a8b0a860a8b3a7a083))).map Grid.toRows)
private def box12077_12_gram91_run0 : Option (Grid 12) := box12077_12_gram91_run0Rows.map Grid.ofRows
private theorem box12077_12_gram91_run0_eq : (box12077_12_gram89_right.bind (run row12077Orientation.signs 32 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062603240313260431065b890b875a8b3a860a8b5a790b680a6a3764095506260324031a380326087ba54ba43bab4a9a9b8a6b8a0b890b875a8b0a860a8b3a7a083)) = box12077_12_gram91_run0 := by decide +kernel

private def box12077_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram91_run0.bind (run row12077Orientation.signs 32 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062))).map Grid.toRows)
private def box12077_12_gram91_run32 : Option (Grid 12) := box12077_12_gram91_run32Rows.map Grid.ofRows
private theorem box12077_12_gram91_run32_eq : (box12077_12_gram91_run0.bind (run row12077Orientation.signs 32 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062)) = box12077_12_gram91_run32 := by decide +kernel

private def box12077_12_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram91_run32.bind (run row12077Orientation.signs 24 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260))).map Grid.toRows)
private def box12077_12_gram91_run64 : Option (Grid 12) := box12077_12_gram91_run64Rows.map Grid.ofRows
private theorem box12077_12_gram91_run64_eq : (box12077_12_gram91_run32.bind (run row12077Orientation.signs 24 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260)) = box12077_12_gram91_run64 := by decide +kernel

private theorem box12077_12_gram91_run : box12077_12_gram89_right.bind (run row12077Orientation.signs 88 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062603240313260431065b890b875a8b3a860a8b5a790b680a6a3764095506260324031a380326087ba54ba43bab4a9a9b8a6b8a0b890b875a8b0a860a8b3a7a083) = box12077_12_gram91_run64 :=
  run_from_eq row12077Orientation.signs 32 56 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062603240313260431065b890b875a8b3a860a8b5a790b680a6a3764095506260324031a380326087ba54ba43bab4a9a9b8a6b8a0b890b875a8b0a860a8b3a7a083 box12077_12_gram91_run0_eq (run_from_eq row12077Orientation.signs 32 24 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062 box12077_12_gram91_run32_eq (box12077_12_gram91_run64_eq))

def box12077_12_gram91 : Tree 12 := .close 88 0x513053baa3b8b3a8a3b7b3a7a394b320431093b8b3a8a3b7b096b2868295409590a4a394b36450926032403195803260b4506320431093b8b3a860a8a3b782b690b680a6b0964095a06490545062603240313260431095b865b8b3a860a8a3b7b5a790b6409582659054a083b2635062603240313260431065b890b875a8b3a860a8b5a790b680a6a3764095506260324031a380326087ba54ba43bab4a9a9b8a6b8a0b890b875a8b0a860a8b3a7a083
private theorem box12077_12_gram91_checked : box12077_12_gram91.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram91_run (by decide +kernel)

def box12077_12_gram89 : Tree 12 := .split 15 0xb58665b890b66032326065b9b0a860a8b5a7a08375a8a37687baa6b8a0b8 8 10 (-47076956858380) box12077_12_gram90 box12077_12_gram91
private theorem box12077_12_gram89_checked : box12077_12_gram89.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram89_run box12077_12_gram89_left_eq box12077_12_gram89_right_eq box12077_12_gram90_checked box12077_12_gram91_checked

def box12077_12_gram85 : Tree 12 := .split 3 0xa376a6b8a085 10 11 (-94839057151027) box12077_12_gram86 box12077_12_gram89
private theorem box12077_12_gram85_checked : box12077_12_gram85.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram85_run box12077_12_gram85_left_eq box12077_12_gram85_right_eq box12077_12_gram86_checked box12077_12_gram89_checked

def box12077_12_gram83 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-67565752232302) box12077_12_gram84 box12077_12_gram85
private theorem box12077_12_gram83_checked : box12077_12_gram83.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram83_run box12077_12_gram83_left_eq box12077_12_gram83_right_eq box12077_12_gram84_checked box12077_12_gram85_checked

private def box12077_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram82_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_12_gram92_run0 : Option (Grid 12) := box12077_12_gram92_run0Rows.map Grid.ofRows
private theorem box12077_12_gram92_run0_eq : (box12077_12_gram82_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8)) = box12077_12_gram92_run0 := by decide +kernel

private theorem box12077_12_gram92_run : box12077_12_gram82_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8) = box12077_12_gram92_run0 :=
  box12077_12_gram92_run0_eq

private def box12077_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram92_run0 0 0 8 10 (-67565752232302) false).map Grid.toRows)
private def box12077_12_gram92_left : Option (Grid 12) := box12077_12_gram92_leftRows.map Grid.ofRows
private theorem box12077_12_gram92_left_eq : splitChild? row12077Orientation.signs box12077_12_gram92_run0 0 0 8 10 (-67565752232302) false = box12077_12_gram92_left := by decide +kernel

private def box12077_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram92_run0 0 0 8 10 (-67565752232302) true).map Grid.toRows)
private def box12077_12_gram92_right : Option (Grid 12) := box12077_12_gram92_rightRows.map Grid.ofRows
private theorem box12077_12_gram92_right_eq : splitChild? row12077Orientation.signs box12077_12_gram92_run0 0 0 8 10 (-67565752232302) true = box12077_12_gram92_right := by decide +kernel

private def box12077_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram92_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_12_gram93_run0 : Option (Grid 12) := box12077_12_gram93_run0Rows.map Grid.ofRows
private theorem box12077_12_gram93_run0_eq : (box12077_12_gram92_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_12_gram93_run0 := by decide +kernel

private theorem box12077_12_gram93_run : box12077_12_gram92_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_12_gram93_run0 :=
  box12077_12_gram93_run0_eq

def box12077_12_gram93 : Tree 12 := .close 2 0xba86a685
private theorem box12077_12_gram93_checked : box12077_12_gram93.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram93_run (by decide +kernel)

private def box12077_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram92_right.bind (run row12077Orientation.signs 32 0x76b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b690b6a08350926032326076a875a860a8a376908597ba87baa9b8a6b8a0b890b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_12_gram94_run0 : Option (Grid 12) := box12077_12_gram94_run0Rows.map Grid.ofRows
private theorem box12077_12_gram94_run0_eq : (box12077_12_gram92_right.bind (run row12077Orientation.signs 32 0x76b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b690b6a08350926032326076a875a860a8a376908597ba87baa9b8a6b8a0b890b8b0a8a685a085a083)) = box12077_12_gram94_run0 := by decide +kernel

private def box12077_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram94_run0.bind (run row12077Orientation.signs 7 0x76b997b676b997b676b997b676b9))).map Grid.toRows)
private def box12077_12_gram94_run32 : Option (Grid 12) := box12077_12_gram94_run32Rows.map Grid.ofRows
private theorem box12077_12_gram94_run32_eq : (box12077_12_gram94_run0.bind (run row12077Orientation.signs 7 0x76b997b676b997b676b997b676b9)) = box12077_12_gram94_run32 := by decide +kernel

private theorem box12077_12_gram94_run : box12077_12_gram92_right.bind (run row12077Orientation.signs 39 0x76b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b690b6a08350926032326076a875a860a8a376908597ba87baa9b8a6b8a0b890b8b0a8a685a085a083) = box12077_12_gram94_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x76b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b690b6a08350926032326076a875a860a8a376908597ba87baa9b8a6b8a0b890b8b0a8a685a085a083 box12077_12_gram94_run0_eq (box12077_12_gram94_run32_eq)

private def box12077_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram94_run32 0 0 10 11 (-49338460039981) false).map Grid.toRows)
private def box12077_12_gram94_left : Option (Grid 12) := box12077_12_gram94_leftRows.map Grid.ofRows
private theorem box12077_12_gram94_left_eq : splitChild? row12077Orientation.signs box12077_12_gram94_run32 0 0 10 11 (-49338460039981) false = box12077_12_gram94_left := by decide +kernel

private def box12077_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram94_run32 0 0 10 11 (-49338460039981) true).map Grid.toRows)
private def box12077_12_gram94_right : Option (Grid 12) := box12077_12_gram94_rightRows.map Grid.ofRows
private theorem box12077_12_gram94_right_eq : splitChild? row12077Orientation.signs box12077_12_gram94_run32 0 0 10 11 (-49338460039981) true = box12077_12_gram94_right := by decide +kernel

private def box12077_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram94_left.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250431054ba87b976b9a3b7b5a797b690b6b3764095905450924031431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6b376))).map Grid.toRows)
private def box12077_12_gram95_run0 : Option (Grid 12) := box12077_12_gram95_run0Rows.map Grid.ofRows
private theorem box12077_12_gram95_run0_eq : (box12077_12_gram94_left.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250431054ba87b976b9a3b7b5a797b690b6b3764095905450924031431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6b376)) = box12077_12_gram95_run0 := by decide +kernel

private def box12077_12_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram95_run0.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250))).map Grid.toRows)
private def box12077_12_gram95_run32 : Option (Grid 12) := box12077_12_gram95_run32Rows.map Grid.ofRows
private theorem box12077_12_gram95_run32_eq : (box12077_12_gram95_run0.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250)) = box12077_12_gram95_run32 := by decide +kernel

private def box12077_12_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram95_run32.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083))).map Grid.toRows)
private def box12077_12_gram95_run64 : Option (Grid 12) := box12077_12_gram95_run64Rows.map Grid.ofRows
private theorem box12077_12_gram95_run64_eq : (box12077_12_gram95_run32.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083)) = box12077_12_gram95_run64 := by decide +kernel

private def box12077_12_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram95_run64.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a387))).map Grid.toRows)
private def box12077_12_gram95_run96 : Option (Grid 12) := box12077_12_gram95_run96Rows.map Grid.ofRows
private theorem box12077_12_gram95_run96_eq : (box12077_12_gram95_run64.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a387)) = box12077_12_gram95_run96 := by decide +kernel

private def box12077_12_gram95_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram95_run96.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096))).map Grid.toRows)
private def box12077_12_gram95_run128 : Option (Grid 12) := box12077_12_gram95_run128Rows.map Grid.ofRows
private theorem box12077_12_gram95_run128_eq : (box12077_12_gram95_run96.bind (run row12077Orientation.signs 32 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096)) = box12077_12_gram95_run128 := by decide +kernel

private def box12077_12_gram95_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram95_run128.bind (run row12077Orientation.signs 7 0x9632329192319360913021306320))).map Grid.toRows)
private def box12077_12_gram95_run160 : Option (Grid 12) := box12077_12_gram95_run160Rows.map Grid.ofRows
private theorem box12077_12_gram95_run160_eq : (box12077_12_gram95_run128.bind (run row12077Orientation.signs 7 0x9632329192319360913021306320)) = box12077_12_gram95_run160 := by decide +kernel

private theorem box12077_12_gram95_run : box12077_12_gram94_left.bind (run row12077Orientation.signs 167 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250431054ba87b976b9a3b7b5a797b690b6b3764095905450924031431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6b376) = box12077_12_gram95_run160 :=
  run_from_eq row12077Orientation.signs 32 135 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250431054ba87b976b9a3b7b5a797b690b6b3764095905450924031431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6b376 box12077_12_gram95_run0_eq (run_from_eq row12077Orientation.signs 32 103 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250 box12077_12_gram95_run32_eq (run_from_eq row12077Orientation.signs 32 71 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083 box12077_12_gram95_run64_eq (run_from_eq row12077Orientation.signs 32 39 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a387 box12077_12_gram95_run96_eq (run_from_eq row12077Orientation.signs 32 7 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096 box12077_12_gram95_run128_eq (box12077_12_gram95_run160_eq)))))

def box12077_12_gram95 : Tree 12 := .close 167 0x963232919231936091302130632060b992b690b6b0963295539493549154905451838143539240319580934032405140b230431054ba53ba51bab4a990b860b8a9b7a3b7a38797b692b6b0968096b286b376829542954095a19490545092917260324031729095803250b2307230b13051302130431054ba53ba87b976b9b4a990b860b8b3a8b598a9b7a3b7a38797b6b0967096b37670a5b29540959054509260324031829095803260431097ba54ba87b976b975b9b4a960a8b598a9b7b5a797b642b690b6427640959054a083a6526032403195803260b230431097ba84ba74ba54ba76b9b4a960b875a872a8b0a860a8a9b7a3b797b6a286b376829540959054a0835092403182909580a250431054ba87b976b9a3b7b5a797b690b6b3764095905450924031431076b975a860a897b640959054403197ba87ba54ba43ba76b9b4a9a9b8a6b8b5a797b6b376
private theorem box12077_12_gram95_checked : box12077_12_gram95.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram95_run (by decide +kernel)

private def box12077_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram94_right.bind (run row12077Orientation.signs 21 0xba9797b6a986a8b5a652b5a0a290b58076b997b8b0a890b690a560a5a08387baa6b8a0b8a9b7a3b7b376))).map Grid.toRows)
private def box12077_12_gram96_run0 : Option (Grid 12) := box12077_12_gram96_run0Rows.map Grid.ofRows
private theorem box12077_12_gram96_run0_eq : (box12077_12_gram94_right.bind (run row12077Orientation.signs 21 0xba9797b6a986a8b5a652b5a0a290b58076b997b8b0a890b690a560a5a08387baa6b8a0b8a9b7a3b7b376)) = box12077_12_gram96_run0 := by decide +kernel

private theorem box12077_12_gram96_run : box12077_12_gram94_right.bind (run row12077Orientation.signs 21 0xba9797b6a986a8b5a652b5a0a290b58076b997b8b0a890b690a560a5a08387baa6b8a0b8a9b7a3b7b376) = box12077_12_gram96_run0 :=
  box12077_12_gram96_run0_eq

def box12077_12_gram96 : Tree 12 := .close 21 0xba9797b6a986a8b5a652b5a0a290b58076b997b8b0a890b690a560a5a08387baa6b8a0b8a9b7a3b7b376
private theorem box12077_12_gram96_checked : box12077_12_gram96.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram96_run (by decide +kernel)

def box12077_12_gram94 : Tree 12 := .split 39 0x76b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b8b0a860a897b690b6a08350926032326076a875a860a8a376908597ba87baa9b8a6b8a0b890b8b0a8a685a085a083 10 11 (-49338460039981) box12077_12_gram95 box12077_12_gram96
private theorem box12077_12_gram94_checked : box12077_12_gram94.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram94_run box12077_12_gram94_left_eq box12077_12_gram94_right_eq box12077_12_gram95_checked box12077_12_gram96_checked

def box12077_12_gram92 : Tree 12 := .split 4 0xa376a6b8a6b9a9b8 8 10 (-67565752232302) box12077_12_gram93 box12077_12_gram94
private theorem box12077_12_gram92_checked : box12077_12_gram92.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram92_run box12077_12_gram92_left_eq box12077_12_gram92_right_eq box12077_12_gram93_checked box12077_12_gram94_checked

def box12077_12_gram82 : Tree 12 := .split 0 0x0 10 11 (-72088758595504) box12077_12_gram83 box12077_12_gram92
private theorem box12077_12_gram82_checked : box12077_12_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram82_run box12077_12_gram82_left_eq box12077_12_gram82_right_eq box12077_12_gram83_checked box12077_12_gram92_checked

def box12077_12_gram78 : Tree 12 := .split 1 0xa8b9 8 10 (-108543342980146) box12077_12_gram79 box12077_12_gram82
theorem box12077_12_gram78_checked : box12077_12_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram78_run box12077_12_gram78_left_eq box12077_12_gram78_right_eq box12077_12_gram79_checked box12077_12_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
