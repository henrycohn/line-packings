module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

/-! # Gram checks for row 12077 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_10_gram72_run : box12077_10_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram0_right

private def box12077_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram0_right 0 0 8 10 (-108672282277018) false).map Grid.toRows)
private def box12077_10_gram72_left : Option (Grid 12) := box12077_10_gram72_leftRows.map Grid.ofRows
private theorem box12077_10_gram72_left_eq : splitChild? row12077Orientation.signs box12077_10_gram0_right 0 0 8 10 (-108672282277018) false = box12077_10_gram72_left := by decide +kernel

private def box12077_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram0_right 0 0 8 10 (-108672282277018) true).map Grid.toRows)
private def box12077_10_gram72_right : Option (Grid 12) := box12077_10_gram72_rightRows.map Grid.ofRows
private theorem box12077_10_gram72_right_eq : splitChild? row12077Orientation.signs box12077_10_gram0_right 0 0 8 10 (-108672282277018) true = box12077_10_gram72_right := by decide +kernel

private def box12077_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram72_left.bind (run row12077Orientation.signs 18 0xb586b5926582a6b9b2a9a9b892b6a8b9b2a9a9b892b6ba92b28682b682b9b2a9a9b8a285))).map Grid.toRows)
private def box12077_10_gram73_run0 : Option (Grid 12) := box12077_10_gram73_run0Rows.map Grid.ofRows
private theorem box12077_10_gram73_run0_eq : (box12077_10_gram72_left.bind (run row12077Orientation.signs 18 0xb586b5926582a6b9b2a9a9b892b6a8b9b2a9a9b892b6ba92b28682b682b9b2a9a9b8a285)) = box12077_10_gram73_run0 := by decide +kernel

private theorem box12077_10_gram73_run : box12077_10_gram72_left.bind (run row12077Orientation.signs 18 0xb586b5926582a6b9b2a9a9b892b6a8b9b2a9a9b892b6ba92b28682b682b9b2a9a9b8a285) = box12077_10_gram73_run0 :=
  box12077_10_gram73_run0_eq

private def box12077_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram73_run0 0 0 8 10 (-149962737742721) false).map Grid.toRows)
private def box12077_10_gram73_left : Option (Grid 12) := box12077_10_gram73_leftRows.map Grid.ofRows
private theorem box12077_10_gram73_left_eq : splitChild? row12077Orientation.signs box12077_10_gram73_run0 0 0 8 10 (-149962737742721) false = box12077_10_gram73_left := by decide +kernel

private def box12077_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram73_run0 0 0 8 10 (-149962737742721) true).map Grid.toRows)
private def box12077_10_gram73_right : Option (Grid 12) := box12077_10_gram73_rightRows.map Grid.ofRows
private theorem box12077_10_gram73_right_eq : splitChild? row12077Orientation.signs box12077_10_gram73_run0 0 0 8 10 (-149962737742721) true = box12077_10_gram73_right := by decide +kernel

private def box12077_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram73_left.bind (run row12077Orientation.signs 13 0xa9b5ba85a9b2b58282baa2b9b2a9a9b882b6ba96a985a685a285))).map Grid.toRows)
private def box12077_10_gram74_run0 : Option (Grid 12) := box12077_10_gram74_run0Rows.map Grid.ofRows
private theorem box12077_10_gram74_run0_eq : (box12077_10_gram73_left.bind (run row12077Orientation.signs 13 0xa9b5ba85a9b2b58282baa2b9b2a9a9b882b6ba96a985a685a285)) = box12077_10_gram74_run0 := by decide +kernel

private theorem box12077_10_gram74_run : box12077_10_gram73_left.bind (run row12077Orientation.signs 13 0xa9b5ba85a9b2b58282baa2b9b2a9a9b882b6ba96a985a685a285) = box12077_10_gram74_run0 :=
  box12077_10_gram74_run0_eq

def box12077_10_gram74 : Tree 12 := .close 13 0xa9b5ba85a9b2b58282baa2b9b2a9a9b882b6ba96a985a685a285
private theorem box12077_10_gram74_checked : box12077_10_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram74_run (by decide +kernel)

private def box12077_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram73_right.bind (run row12077Orientation.signs 4 0xba86a8b5ba85a685))).map Grid.toRows)
private def box12077_10_gram75_run0 : Option (Grid 12) := box12077_10_gram75_run0Rows.map Grid.ofRows
private theorem box12077_10_gram75_run0_eq : (box12077_10_gram73_right.bind (run row12077Orientation.signs 4 0xba86a8b5ba85a685)) = box12077_10_gram75_run0 := by decide +kernel

private theorem box12077_10_gram75_run : box12077_10_gram73_right.bind (run row12077Orientation.signs 4 0xba86a8b5ba85a685) = box12077_10_gram75_run0 :=
  box12077_10_gram75_run0_eq

def box12077_10_gram75 : Tree 12 := .close 4 0xba86a8b5ba85a685
private theorem box12077_10_gram75_checked : box12077_10_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram75_run (by decide +kernel)

def box12077_10_gram73 : Tree 12 := .split 18 0xb586b5926582a6b9b2a9a9b892b6a8b9b2a9a9b892b6ba92b28682b682b9b2a9a9b8a285 8 10 (-149962737742721) box12077_10_gram74 box12077_10_gram75
private theorem box12077_10_gram73_checked : box12077_10_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram73_run box12077_10_gram73_left_eq box12077_10_gram73_right_eq box12077_10_gram74_checked box12077_10_gram75_checked

private theorem box12077_10_gram76_run : box12077_10_gram72_right.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram72_right :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram72_right

private def box12077_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram72_right 0 0 10 11 (-70267208676881) false).map Grid.toRows)
private def box12077_10_gram76_left : Option (Grid 12) := box12077_10_gram76_leftRows.map Grid.ofRows
private theorem box12077_10_gram76_left_eq : splitChild? row12077Orientation.signs box12077_10_gram72_right 0 0 10 11 (-70267208676881) false = box12077_10_gram76_left := by decide +kernel

private def box12077_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram72_right 0 0 10 11 (-70267208676881) true).map Grid.toRows)
private def box12077_10_gram76_right : Option (Grid 12) := box12077_10_gram76_rightRows.map Grid.ofRows
private theorem box12077_10_gram76_right_eq : splitChild? row12077Orientation.signs box12077_10_gram72_right 0 0 10 11 (-70267208676881) true = box12077_10_gram76_right := by decide +kernel

private def box12077_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram76_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram77_run0 : Option (Grid 12) := box12077_10_gram77_run0Rows.map Grid.ofRows
private theorem box12077_10_gram77_run0_eq : (box12077_10_gram76_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_10_gram77_run0 := by decide +kernel

private theorem box12077_10_gram77_run : box12077_10_gram76_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_10_gram77_run0 :=
  box12077_10_gram77_run0_eq

private def box12077_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram77_run0 0 0 8 10 (-66539000570634) false).map Grid.toRows)
private def box12077_10_gram77_left : Option (Grid 12) := box12077_10_gram77_leftRows.map Grid.ofRows
private theorem box12077_10_gram77_left_eq : splitChild? row12077Orientation.signs box12077_10_gram77_run0 0 0 8 10 (-66539000570634) false = box12077_10_gram77_left := by decide +kernel

private def box12077_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram77_run0 0 0 8 10 (-66539000570634) true).map Grid.toRows)
private def box12077_10_gram77_right : Option (Grid 12) := box12077_10_gram77_rightRows.map Grid.ofRows
private theorem box12077_10_gram77_right_eq : splitChild? row12077Orientation.signs box12077_10_gram77_run0 0 0 8 10 (-66539000570634) true = box12077_10_gram77_right := by decide +kernel

private def box12077_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram77_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285))).map Grid.toRows)
private def box12077_10_gram78_run0 : Option (Grid 12) := box12077_10_gram78_run0Rows.map Grid.ofRows
private theorem box12077_10_gram78_run0_eq : (box12077_10_gram77_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285)) = box12077_10_gram78_run0 := by decide +kernel

private theorem box12077_10_gram78_run : box12077_10_gram77_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285) = box12077_10_gram78_run0 :=
  box12077_10_gram78_run0_eq

def box12077_10_gram78 : Tree 12 := .close 7 0xa8b6a685658282a6a6b8a685a285
private theorem box12077_10_gram78_checked : box12077_10_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram78_run (by decide +kernel)

private def box12077_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram77_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085))).map Grid.toRows)
private def box12077_10_gram79_run0 : Option (Grid 12) := box12077_10_gram79_run0Rows.map Grid.ofRows
private theorem box12077_10_gram79_run0_eq : (box12077_10_gram77_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085)) = box12077_10_gram79_run0 := by decide +kernel

private theorem box12077_10_gram79_run : box12077_10_gram77_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085) = box12077_10_gram79_run0 :=
  box12077_10_gram79_run0_eq

private def box12077_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram79_run0 0 0 10 11 (-93197953583197) false).map Grid.toRows)
private def box12077_10_gram79_left : Option (Grid 12) := box12077_10_gram79_leftRows.map Grid.ofRows
private theorem box12077_10_gram79_left_eq : splitChild? row12077Orientation.signs box12077_10_gram79_run0 0 0 10 11 (-93197953583197) false = box12077_10_gram79_left := by decide +kernel

private def box12077_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram79_run0 0 0 10 11 (-93197953583197) true).map Grid.toRows)
private def box12077_10_gram79_right : Option (Grid 12) := box12077_10_gram79_rightRows.map Grid.ofRows
private theorem box12077_10_gram79_right_eq : splitChild? row12077Orientation.signs box12077_10_gram79_run0 0 0 10 11 (-93197953583197) true = box12077_10_gram79_right := by decide +kernel

private def box12077_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram79_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba))).map Grid.toRows)
private def box12077_10_gram80_run0 : Option (Grid 12) := box12077_10_gram80_run0Rows.map Grid.ofRows
private theorem box12077_10_gram80_run0_eq : (box12077_10_gram79_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba)) = box12077_10_gram80_run0 := by decide +kernel

private theorem box12077_10_gram80_run : box12077_10_gram79_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba) = box12077_10_gram80_run0 :=
  box12077_10_gram80_run0_eq

private def box12077_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram80_run0 0 0 8 10 (-45472359717442) false).map Grid.toRows)
private def box12077_10_gram80_left : Option (Grid 12) := box12077_10_gram80_leftRows.map Grid.ofRows
private theorem box12077_10_gram80_left_eq : splitChild? row12077Orientation.signs box12077_10_gram80_run0 0 0 8 10 (-45472359717442) false = box12077_10_gram80_left := by decide +kernel

private def box12077_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram80_run0 0 0 8 10 (-45472359717442) true).map Grid.toRows)
private def box12077_10_gram80_right : Option (Grid 12) := box12077_10_gram80_rightRows.map Grid.ofRows
private theorem box12077_10_gram80_right_eq : splitChild? row12077Orientation.signs box12077_10_gram80_run0 0 0 8 10 (-45472359717442) true = box12077_10_gram80_right := by decide +kernel

private def box12077_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram80_left.bind (run row12077Orientation.signs 22 0x40314310437640b5b495506276ba74ba54bab4a9a9b8a6b895b865b876a8b5a8b0a860a8ba86a986a685a083))).map Grid.toRows)
private def box12077_10_gram81_run0 : Option (Grid 12) := box12077_10_gram81_run0Rows.map Grid.ofRows
private theorem box12077_10_gram81_run0_eq : (box12077_10_gram80_left.bind (run row12077Orientation.signs 22 0x40314310437640b5b495506276ba74ba54bab4a9a9b8a6b895b865b876a8b5a8b0a860a8ba86a986a685a083)) = box12077_10_gram81_run0 := by decide +kernel

private theorem box12077_10_gram81_run : box12077_10_gram80_left.bind (run row12077Orientation.signs 22 0x40314310437640b5b495506276ba74ba54bab4a9a9b8a6b895b865b876a8b5a8b0a860a8ba86a986a685a083) = box12077_10_gram81_run0 :=
  box12077_10_gram81_run0_eq

def box12077_10_gram81 : Tree 12 := .close 22 0x40314310437640b5b495506276ba74ba54bab4a9a9b8a6b895b865b876a8b5a8b0a860a8ba86a986a685a083
private theorem box12077_10_gram81_checked : box12077_10_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram81_run (by decide +kernel)

private def box12077_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram80_right.bind (run row12077Orientation.signs 25 0x304143bab3a8a3b7b37640b5506265b876a8b3a860a8b5a7a38787a6a37687ba54bab4a9a9b8a6b8a0b876a875a8b0a8a083))).map Grid.toRows)
private def box12077_10_gram82_run0 : Option (Grid 12) := box12077_10_gram82_run0Rows.map Grid.ofRows
private theorem box12077_10_gram82_run0_eq : (box12077_10_gram80_right.bind (run row12077Orientation.signs 25 0x304143bab3a8a3b7b37640b5506265b876a8b3a860a8b5a7a38787a6a37687ba54bab4a9a9b8a6b8a0b876a875a8b0a8a083)) = box12077_10_gram82_run0 := by decide +kernel

private theorem box12077_10_gram82_run : box12077_10_gram80_right.bind (run row12077Orientation.signs 25 0x304143bab3a8a3b7b37640b5506265b876a8b3a860a8b5a7a38787a6a37687ba54bab4a9a9b8a6b8a0b876a875a8b0a8a083) = box12077_10_gram82_run0 :=
  box12077_10_gram82_run0_eq

def box12077_10_gram82 : Tree 12 := .close 25 0x304143bab3a8a3b7b37640b5506265b876a8b3a860a8b5a7a38787a6a37687ba54bab4a9a9b8a6b8a0b876a875a8b0a8a083
private theorem box12077_10_gram82_checked : box12077_10_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram82_run (by decide +kernel)

def box12077_10_gram80 : Tree 12 := .split 5 0xb58665b9b5a775a887ba 8 10 (-45472359717442) box12077_10_gram81 box12077_10_gram82
private theorem box12077_10_gram80_checked : box12077_10_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram79_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram80_run box12077_10_gram80_left_eq box12077_10_gram80_right_eq box12077_10_gram81_checked box12077_10_gram82_checked

private def box12077_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram79_right.bind (run row12077Orientation.signs 30 0x603240313260431040954031431054bab5864095506254ba65b890b660324031326065b990b8b0a860a8b5a7a08375a8a37687bab4a9a9b8a6b8a0b8))).map Grid.toRows)
private def box12077_10_gram83_run0 : Option (Grid 12) := box12077_10_gram83_run0Rows.map Grid.ofRows
private theorem box12077_10_gram83_run0_eq : (box12077_10_gram79_right.bind (run row12077Orientation.signs 30 0x603240313260431040954031431054bab5864095506254ba65b890b660324031326065b990b8b0a860a8b5a7a08375a8a37687bab4a9a9b8a6b8a0b8)) = box12077_10_gram83_run0 := by decide +kernel

private theorem box12077_10_gram83_run : box12077_10_gram79_right.bind (run row12077Orientation.signs 30 0x603240313260431040954031431054bab5864095506254ba65b890b660324031326065b990b8b0a860a8b5a7a08375a8a37687bab4a9a9b8a6b8a0b8) = box12077_10_gram83_run0 :=
  box12077_10_gram83_run0_eq

private def box12077_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram83_run0 0 0 8 10 (-45472359717442) false).map Grid.toRows)
private def box12077_10_gram83_left : Option (Grid 12) := box12077_10_gram83_leftRows.map Grid.ofRows
private theorem box12077_10_gram83_left_eq : splitChild? row12077Orientation.signs box12077_10_gram83_run0 0 0 8 10 (-45472359717442) false = box12077_10_gram83_left := by decide +kernel

private def box12077_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram83_run0 0 0 8 10 (-45472359717442) true).map Grid.toRows)
private def box12077_10_gram83_right : Option (Grid 12) := box12077_10_gram83_rightRows.map Grid.ofRows
private theorem box12077_10_gram83_right_eq : splitChild? row12077Orientation.signs box12077_10_gram83_run0 0 0 8 10 (-45472359717442) true = box12077_10_gram83_right := by decide +kernel

private def box12077_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram83_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_10_gram84_run0 : Option (Grid 12) := box12077_10_gram84_run0Rows.map Grid.ofRows
private theorem box12077_10_gram84_run0_eq : (box12077_10_gram83_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_10_gram84_run0 := by decide +kernel

private theorem box12077_10_gram84_run : box12077_10_gram83_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_10_gram84_run0 :=
  box12077_10_gram84_run0_eq

def box12077_10_gram84 : Tree 12 := .close 2 0xba86a685
private theorem box12077_10_gram84_checked : box12077_10_gram84.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram84_run (by decide +kernel)

private def box12077_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram83_right.bind (run row12077Orientation.signs 32 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b74095509240319580431090b8b3a8a38790b680a6a3764095b05490545092603240313260431087ba54bab4a9a9b8a6b8a0b860a890b640959054a0836032403132604310))).map Grid.toRows)
private def box12077_10_gram85_run0 : Option (Grid 12) := box12077_10_gram85_run0Rows.map Grid.ofRows
private theorem box12077_10_gram85_run0_eq : (box12077_10_gram83_right.bind (run row12077Orientation.signs 32 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b74095509240319580431090b8b3a8a38790b680a6a3764095b05490545092603240313260431087ba54bab4a9a9b8a6b8a0b860a890b640959054a0836032403132604310)) = box12077_10_gram85_run0 := by decide +kernel

private def box12077_10_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram85_run0.bind (run row12077Orientation.signs 11 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740955092))).map Grid.toRows)
private def box12077_10_gram85_run32 : Option (Grid 12) := box12077_10_gram85_run32Rows.map Grid.ofRows
private theorem box12077_10_gram85_run32_eq : (box12077_10_gram85_run0.bind (run row12077Orientation.signs 11 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740955092)) = box12077_10_gram85_run32 := by decide +kernel

private theorem box12077_10_gram85_run : box12077_10_gram83_right.bind (run row12077Orientation.signs 43 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b74095509240319580431090b8b3a8a38790b680a6a3764095b05490545092603240313260431087ba54bab4a9a9b8a6b8a0b860a890b640959054a0836032403132604310) = box12077_10_gram85_run32 :=
  run_from_eq row12077Orientation.signs 32 11 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b74095509240319580431090b8b3a8a38790b680a6a3764095b05490545092603240313260431087ba54bab4a9a9b8a6b8a0b860a890b640959054a0836032403132604310 box12077_10_gram85_run0_eq (box12077_10_gram85_run32_eq)

def box12077_10_gram85 : Tree 12 := .close 43 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b74095509240319580431090b8b3a8a38790b680a6a3764095b05490545092603240313260431087ba54bab4a9a9b8a6b8a0b860a890b640959054a0836032403132604310
private theorem box12077_10_gram85_checked : box12077_10_gram85.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram85_run (by decide +kernel)

def box12077_10_gram83 : Tree 12 := .split 30 0x603240313260431040954031431054bab5864095506254ba65b890b660324031326065b990b8b0a860a8b5a7a08375a8a37687bab4a9a9b8a6b8a0b8 8 10 (-45472359717442) box12077_10_gram84 box12077_10_gram85
private theorem box12077_10_gram83_checked : box12077_10_gram83.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram79_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram83_run box12077_10_gram83_left_eq box12077_10_gram83_right_eq box12077_10_gram84_checked box12077_10_gram85_checked

def box12077_10_gram79 : Tree 12 := .split 3 0xa376a6b8a085 10 11 (-93197953583197) box12077_10_gram80 box12077_10_gram83
private theorem box12077_10_gram79_checked : box12077_10_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram77_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram79_run box12077_10_gram79_left_eq box12077_10_gram79_right_eq box12077_10_gram80_checked box12077_10_gram83_checked

def box12077_10_gram77 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-66539000570634) box12077_10_gram78 box12077_10_gram79
private theorem box12077_10_gram77_checked : box12077_10_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram77_run box12077_10_gram77_left_eq box12077_10_gram77_right_eq box12077_10_gram78_checked box12077_10_gram79_checked

private def box12077_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram76_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_10_gram86_run0 : Option (Grid 12) := box12077_10_gram86_run0Rows.map Grid.ofRows
private theorem box12077_10_gram86_run0_eq : (box12077_10_gram76_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8)) = box12077_10_gram86_run0 := by decide +kernel

private theorem box12077_10_gram86_run : box12077_10_gram76_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8) = box12077_10_gram86_run0 :=
  box12077_10_gram86_run0_eq

private def box12077_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram86_run0 0 0 8 10 (-66539000570634) false).map Grid.toRows)
private def box12077_10_gram86_left : Option (Grid 12) := box12077_10_gram86_leftRows.map Grid.ofRows
private theorem box12077_10_gram86_left_eq : splitChild? row12077Orientation.signs box12077_10_gram86_run0 0 0 8 10 (-66539000570634) false = box12077_10_gram86_left := by decide +kernel

private def box12077_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram86_run0 0 0 8 10 (-66539000570634) true).map Grid.toRows)
private def box12077_10_gram86_right : Option (Grid 12) := box12077_10_gram86_rightRows.map Grid.ofRows
private theorem box12077_10_gram86_right_eq : splitChild? row12077Orientation.signs box12077_10_gram86_run0 0 0 8 10 (-66539000570634) true = box12077_10_gram86_right := by decide +kernel

private def box12077_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram86_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_10_gram87_run0 : Option (Grid 12) := box12077_10_gram87_run0Rows.map Grid.ofRows
private theorem box12077_10_gram87_run0_eq : (box12077_10_gram86_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_10_gram87_run0 := by decide +kernel

private theorem box12077_10_gram87_run : box12077_10_gram86_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_10_gram87_run0 :=
  box12077_10_gram87_run0_eq

def box12077_10_gram87 : Tree 12 := .close 2 0xba86a685
private theorem box12077_10_gram87_checked : box12077_10_gram87.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram87_run (by decide +kernel)

private def box12077_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram86_right.bind (run row12077Orientation.signs 32 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5a65265a076b997b6a28660323260a25076b997b650926032326076b990b860b8b0a860a897b690b6a08360a8a37697baa9b8a6b8a0b876a8b0a8a685a085a083))).map Grid.toRows)
private def box12077_10_gram88_run0 : Option (Grid 12) := box12077_10_gram88_run0Rows.map Grid.ofRows
private theorem box12077_10_gram88_run0_eq : (box12077_10_gram86_right.bind (run row12077Orientation.signs 32 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5a65265a076b997b6a28660323260a25076b997b650926032326076b990b860b8b0a860a897b690b6a08360a8a37697baa9b8a6b8a0b876a8b0a8a685a085a083)) = box12077_10_gram88_run0 := by decide +kernel

private def box12077_10_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram88_run0.bind (run row12077Orientation.signs 32 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5))).map Grid.toRows)
private def box12077_10_gram88_run32 : Option (Grid 12) := box12077_10_gram88_run32Rows.map Grid.ofRows
private theorem box12077_10_gram88_run32_eq : (box12077_10_gram88_run0.bind (run row12077Orientation.signs 32 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5)) = box12077_10_gram88_run32 := by decide +kernel

private def box12077_10_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram88_run32.bind (run row12077Orientation.signs 32 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a083))).map Grid.toRows)
private def box12077_10_gram88_run64 : Option (Grid 12) := box12077_10_gram88_run64Rows.map Grid.ofRows
private theorem box12077_10_gram88_run64_eq : (box12077_10_gram88_run32.bind (run row12077Orientation.signs 32 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a083)) = box12077_10_gram88_run64 := by decide +kernel

private def box12077_10_gram88_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram88_run64.bind (run row12077Orientation.signs 4 0x97ba54ba76b9b4a9))).map Grid.toRows)
private def box12077_10_gram88_run96 : Option (Grid 12) := box12077_10_gram88_run96Rows.map Grid.ofRows
private theorem box12077_10_gram88_run96_eq : (box12077_10_gram88_run64.bind (run row12077Orientation.signs 4 0x97ba54ba76b9b4a9)) = box12077_10_gram88_run96 := by decide +kernel

private theorem box12077_10_gram88_run : box12077_10_gram86_right.bind (run row12077Orientation.signs 100 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5a65265a076b997b6a28660323260a25076b997b650926032326076b990b860b8b0a860a897b690b6a08360a8a37697baa9b8a6b8a0b876a8b0a8a685a085a083) = box12077_10_gram88_run96 :=
  run_from_eq row12077Orientation.signs 32 68 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5a65265a076b997b6a28660323260a25076b997b650926032326076b990b860b8b0a860a897b690b6a08360a8a37697baa9b8a6b8a0b876a8b0a8a685a085a083 box12077_10_gram88_run0_eq (run_from_eq row12077Orientation.signs 32 36 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5 box12077_10_gram88_run32_eq (run_from_eq row12077Orientation.signs 32 4 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a083 box12077_10_gram88_run64_eq (box12077_10_gram88_run96_eq)))

private def box12077_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram88_run96 0 0 8 10 (-45472359717442) false).map Grid.toRows)
private def box12077_10_gram88_left : Option (Grid 12) := box12077_10_gram88_leftRows.map Grid.ofRows
private theorem box12077_10_gram88_left_eq : splitChild? row12077Orientation.signs box12077_10_gram88_run96 0 0 8 10 (-45472359717442) false = box12077_10_gram88_left := by decide +kernel

private def box12077_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram88_run96 0 0 8 10 (-45472359717442) true).map Grid.toRows)
private def box12077_10_gram88_right : Option (Grid 12) := box12077_10_gram88_rightRows.map Grid.ofRows
private theorem box12077_10_gram88_right_eq : splitChild? row12077Orientation.signs box12077_10_gram88_run96 0 0 8 10 (-45472359717442) true = box12077_10_gram88_right := by decide +kernel

private def box12077_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram88_left.bind (run row12077Orientation.signs 1 0xa685))).map Grid.toRows)
private def box12077_10_gram89_run0 : Option (Grid 12) := box12077_10_gram89_run0Rows.map Grid.ofRows
private theorem box12077_10_gram89_run0_eq : (box12077_10_gram88_left.bind (run row12077Orientation.signs 1 0xa685)) = box12077_10_gram89_run0 := by decide +kernel

private theorem box12077_10_gram89_run : box12077_10_gram88_left.bind (run row12077Orientation.signs 1 0xa685) = box12077_10_gram89_run0 :=
  box12077_10_gram89_run0_eq

def box12077_10_gram89 : Tree 12 := .close 1 0xa685
private theorem box12077_10_gram89_checked : box12077_10_gram89.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram89_run (by decide +kernel)

private def box12077_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram88_right.bind (run row12077Orientation.signs 32 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba76b9b4a9a6b893b8a0b860b8b3a863a832a8b0a8a9b7a3b797b692b682a680a6ba86a986b586a286b37640959054a08365a25092a65260324031a38032604310))).map Grid.toRows)
private def box12077_10_gram90_run0 : Option (Grid 12) := box12077_10_gram90_run0Rows.map Grid.ofRows
private theorem box12077_10_gram90_run0_eq : (box12077_10_gram88_right.bind (run row12077Orientation.signs 32 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba76b9b4a9a6b893b8a0b860b8b3a863a832a8b0a8a9b7a3b797b692b682a680a6ba86a986b586a286b37640959054a08365a25092a65260324031a38032604310)) = box12077_10_gram90_run0 := by decide +kernel

private def box12077_10_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram90_run0.bind (run row12077Orientation.signs 17 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba))).map Grid.toRows)
private def box12077_10_gram90_run32 : Option (Grid 12) := box12077_10_gram90_run32Rows.map Grid.ofRows
private theorem box12077_10_gram90_run32_eq : (box12077_10_gram90_run0.bind (run row12077Orientation.signs 17 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba)) = box12077_10_gram90_run32 := by decide +kernel

private theorem box12077_10_gram90_run : box12077_10_gram88_right.bind (run row12077Orientation.signs 49 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba76b9b4a9a6b893b8a0b860b8b3a863a832a8b0a8a9b7a3b797b692b682a680a6ba86a986b586a286b37640959054a08365a25092a65260324031a38032604310) = box12077_10_gram90_run32 :=
  run_from_eq row12077Orientation.signs 32 17 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba76b9b4a9a6b893b8a0b860b8b3a863a832a8b0a8a9b7a3b797b692b682a680a6ba86a986b586a286b37640959054a08365a25092a65260324031a38032604310 box12077_10_gram90_run0_eq (box12077_10_gram90_run32_eq)

def box12077_10_gram90 : Tree 12 := .close 49 0xb310b1a8b096b376a1949054506291326032403165a03260b13021306320431054ba76b9b4a9a6b893b8a0b860b8b3a863a832a8b0a8a9b7a3b797b692b682a680a6ba86a986b586a286b37640959054a08365a25092a65260324031a38032604310
private theorem box12077_10_gram90_checked : box12077_10_gram90.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram90_run (by decide +kernel)

def box12077_10_gram88 : Tree 12 := .split 100 0x97ba54ba76b9b4a9a2b8b2a860a8a9b7a3b797b682a6ba86a986b286b376409554ba76b9b4a982b682a5b295a083a652403165a0b580b230b0a860a8a9b7a3b797b6a286b376a08376b9a3b797b690b6b37697ba76b9a9b860a897b6ba86a986a65297ba43ba76b9b4a9a9b897b6ba86a986b586a286b376a65265a097ba76b997b6a986a28682a5a65265a076b997b6a28660323260a25076b997b650926032326076b990b860b8b0a860a897b690b6a08360a8a37697baa9b8a6b8a0b876a8b0a8a685a085a083 8 10 (-45472359717442) box12077_10_gram89 box12077_10_gram90
private theorem box12077_10_gram88_checked : box12077_10_gram88.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram88_run box12077_10_gram88_left_eq box12077_10_gram88_right_eq box12077_10_gram89_checked box12077_10_gram90_checked

def box12077_10_gram86 : Tree 12 := .split 4 0xa376a6b8a6b9a9b8 8 10 (-66539000570634) box12077_10_gram87 box12077_10_gram88
private theorem box12077_10_gram86_checked : box12077_10_gram86.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram86_run box12077_10_gram86_left_eq box12077_10_gram86_right_eq box12077_10_gram87_checked box12077_10_gram88_checked

def box12077_10_gram76 : Tree 12 := .split 0 0x0 10 11 (-70267208676881) box12077_10_gram77 box12077_10_gram86
private theorem box12077_10_gram76_checked : box12077_10_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram76_run box12077_10_gram76_left_eq box12077_10_gram76_right_eq box12077_10_gram77_checked box12077_10_gram86_checked

def box12077_10_gram72 : Tree 12 := .split 0 0x0 8 10 (-108672282277018) box12077_10_gram73 box12077_10_gram76
theorem box12077_10_gram72_checked : box12077_10_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram72_run box12077_10_gram72_left_eq box12077_10_gram72_right_eq box12077_10_gram73_checked box12077_10_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
