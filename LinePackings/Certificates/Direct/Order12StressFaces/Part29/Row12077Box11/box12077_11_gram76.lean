module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

/-! # Gram checks for row 12077 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9))).map Grid.toRows)
private def box12077_11_gram76_run0 : Option (Grid 12) := box12077_11_gram76_run0Rows.map Grid.ofRows
private theorem box12077_11_gram76_run0_eq : (box12077_11_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9)) = box12077_11_gram76_run0 := by decide +kernel

private theorem box12077_11_gram76_run : box12077_11_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9) = box12077_11_gram76_run0 :=
  box12077_11_gram76_run0_eq

private def box12077_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram76_run0 0 0 8 10 (-108609923435078) false).map Grid.toRows)
private def box12077_11_gram76_left : Option (Grid 12) := box12077_11_gram76_leftRows.map Grid.ofRows
private theorem box12077_11_gram76_left_eq : splitChild? row12077Orientation.signs box12077_11_gram76_run0 0 0 8 10 (-108609923435078) false = box12077_11_gram76_left := by decide +kernel

private def box12077_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram76_run0 0 0 8 10 (-108609923435078) true).map Grid.toRows)
private def box12077_11_gram76_right : Option (Grid 12) := box12077_11_gram76_rightRows.map Grid.ofRows
private theorem box12077_11_gram76_right_eq : splitChild? row12077Orientation.signs box12077_11_gram76_run0 0 0 8 10 (-108609923435078) true = box12077_11_gram76_right := by decide +kernel

private def box12077_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram76_left.bind (run row12077Orientation.signs 20 0x82b6b2a9a9b892b6a8b9a6b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285))).map Grid.toRows)
private def box12077_11_gram77_run0 : Option (Grid 12) := box12077_11_gram77_run0Rows.map Grid.ofRows
private theorem box12077_11_gram77_run0_eq : (box12077_11_gram76_left.bind (run row12077Orientation.signs 20 0x82b6b2a9a9b892b6a8b9a6b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285)) = box12077_11_gram77_run0 := by decide +kernel

private theorem box12077_11_gram77_run : box12077_11_gram76_left.bind (run row12077Orientation.signs 20 0x82b6b2a9a9b892b6a8b9a6b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285) = box12077_11_gram77_run0 :=
  box12077_11_gram77_run0_eq

private def box12077_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram77_run0 0 0 8 10 (-149580562121607) false).map Grid.toRows)
private def box12077_11_gram77_left : Option (Grid 12) := box12077_11_gram77_leftRows.map Grid.ofRows
private theorem box12077_11_gram77_left_eq : splitChild? row12077Orientation.signs box12077_11_gram77_run0 0 0 8 10 (-149580562121607) false = box12077_11_gram77_left := by decide +kernel

private def box12077_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram77_run0 0 0 8 10 (-149580562121607) true).map Grid.toRows)
private def box12077_11_gram77_right : Option (Grid 12) := box12077_11_gram77_rightRows.map Grid.ofRows
private theorem box12077_11_gram77_right_eq : splitChild? row12077Orientation.signs box12077_11_gram77_run0 0 0 8 10 (-149580562121607) true = box12077_11_gram77_right := by decide +kernel

private def box12077_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram77_left.bind (run row12077Orientation.signs 15 0xa9b5ba85a9b2b58282baa8b9a2b9b2a9a9b892b6ba96a985a685a2856582))).map Grid.toRows)
private def box12077_11_gram78_run0 : Option (Grid 12) := box12077_11_gram78_run0Rows.map Grid.ofRows
private theorem box12077_11_gram78_run0_eq : (box12077_11_gram77_left.bind (run row12077Orientation.signs 15 0xa9b5ba85a9b2b58282baa8b9a2b9b2a9a9b892b6ba96a985a685a2856582)) = box12077_11_gram78_run0 := by decide +kernel

private theorem box12077_11_gram78_run : box12077_11_gram77_left.bind (run row12077Orientation.signs 15 0xa9b5ba85a9b2b58282baa8b9a2b9b2a9a9b892b6ba96a985a685a2856582) = box12077_11_gram78_run0 :=
  box12077_11_gram78_run0_eq

def box12077_11_gram78 : Tree 12 := .close 15 0xa9b5ba85a9b2b58282baa8b9a2b9b2a9a9b892b6ba96a985a685a2856582
private theorem box12077_11_gram78_checked : box12077_11_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram78_run (by decide +kernel)

private def box12077_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram77_right.bind (run row12077Orientation.signs 5 0xba86a8b5ba85a685b592))).map Grid.toRows)
private def box12077_11_gram79_run0 : Option (Grid 12) := box12077_11_gram79_run0Rows.map Grid.ofRows
private theorem box12077_11_gram79_run0_eq : (box12077_11_gram77_right.bind (run row12077Orientation.signs 5 0xba86a8b5ba85a685b592)) = box12077_11_gram79_run0 := by decide +kernel

private theorem box12077_11_gram79_run : box12077_11_gram77_right.bind (run row12077Orientation.signs 5 0xba86a8b5ba85a685b592) = box12077_11_gram79_run0 :=
  box12077_11_gram79_run0_eq

def box12077_11_gram79 : Tree 12 := .close 5 0xba86a8b5ba85a685b592
private theorem box12077_11_gram79_checked : box12077_11_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram79_run (by decide +kernel)

def box12077_11_gram77 : Tree 12 := .split 20 0x82b6b2a9a9b892b6a8b9a6b9b2a9a9b892b6ba92b2a992b6b586b286658282b682b9b2a9a9b8a285 8 10 (-149580562121607) box12077_11_gram78 box12077_11_gram79
private theorem box12077_11_gram77_checked : box12077_11_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram77_run box12077_11_gram77_left_eq box12077_11_gram77_right_eq box12077_11_gram78_checked box12077_11_gram79_checked

private theorem box12077_11_gram80_run : box12077_11_gram76_right.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram76_right :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram76_right

private def box12077_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram76_right 0 0 10 11 (-71177256309251) false).map Grid.toRows)
private def box12077_11_gram80_left : Option (Grid 12) := box12077_11_gram80_leftRows.map Grid.ofRows
private theorem box12077_11_gram80_left_eq : splitChild? row12077Orientation.signs box12077_11_gram76_right 0 0 10 11 (-71177256309251) false = box12077_11_gram80_left := by decide +kernel

private def box12077_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram76_right 0 0 10 11 (-71177256309251) true).map Grid.toRows)
private def box12077_11_gram80_right : Option (Grid 12) := box12077_11_gram80_rightRows.map Grid.ofRows
private theorem box12077_11_gram80_right_eq : splitChild? row12077Orientation.signs box12077_11_gram76_right 0 0 10 11 (-71177256309251) true = box12077_11_gram80_right := by decide +kernel

private def box12077_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram80_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_11_gram81_run0 : Option (Grid 12) := box12077_11_gram81_run0Rows.map Grid.ofRows
private theorem box12077_11_gram81_run0_eq : (box12077_11_gram80_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_11_gram81_run0 := by decide +kernel

private theorem box12077_11_gram81_run : box12077_11_gram80_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_11_gram81_run0 :=
  box12077_11_gram81_run0_eq

private def box12077_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram81_run0 0 0 8 10 (-67052946920088) false).map Grid.toRows)
private def box12077_11_gram81_left : Option (Grid 12) := box12077_11_gram81_leftRows.map Grid.ofRows
private theorem box12077_11_gram81_left_eq : splitChild? row12077Orientation.signs box12077_11_gram81_run0 0 0 8 10 (-67052946920088) false = box12077_11_gram81_left := by decide +kernel

private def box12077_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram81_run0 0 0 8 10 (-67052946920088) true).map Grid.toRows)
private def box12077_11_gram81_right : Option (Grid 12) := box12077_11_gram81_rightRows.map Grid.ofRows
private theorem box12077_11_gram81_right_eq : splitChild? row12077Orientation.signs box12077_11_gram81_run0 0 0 8 10 (-67052946920088) true = box12077_11_gram81_right := by decide +kernel

private def box12077_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram81_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285))).map Grid.toRows)
private def box12077_11_gram82_run0 : Option (Grid 12) := box12077_11_gram82_run0Rows.map Grid.ofRows
private theorem box12077_11_gram82_run0_eq : (box12077_11_gram81_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285)) = box12077_11_gram82_run0 := by decide +kernel

private theorem box12077_11_gram82_run : box12077_11_gram81_left.bind (run row12077Orientation.signs 7 0xa8b6a685658282a6a6b8a685a285) = box12077_11_gram82_run0 :=
  box12077_11_gram82_run0_eq

def box12077_11_gram82 : Tree 12 := .close 7 0xa8b6a685658282a6a6b8a685a285
private theorem box12077_11_gram82_checked : box12077_11_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram82_run (by decide +kernel)

private def box12077_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram81_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085))).map Grid.toRows)
private def box12077_11_gram83_run0 : Option (Grid 12) := box12077_11_gram83_run0Rows.map Grid.ofRows
private theorem box12077_11_gram83_run0_eq : (box12077_11_gram81_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085)) = box12077_11_gram83_run0 := by decide +kernel

private theorem box12077_11_gram83_run : box12077_11_gram81_right.bind (run row12077Orientation.signs 3 0xa376a6b8a085) = box12077_11_gram83_run0 :=
  box12077_11_gram83_run0_eq

private def box12077_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram83_run0 0 0 10 11 (-94017899261327) false).map Grid.toRows)
private def box12077_11_gram83_left : Option (Grid 12) := box12077_11_gram83_leftRows.map Grid.ofRows
private theorem box12077_11_gram83_left_eq : splitChild? row12077Orientation.signs box12077_11_gram83_run0 0 0 10 11 (-94017899261327) false = box12077_11_gram83_left := by decide +kernel

private def box12077_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram83_run0 0 0 10 11 (-94017899261327) true).map Grid.toRows)
private def box12077_11_gram83_right : Option (Grid 12) := box12077_11_gram83_rightRows.map Grid.ofRows
private theorem box12077_11_gram83_right_eq : splitChild? row12077Orientation.signs box12077_11_gram83_run0 0 0 10 11 (-94017899261327) true = box12077_11_gram83_right := by decide +kernel

private def box12077_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram83_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba))).map Grid.toRows)
private def box12077_11_gram84_run0 : Option (Grid 12) := box12077_11_gram84_run0Rows.map Grid.ofRows
private theorem box12077_11_gram84_run0_eq : (box12077_11_gram83_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba)) = box12077_11_gram84_run0 := by decide +kernel

private theorem box12077_11_gram84_run : box12077_11_gram83_left.bind (run row12077Orientation.signs 5 0xb58665b9b5a775a887ba) = box12077_11_gram84_run0 :=
  box12077_11_gram84_run0_eq

private def box12077_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram84_run0 0 0 8 10 (-46274458662593) false).map Grid.toRows)
private def box12077_11_gram84_left : Option (Grid 12) := box12077_11_gram84_leftRows.map Grid.ofRows
private theorem box12077_11_gram84_left_eq : splitChild? row12077Orientation.signs box12077_11_gram84_run0 0 0 8 10 (-46274458662593) false = box12077_11_gram84_left := by decide +kernel

private def box12077_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram84_run0 0 0 8 10 (-46274458662593) true).map Grid.toRows)
private def box12077_11_gram84_right : Option (Grid 12) := box12077_11_gram84_rightRows.map Grid.ofRows
private theorem box12077_11_gram84_right_eq : splitChild? row12077Orientation.signs box12077_11_gram84_run0 0 0 8 10 (-46274458662593) true = box12077_11_gram84_right := by decide +kernel

private def box12077_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram84_left.bind (run row12077Orientation.signs 32 0x4031431043bab4a9a9b8b3a8b3a7a38787a6a986a376a8b540b587a5b495ba857685506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a8b0a860a843a6ba86a986a685a083))).map Grid.toRows)
private def box12077_11_gram85_run0 : Option (Grid 12) := box12077_11_gram85_run0Rows.map Grid.ofRows
private theorem box12077_11_gram85_run0_eq : (box12077_11_gram84_left.bind (run row12077Orientation.signs 32 0x4031431043bab4a9a9b8b3a8b3a7a38787a6a986a376a8b540b587a5b495ba857685506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a8b0a860a843a6ba86a986a685a083)) = box12077_11_gram85_run0 := by decide +kernel

private def box12077_11_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram85_run0.bind (run row12077Orientation.signs 5 0x4031431043bab4a9a9b8))).map Grid.toRows)
private def box12077_11_gram85_run32 : Option (Grid 12) := box12077_11_gram85_run32Rows.map Grid.ofRows
private theorem box12077_11_gram85_run32_eq : (box12077_11_gram85_run0.bind (run row12077Orientation.signs 5 0x4031431043bab4a9a9b8)) = box12077_11_gram85_run32 := by decide +kernel

private theorem box12077_11_gram85_run : box12077_11_gram84_left.bind (run row12077Orientation.signs 37 0x4031431043bab4a9a9b8b3a8b3a7a38787a6a986a376a8b540b587a5b495ba857685506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a8b0a860a843a6ba86a986a685a083) = box12077_11_gram85_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x4031431043bab4a9a9b8b3a8b3a7a38787a6a986a376a8b540b587a5b495ba857685506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a8b0a860a843a6ba86a986a685a083 box12077_11_gram85_run0_eq (box12077_11_gram85_run32_eq)

def box12077_11_gram85 : Tree 12 := .close 37 0x4031431043bab4a9a9b8b3a8b3a7a38787a6a986a376a8b540b587a5b495ba857685506260324031326087ba75ba54bab4a9a9b8a6b895b865b8b5a8b0a860a843a6ba86a986a685a083
private theorem box12077_11_gram85_checked : box12077_11_gram85.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram85_run (by decide +kernel)

private def box12077_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram84_right.bind (run row12077Orientation.signs 22 0xb1a8b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787baa9b8a6b8a0b8a083))).map Grid.toRows)
private def box12077_11_gram86_run0 : Option (Grid 12) := box12077_11_gram86_run0Rows.map Grid.ofRows
private theorem box12077_11_gram86_run0_eq : (box12077_11_gram84_right.bind (run row12077Orientation.signs 22 0xb1a8b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787baa9b8a6b8a0b8a083)) = box12077_11_gram86_run0 := by decide +kernel

private theorem box12077_11_gram86_run : box12077_11_gram84_right.bind (run row12077Orientation.signs 22 0xb1a8b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787baa9b8a6b8a0b8a083) = box12077_11_gram86_run0 :=
  box12077_11_gram86_run0_eq

def box12077_11_gram86 : Tree 12 := .close 22 0xb1a8b1a7a19491323260b130213093b8b3a863a8b0a8a3b760323260b3a860a8a38787baa9b8a6b8a0b8a083
private theorem box12077_11_gram86_checked : box12077_11_gram86.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram86_run (by decide +kernel)

def box12077_11_gram84 : Tree 12 := .split 5 0xb58665b9b5a775a887ba 8 10 (-46274458662593) box12077_11_gram85 box12077_11_gram86
private theorem box12077_11_gram84_checked : box12077_11_gram84.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram84_run box12077_11_gram84_left_eq box12077_11_gram84_right_eq box12077_11_gram85_checked box12077_11_gram86_checked

private def box12077_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram83_right.bind (run row12077Orientation.signs 32 0x40955092905440314310409590a440314310409590a440314310409590a4403143104031431090b6409560324031326054ba90b6b58650626032326065b865b990b8b0a860a8b5a7a083437175a874a6a37687bab4a9a9b8a6b8a0b8))).map Grid.toRows)
private def box12077_11_gram87_run0 : Option (Grid 12) := box12077_11_gram87_run0Rows.map Grid.ofRows
private theorem box12077_11_gram87_run0_eq : (box12077_11_gram83_right.bind (run row12077Orientation.signs 32 0x40955092905440314310409590a440314310409590a440314310409590a4403143104031431090b6409560324031326054ba90b6b58650626032326065b865b990b8b0a860a8b5a7a083437175a874a6a37687bab4a9a9b8a6b8a0b8)) = box12077_11_gram87_run0 := by decide +kernel

private def box12077_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram87_run0.bind (run row12077Orientation.signs 14 0x40955092905440314310409590a440314310409590a4403143104095))).map Grid.toRows)
private def box12077_11_gram87_run32 : Option (Grid 12) := box12077_11_gram87_run32Rows.map Grid.ofRows
private theorem box12077_11_gram87_run32_eq : (box12077_11_gram87_run0.bind (run row12077Orientation.signs 14 0x40955092905440314310409590a440314310409590a4403143104095)) = box12077_11_gram87_run32 := by decide +kernel

private theorem box12077_11_gram87_run : box12077_11_gram83_right.bind (run row12077Orientation.signs 46 0x40955092905440314310409590a440314310409590a440314310409590a4403143104031431090b6409560324031326054ba90b6b58650626032326065b865b990b8b0a860a8b5a7a083437175a874a6a37687bab4a9a9b8a6b8a0b8) = box12077_11_gram87_run32 :=
  run_from_eq row12077Orientation.signs 32 14 0x40955092905440314310409590a440314310409590a440314310409590a4403143104031431090b6409560324031326054ba90b6b58650626032326065b865b990b8b0a860a8b5a7a083437175a874a6a37687bab4a9a9b8a6b8a0b8 box12077_11_gram87_run0_eq (box12077_11_gram87_run32_eq)

private def box12077_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram87_run32 0 0 8 10 (-46274458662593) false).map Grid.toRows)
private def box12077_11_gram87_left : Option (Grid 12) := box12077_11_gram87_leftRows.map Grid.ofRows
private theorem box12077_11_gram87_left_eq : splitChild? row12077Orientation.signs box12077_11_gram87_run32 0 0 8 10 (-46274458662593) false = box12077_11_gram87_left := by decide +kernel

private def box12077_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram87_run32 0 0 8 10 (-46274458662593) true).map Grid.toRows)
private def box12077_11_gram87_right : Option (Grid 12) := box12077_11_gram87_rightRows.map Grid.ofRows
private theorem box12077_11_gram87_right_eq : splitChild? row12077Orientation.signs box12077_11_gram87_run32 0 0 8 10 (-46274458662593) true = box12077_11_gram87_right := by decide +kernel

private def box12077_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram87_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_11_gram88_run0 : Option (Grid 12) := box12077_11_gram88_run0Rows.map Grid.ofRows
private theorem box12077_11_gram88_run0_eq : (box12077_11_gram87_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_11_gram88_run0 := by decide +kernel

private theorem box12077_11_gram88_run : box12077_11_gram87_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_11_gram88_run0 :=
  box12077_11_gram88_run0_eq

def box12077_11_gram88 : Tree 12 := .close 2 0xba86a685
private theorem box12077_11_gram88_checked : box12077_11_gram88.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram88_run (by decide +kernel)

private def box12077_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram87_right.bind (run row12077Orientation.signs 32 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b054905450926032403195803260431090b875a8b3a860a890b680a64095b05490545092603240319580a3803260431087ba54bab4a9a9b8a6b8a0b860a89054a08340314310))).map Grid.toRows)
private def box12077_11_gram89_run0 : Option (Grid 12) := box12077_11_gram89_run0Rows.map Grid.ofRows
private theorem box12077_11_gram89_run0_eq : (box12077_11_gram87_right.bind (run row12077Orientation.signs 32 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b054905450926032403195803260431090b875a8b3a860a890b680a64095b05490545092603240319580a3803260431087ba54bab4a9a9b8a6b8a0b860a89054a08340314310)) = box12077_11_gram89_run0 := by decide +kernel

private def box12077_11_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram89_run0.bind (run row12077Orientation.signs 32 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b05490545092))).map Grid.toRows)
private def box12077_11_gram89_run32 : Option (Grid 12) := box12077_11_gram89_run32Rows.map Grid.ofRows
private theorem box12077_11_gram89_run32_eq : (box12077_11_gram89_run0.bind (run row12077Orientation.signs 32 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b05490545092)) = box12077_11_gram89_run32 := by decide +kernel

private def box12077_11_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram89_run32.bind (run row12077Orientation.signs 7 0xb3a7b396a3949354549095805380))).map Grid.toRows)
private def box12077_11_gram89_run64 : Option (Grid 12) := box12077_11_gram89_run64Rows.map Grid.ofRows
private theorem box12077_11_gram89_run64_eq : (box12077_11_gram89_run32.bind (run row12077Orientation.signs 7 0xb3a7b396a3949354549095805380)) = box12077_11_gram89_run64 := by decide +kernel

private theorem box12077_11_gram89_run : box12077_11_gram87_right.bind (run row12077Orientation.signs 71 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b054905450926032403195803260431090b875a8b3a860a890b680a64095b05490545092603240319580a3803260431087ba54bab4a9a9b8a6b8a0b860a89054a08340314310) = box12077_11_gram89_run64 :=
  run_from_eq row12077Orientation.signs 32 39 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b054905450926032403195803260431090b875a8b3a860a890b680a64095b05490545092603240319580a3803260431087ba54bab4a9a9b8a6b8a0b860a89054a08340314310 box12077_11_gram89_run0_eq (run_from_eq row12077Orientation.signs 32 7 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b05490545092 box12077_11_gram89_run32_eq (box12077_11_gram89_run64_eq))

def box12077_11_gram89 : Tree 12 := .close 71 0xb3a7b396a394935454909580538093406320431054ba90b863a853a860a880a6409590a4a394a09450926032403195803260b450431093b8b3a860a8a3b7b5a790b680a64095a064b054905450926032403195803260431090b875a8b3a860a890b680a64095b05490545092603240319580a3803260431087ba54bab4a9a9b8a6b8a0b860a89054a08340314310
private theorem box12077_11_gram89_checked : box12077_11_gram89.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram89_run (by decide +kernel)

def box12077_11_gram87 : Tree 12 := .split 46 0x40955092905440314310409590a440314310409590a440314310409590a4403143104031431090b6409560324031326054ba90b6b58650626032326065b865b990b8b0a860a8b5a7a083437175a874a6a37687bab4a9a9b8a6b8a0b8 8 10 (-46274458662593) box12077_11_gram88 box12077_11_gram89
private theorem box12077_11_gram87_checked : box12077_11_gram87.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram87_run box12077_11_gram87_left_eq box12077_11_gram87_right_eq box12077_11_gram88_checked box12077_11_gram89_checked

def box12077_11_gram83 : Tree 12 := .split 3 0xa376a6b8a085 10 11 (-94017899261327) box12077_11_gram84 box12077_11_gram87
private theorem box12077_11_gram83_checked : box12077_11_gram83.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram83_run box12077_11_gram83_left_eq box12077_11_gram83_right_eq box12077_11_gram84_checked box12077_11_gram87_checked

def box12077_11_gram81 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-67052946920088) box12077_11_gram82 box12077_11_gram83
private theorem box12077_11_gram81_checked : box12077_11_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram81_run box12077_11_gram81_left_eq box12077_11_gram81_right_eq box12077_11_gram82_checked box12077_11_gram83_checked

private def box12077_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram80_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_11_gram90_run0 : Option (Grid 12) := box12077_11_gram90_run0Rows.map Grid.ofRows
private theorem box12077_11_gram90_run0_eq : (box12077_11_gram80_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8)) = box12077_11_gram90_run0 := by decide +kernel

private theorem box12077_11_gram90_run : box12077_11_gram80_right.bind (run row12077Orientation.signs 4 0xa376a6b8a6b9a9b8) = box12077_11_gram90_run0 :=
  box12077_11_gram90_run0_eq

private def box12077_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram90_run0 0 0 8 10 (-67052946920088) false).map Grid.toRows)
private def box12077_11_gram90_left : Option (Grid 12) := box12077_11_gram90_leftRows.map Grid.ofRows
private theorem box12077_11_gram90_left_eq : splitChild? row12077Orientation.signs box12077_11_gram90_run0 0 0 8 10 (-67052946920088) false = box12077_11_gram90_left := by decide +kernel

private def box12077_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram90_run0 0 0 8 10 (-67052946920088) true).map Grid.toRows)
private def box12077_11_gram90_right : Option (Grid 12) := box12077_11_gram90_rightRows.map Grid.ofRows
private theorem box12077_11_gram90_right_eq : splitChild? row12077Orientation.signs box12077_11_gram90_run0 0 0 8 10 (-67052946920088) true = box12077_11_gram90_right := by decide +kernel

private def box12077_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram90_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_11_gram91_run0 : Option (Grid 12) := box12077_11_gram91_run0Rows.map Grid.ofRows
private theorem box12077_11_gram91_run0_eq : (box12077_11_gram90_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_11_gram91_run0 := by decide +kernel

private theorem box12077_11_gram91_run : box12077_11_gram90_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_11_gram91_run0 :=
  box12077_11_gram91_run0_eq

def box12077_11_gram91 : Tree 12 := .close 2 0xba86a685
private theorem box12077_11_gram91_checked : box12077_11_gram91.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram91_run (by decide +kernel)

private def box12077_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram90_right.bind (run row12077Orientation.signs 32 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b860b8b0a860a897b6a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_11_gram92_run0 : Option (Grid 12) := box12077_11_gram92_run0Rows.map Grid.ofRows
private theorem box12077_11_gram92_run0_eq : (box12077_11_gram90_right.bind (run row12077Orientation.signs 32 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b860b8b0a860a897b6a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083)) = box12077_11_gram92_run0 := by decide +kernel

private def box12077_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram92_run0.bind (run row12077Orientation.signs 11 0x76b997b676b997b676b997b676b997b676b997b676b9))).map Grid.toRows)
private def box12077_11_gram92_run32 : Option (Grid 12) := box12077_11_gram92_run32Rows.map Grid.ofRows
private theorem box12077_11_gram92_run32_eq : (box12077_11_gram92_run0.bind (run row12077Orientation.signs 11 0x76b997b676b997b676b997b676b997b676b997b676b9)) = box12077_11_gram92_run32 := by decide +kernel

private theorem box12077_11_gram92_run : box12077_11_gram90_right.bind (run row12077Orientation.signs 43 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b860b8b0a860a897b6a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083) = box12077_11_gram92_run32 :=
  run_from_eq row12077Orientation.signs 32 11 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b860b8b0a860a897b6a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083 box12077_11_gram92_run0_eq (box12077_11_gram92_run32_eq)

private def box12077_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram92_run32 0 0 10 11 (-48336613357175) false).map Grid.toRows)
private def box12077_11_gram92_left : Option (Grid 12) := box12077_11_gram92_leftRows.map Grid.ofRows
private theorem box12077_11_gram92_left_eq : splitChild? row12077Orientation.signs box12077_11_gram92_run32 0 0 10 11 (-48336613357175) false = box12077_11_gram92_left := by decide +kernel

private def box12077_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram92_run32 0 0 10 11 (-48336613357175) true).map Grid.toRows)
private def box12077_11_gram92_right : Option (Grid 12) := box12077_11_gram92_rightRows.map Grid.ofRows
private theorem box12077_11_gram92_right_eq : splitChild? row12077Orientation.signs box12077_11_gram92_run32 0 0 10 11 (-48336613357175) true = box12077_11_gram92_right := by decide +kernel

private def box12077_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram92_left.bind (run row12077Orientation.signs 32 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a797b6b09640959054509240319580431054ba76b975b9b5a797b64095905450924031431076b975a897b640959054403197ba87ba54ba43bab4a9a9b8b5a7b376))).map Grid.toRows)
private def box12077_11_gram93_run0 : Option (Grid 12) := box12077_11_gram93_run0Rows.map Grid.ofRows
private theorem box12077_11_gram93_run0_eq : (box12077_11_gram92_left.bind (run row12077Orientation.signs 32 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a797b6b09640959054509240319580431054ba76b975b9b5a797b64095905450924031431076b975a897b640959054403197ba87ba54ba43bab4a9a9b8b5a7b376)) = box12077_11_gram93_run0 := by decide +kernel

private def box12077_11_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram93_run0.bind (run row12077Orientation.signs 32 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a7))).map Grid.toRows)
private def box12077_11_gram93_run32 : Option (Grid 12) := box12077_11_gram93_run32Rows.map Grid.ofRows
private theorem box12077_11_gram93_run32_eq : (box12077_11_gram93_run0.bind (run row12077Orientation.signs 32 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a7)) = box12077_11_gram93_run32 := by decide +kernel

private def box12077_11_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram93_run32.bind (run row12077Orientation.signs 2 0x60b990b8))).map Grid.toRows)
private def box12077_11_gram93_run64 : Option (Grid 12) := box12077_11_gram93_run64Rows.map Grid.ofRows
private theorem box12077_11_gram93_run64_eq : (box12077_11_gram93_run32.bind (run row12077Orientation.signs 2 0x60b990b8)) = box12077_11_gram93_run64 := by decide +kernel

private theorem box12077_11_gram93_run : box12077_11_gram92_left.bind (run row12077Orientation.signs 66 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a797b6b09640959054509240319580431054ba76b975b9b5a797b64095905450924031431076b975a897b640959054403197ba87ba54ba43bab4a9a9b8b5a7b376) = box12077_11_gram93_run64 :=
  run_from_eq row12077Orientation.signs 32 34 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a797b6b09640959054509240319580431054ba76b975b9b5a797b64095905450924031431076b975a897b640959054403197ba87ba54ba43bab4a9a9b8b5a7b376 box12077_11_gram93_run0_eq (run_from_eq row12077Orientation.signs 32 2 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a7 box12077_11_gram93_run32_eq (box12077_11_gram93_run64_eq))

def box12077_11_gram93 : Tree 12 := .close 66 0x60b990b8b0968096905450924031431054bab4a990b860b8b598a9b797b6b09680964095905450926032403195803260b450431054ba76b9b4a990b860b8b598a9b7b5a797b6b09640959054509240319580431054ba76b975b9b5a797b64095905450924031431076b975a897b640959054403197ba87ba54ba43bab4a9a9b8b5a7b376
private theorem box12077_11_gram93_checked : box12077_11_gram93.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram93_run (by decide +kernel)

private def box12077_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram92_right.bind (run row12077Orientation.signs 32 0x9286827682b5b2a592a572a5a295b5a095a0723076b950a997b8b0a890b6a28690a560a5a095a08370835092603265a0a290b580326087baa6b8a0b890b860b8b0a8a9b7a3b797b6b376))).map Grid.toRows)
private def box12077_11_gram94_run0 : Option (Grid 12) := box12077_11_gram94_run0Rows.map Grid.ofRows
private theorem box12077_11_gram94_run0_eq : (box12077_11_gram92_right.bind (run row12077Orientation.signs 32 0x9286827682b5b2a592a572a5a295b5a095a0723076b950a997b8b0a890b6a28690a560a5a095a08370835092603265a0a290b580326087baa6b8a0b890b860b8b0a8a9b7a3b797b6b376)) = box12077_11_gram94_run0 := by decide +kernel

private def box12077_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram94_run0.bind (run row12077Orientation.signs 5 0x9286827682b5b2a592a5))).map Grid.toRows)
private def box12077_11_gram94_run32 : Option (Grid 12) := box12077_11_gram94_run32Rows.map Grid.ofRows
private theorem box12077_11_gram94_run32_eq : (box12077_11_gram94_run0.bind (run row12077Orientation.signs 5 0x9286827682b5b2a592a5)) = box12077_11_gram94_run32 := by decide +kernel

private theorem box12077_11_gram94_run : box12077_11_gram92_right.bind (run row12077Orientation.signs 37 0x9286827682b5b2a592a572a5a295b5a095a0723076b950a997b8b0a890b6a28690a560a5a095a08370835092603265a0a290b580326087baa6b8a0b890b860b8b0a8a9b7a3b797b6b376) = box12077_11_gram94_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x9286827682b5b2a592a572a5a295b5a095a0723076b950a997b8b0a890b6a28690a560a5a095a08370835092603265a0a290b580326087baa6b8a0b890b860b8b0a8a9b7a3b797b6b376 box12077_11_gram94_run0_eq (box12077_11_gram94_run32_eq)

def box12077_11_gram94 : Tree 12 := .close 37 0x9286827682b5b2a592a572a5a295b5a095a0723076b950a997b8b0a890b6a28690a560a5a095a08370835092603265a0a290b580326087baa6b8a0b890b860b8b0a8a9b7a3b797b6b376
private theorem box12077_11_gram94_checked : box12077_11_gram94.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram94_run (by decide +kernel)

def box12077_11_gram92 : Tree 12 := .split 43 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b690b6b5865092603265a0326076b990b860b8b0a860a897b6a083509276a875a8a376908597ba87baa9b8a6b8a0b890b850b8b0a8a685a085a083 10 11 (-48336613357175) box12077_11_gram93 box12077_11_gram94
private theorem box12077_11_gram92_checked : box12077_11_gram92.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram92_run box12077_11_gram92_left_eq box12077_11_gram92_right_eq box12077_11_gram93_checked box12077_11_gram94_checked

def box12077_11_gram90 : Tree 12 := .split 4 0xa376a6b8a6b9a9b8 8 10 (-67052946920088) box12077_11_gram91 box12077_11_gram92
private theorem box12077_11_gram90_checked : box12077_11_gram90.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram90_run box12077_11_gram90_left_eq box12077_11_gram90_right_eq box12077_11_gram91_checked box12077_11_gram92_checked

def box12077_11_gram80 : Tree 12 := .split 0 0x0 10 11 (-71177256309251) box12077_11_gram81 box12077_11_gram90
private theorem box12077_11_gram80_checked : box12077_11_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram80_run box12077_11_gram80_left_eq box12077_11_gram80_right_eq box12077_11_gram81_checked box12077_11_gram90_checked

def box12077_11_gram76 : Tree 12 := .split 1 0xa8b9 8 10 (-108609923435078) box12077_11_gram77 box12077_11_gram80
theorem box12077_11_gram76_checked : box12077_11_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram76_run box12077_11_gram76_left_eq box12077_11_gram76_right_eq box12077_11_gram77_checked box12077_11_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
