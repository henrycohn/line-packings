module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

/-! # Gram checks for row 12077 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_14_gram71_run : box12077_14_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram21_right

private def box12077_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram21_right 0 0 8 10 (-72029283308754) false).map Grid.toRows)
private def box12077_14_gram71_left : Option (Grid 12) := box12077_14_gram71_leftRows.map Grid.ofRows
private theorem box12077_14_gram71_left_eq : splitChild? row12077Orientation.signs box12077_14_gram21_right 0 0 8 10 (-72029283308754) false = box12077_14_gram71_left := by decide +kernel

private def box12077_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram21_right 0 0 8 10 (-72029283308754) true).map Grid.toRows)
private def box12077_14_gram71_right : Option (Grid 12) := box12077_14_gram71_rightRows.map Grid.ofRows
private theorem box12077_14_gram71_right_eq : splitChild? row12077Orientation.signs box12077_14_gram21_right 0 0 8 10 (-72029283308754) true = box12077_14_gram71_right := by decide +kernel

private def box12077_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram71_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_14_gram72_run0 : Option (Grid 12) := box12077_14_gram72_run0Rows.map Grid.ofRows
private theorem box12077_14_gram72_run0_eq : (box12077_14_gram71_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_14_gram72_run0 := by decide +kernel

private theorem box12077_14_gram72_run : box12077_14_gram71_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_14_gram72_run0 :=
  box12077_14_gram72_run0_eq

private def box12077_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram72_run0 0 0 10 11 (-141622774436083) false).map Grid.toRows)
private def box12077_14_gram72_left : Option (Grid 12) := box12077_14_gram72_leftRows.map Grid.ofRows
private theorem box12077_14_gram72_left_eq : splitChild? row12077Orientation.signs box12077_14_gram72_run0 0 0 10 11 (-141622774436083) false = box12077_14_gram72_left := by decide +kernel

private def box12077_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram72_run0 0 0 10 11 (-141622774436083) true).map Grid.toRows)
private def box12077_14_gram72_right : Option (Grid 12) := box12077_14_gram72_rightRows.map Grid.ofRows
private theorem box12077_14_gram72_right_eq : splitChild? row12077Orientation.signs box12077_14_gram72_run0 0 0 10 11 (-141622774436083) true = box12077_14_gram72_right := by decide +kernel

private theorem box12077_14_gram73_run : box12077_14_gram72_left.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram72_left :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram72_left

private def box12077_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram72_left 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box12077_14_gram73_left : Option (Grid 12) := box12077_14_gram73_leftRows.map Grid.ofRows
private theorem box12077_14_gram73_left_eq : splitChild? row12077Orientation.signs box12077_14_gram72_left 0 0 8 10 (-93654743833776) false = box12077_14_gram73_left := by decide +kernel

private def box12077_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram72_left 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box12077_14_gram73_right : Option (Grid 12) := box12077_14_gram73_rightRows.map Grid.ofRows
private theorem box12077_14_gram73_right_eq : splitChild? row12077Orientation.signs box12077_14_gram72_left 0 0 8 10 (-93654743833776) true = box12077_14_gram73_right := by decide +kernel

private def box12077_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram73_left.bind (run row12077Orientation.signs 24 0x72a8a28592b682b6b286b295829595b8b5a892b6b586b28665a882a6a685658274a682a6a37697ba87baa9b8a6b8a285))).map Grid.toRows)
private def box12077_14_gram74_run0 : Option (Grid 12) := box12077_14_gram74_run0Rows.map Grid.ofRows
private theorem box12077_14_gram74_run0_eq : (box12077_14_gram73_left.bind (run row12077Orientation.signs 24 0x72a8a28592b682b6b286b295829595b8b5a892b6b586b28665a882a6a685658274a682a6a37697ba87baa9b8a6b8a285)) = box12077_14_gram74_run0 := by decide +kernel

private theorem box12077_14_gram74_run : box12077_14_gram73_left.bind (run row12077Orientation.signs 24 0x72a8a28592b682b6b286b295829595b8b5a892b6b586b28665a882a6a685658274a682a6a37697ba87baa9b8a6b8a285) = box12077_14_gram74_run0 :=
  box12077_14_gram74_run0_eq

private def box12077_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram74_run0 0 0 10 11 (-152907215653820) false).map Grid.toRows)
private def box12077_14_gram74_left : Option (Grid 12) := box12077_14_gram74_leftRows.map Grid.ofRows
private theorem box12077_14_gram74_left_eq : splitChild? row12077Orientation.signs box12077_14_gram74_run0 0 0 10 11 (-152907215653820) false = box12077_14_gram74_left := by decide +kernel

private def box12077_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram74_run0 0 0 10 11 (-152907215653820) true).map Grid.toRows)
private def box12077_14_gram74_right : Option (Grid 12) := box12077_14_gram74_rightRows.map Grid.ofRows
private theorem box12077_14_gram74_right_eq : splitChild? row12077Orientation.signs box12077_14_gram74_run0 0 0 10 11 (-152907215653820) true = box12077_14_gram74_right := by decide +kernel

private def box12077_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram74_left.bind (run row12077Orientation.signs 25 0xa1b9b1a7a194917491bab1a7a19491baa1b7b1a7b194a19491a2213032102197a194b173917297ba74bab4a972a9a9b8b3a7))).map Grid.toRows)
private def box12077_14_gram75_run0 : Option (Grid 12) := box12077_14_gram75_run0Rows.map Grid.ofRows
private theorem box12077_14_gram75_run0_eq : (box12077_14_gram74_left.bind (run row12077Orientation.signs 25 0xa1b9b1a7a194917491bab1a7a19491baa1b7b1a7b194a19491a2213032102197a194b173917297ba74bab4a972a9a9b8b3a7)) = box12077_14_gram75_run0 := by decide +kernel

private theorem box12077_14_gram75_run : box12077_14_gram74_left.bind (run row12077Orientation.signs 25 0xa1b9b1a7a194917491bab1a7a19491baa1b7b1a7b194a19491a2213032102197a194b173917297ba74bab4a972a9a9b8b3a7) = box12077_14_gram75_run0 :=
  box12077_14_gram75_run0_eq

def box12077_14_gram75 : Tree 12 := .close 25 0xa1b9b1a7a194917491bab1a7a19491baa1b7b1a7b194a19491a2213032102197a194b173917297ba74bab4a972a9a9b8b3a7
private theorem box12077_14_gram75_checked : box12077_14_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram75_run (by decide +kernel)

private def box12077_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram74_right.bind (run row12077Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12077_14_gram76_run0 : Option (Grid 12) := box12077_14_gram76_run0Rows.map Grid.ofRows
private theorem box12077_14_gram76_run0_eq : (box12077_14_gram74_right.bind (run row12077Orientation.signs 1 0xb8a5)) = box12077_14_gram76_run0 := by decide +kernel

private theorem box12077_14_gram76_run : box12077_14_gram74_right.bind (run row12077Orientation.signs 1 0xb8a5) = box12077_14_gram76_run0 :=
  box12077_14_gram76_run0_eq

def box12077_14_gram76 : Tree 12 := .close 1 0xb8a5
private theorem box12077_14_gram76_checked : box12077_14_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram76_run (by decide +kernel)

def box12077_14_gram74 : Tree 12 := .split 24 0x72a8a28592b682b6b286b295829595b8b5a892b6b586b28665a882a6a685658274a682a6a37697ba87baa9b8a6b8a285 10 11 (-152907215653820) box12077_14_gram75 box12077_14_gram76
private theorem box12077_14_gram74_checked : box12077_14_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram74_run box12077_14_gram74_left_eq box12077_14_gram74_right_eq box12077_14_gram75_checked box12077_14_gram76_checked

private def box12077_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram73_right.bind (run row12077Orientation.signs 17 0x65b892b6b286b2958295a685826565b995b8b5a8b5a775a874a6a37687baa6b8a085))).map Grid.toRows)
private def box12077_14_gram77_run0 : Option (Grid 12) := box12077_14_gram77_run0Rows.map Grid.ofRows
private theorem box12077_14_gram77_run0_eq : (box12077_14_gram73_right.bind (run row12077Orientation.signs 17 0x65b892b6b286b2958295a685826565b995b8b5a8b5a775a874a6a37687baa6b8a085)) = box12077_14_gram77_run0 := by decide +kernel

private theorem box12077_14_gram77_run : box12077_14_gram73_right.bind (run row12077Orientation.signs 17 0x65b892b6b286b2958295a685826565b995b8b5a8b5a775a874a6a37687baa6b8a085) = box12077_14_gram77_run0 :=
  box12077_14_gram77_run0_eq

private def box12077_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram77_run0 0 0 10 11 (-152907215653820) false).map Grid.toRows)
private def box12077_14_gram77_left : Option (Grid 12) := box12077_14_gram77_leftRows.map Grid.ofRows
private theorem box12077_14_gram77_left_eq : splitChild? row12077Orientation.signs box12077_14_gram77_run0 0 0 10 11 (-152907215653820) false = box12077_14_gram77_left := by decide +kernel

private def box12077_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram77_run0 0 0 10 11 (-152907215653820) true).map Grid.toRows)
private def box12077_14_gram77_right : Option (Grid 12) := box12077_14_gram77_rightRows.map Grid.ofRows
private theorem box12077_14_gram77_right_eq : splitChild? row12077Orientation.signs box12077_14_gram77_run0 0 0 10 11 (-152907215653820) true = box12077_14_gram77_right := by decide +kernel

private def box12077_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram77_left.bind (run row12077Orientation.signs 32 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a194719461749172506272306130213060a8a08570645062603240313260432060a8a06440314320a0b7a087b0847064403143a6729576a875a863a8a38797ba87ba74ba84b964b942b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_14_gram78_run0 : Option (Grid 12) := box12077_14_gram78_run0Rows.map Grid.ofRows
private theorem box12077_14_gram78_run0_eq : (box12077_14_gram77_left.bind (run row12077Orientation.signs 32 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a194719461749172506272306130213060a8a08570645062603240313260432060a8a06440314320a0b7a087b0847064403143a6729576a875a863a8a38797ba87ba74ba84b964b942b9b4a9a9b8a6b8)) = box12077_14_gram78_run0 := by decide +kernel

private def box12077_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram78_run0.bind (run row12077Orientation.signs 26 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a1947194617491725062723061302130))).map Grid.toRows)
private def box12077_14_gram78_run32 : Option (Grid 12) := box12077_14_gram78_run32Rows.map Grid.ofRows
private theorem box12077_14_gram78_run32_eq : (box12077_14_gram78_run0.bind (run row12077Orientation.signs 26 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a1947194617491725062723061302130)) = box12077_14_gram78_run32 := by decide +kernel

private theorem box12077_14_gram78_run : box12077_14_gram77_left.bind (run row12077Orientation.signs 58 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a194719461749172506272306130213060a8a08570645062603240313260432060a8a06440314320a0b7a087b0847064403143a6729576a875a863a8a38797ba87ba74ba84b964b942b9b4a9a9b8a6b8) = box12077_14_gram78_run32 :=
  run_from_eq row12077Orientation.signs 32 26 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a194719461749172506272306130213060a8a08570645062603240313260432060a8a06440314320a0b7a087b0847064403143a6729576a875a863a8a38797ba87ba74ba84b964b942b9b4a9a9b8a6b8 box12077_14_gram78_run0_eq (box12077_14_gram78_run32_eq)

def box12077_14_gram78 : Tree 12 := .close 58 0xb1a7b197b1a4a19471949174748384b14361974161a091ba60a8b1a7b1a681a6a085b1a4a194719461749172506272306130213060a8a08570645062603240313260432060a8a06440314320a0b7a087b0847064403143a6729576a875a863a8a38797ba87ba74ba84b964b942b9b4a9a9b8a6b8
private theorem box12077_14_gram78_checked : box12077_14_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram78_run (by decide +kernel)

private def box12077_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram77_right.bind (run row12077Orientation.signs 32 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8a3b7b1a7b1a4a1947194b173917272a9b3a872a8b3a7a38792b682b674a6b286a376b2958295a285826597ba87ba74ba84b964b9b4a9a9b8a6b895b865b8b5a8))).map Grid.toRows)
private def box12077_14_gram79_run0 : Option (Grid 12) := box12077_14_gram79_run0Rows.map Grid.ofRows
private theorem box12077_14_gram79_run0_eq : (box12077_14_gram77_right.bind (run row12077Orientation.signs 32 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8a3b7b1a7b1a4a1947194b173917272a9b3a872a8b3a7a38792b682b674a6b286a376b2958295a285826597ba87ba74ba84b964b9b4a9a9b8a6b895b865b8b5a8)) = box12077_14_gram79_run0 := by decide +kernel

private def box12077_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram79_run0.bind (run row12077Orientation.signs 15 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8))).map Grid.toRows)
private def box12077_14_gram79_run32 : Option (Grid 12) := box12077_14_gram79_run32Rows.map Grid.ofRows
private theorem box12077_14_gram79_run32_eq : (box12077_14_gram79_run0.bind (run row12077Orientation.signs 15 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8)) = box12077_14_gram79_run32 := by decide +kernel

private theorem box12077_14_gram79_run : box12077_14_gram77_right.bind (run row12077Orientation.signs 47 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8a3b7b1a7b1a4a1947194b173917272a9b3a872a8b3a7a38792b682b674a6b286a376b2958295a285826597ba87ba74ba84b964b9b4a9a9b8a6b895b865b8b5a8) = box12077_14_gram79_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8a3b7b1a7b1a4a1947194b173917272a9b3a872a8b3a7a38792b682b674a6b286a376b2958295a285826597ba87ba74ba84b964b9b4a9a9b8a6b895b865b8b5a8 box12077_14_gram79_run0_eq (box12077_14_gram79_run32_eq)

def box12077_14_gram79 : Tree 12 := .close 47 0xb841843181bab1a9a1b8b1a8b1a791a781a743a6a194719491bab1a963a8a3b7b1a7b1a4a1947194b173917272a9b3a872a8b3a7a38792b682b674a6b286a376b2958295a285826597ba87ba74ba84b964b9b4a9a9b8a6b895b865b8b5a8
private theorem box12077_14_gram79_checked : box12077_14_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram79_run (by decide +kernel)

def box12077_14_gram77 : Tree 12 := .split 17 0x65b892b6b286b2958295a685826565b995b8b5a8b5a775a874a6a37687baa6b8a085 10 11 (-152907215653820) box12077_14_gram78 box12077_14_gram79
private theorem box12077_14_gram77_checked : box12077_14_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram77_run box12077_14_gram77_left_eq box12077_14_gram77_right_eq box12077_14_gram78_checked box12077_14_gram79_checked

def box12077_14_gram73 : Tree 12 := .split 0 0x0 8 10 (-93654743833776) box12077_14_gram74 box12077_14_gram77
private theorem box12077_14_gram73_checked : box12077_14_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram73_run box12077_14_gram73_left_eq box12077_14_gram73_right_eq box12077_14_gram74_checked box12077_14_gram77_checked

private def box12077_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram72_right.bind (run row12077Orientation.signs 1 0xa6b8))).map Grid.toRows)
private def box12077_14_gram80_run0 : Option (Grid 12) := box12077_14_gram80_run0Rows.map Grid.ofRows
private theorem box12077_14_gram80_run0_eq : (box12077_14_gram72_right.bind (run row12077Orientation.signs 1 0xa6b8)) = box12077_14_gram80_run0 := by decide +kernel

private theorem box12077_14_gram80_run : box12077_14_gram72_right.bind (run row12077Orientation.signs 1 0xa6b8) = box12077_14_gram80_run0 :=
  box12077_14_gram80_run0_eq

private def box12077_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram80_run0 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box12077_14_gram80_left : Option (Grid 12) := box12077_14_gram80_leftRows.map Grid.ofRows
private theorem box12077_14_gram80_left_eq : splitChild? row12077Orientation.signs box12077_14_gram80_run0 0 0 8 10 (-93654743833776) false = box12077_14_gram80_left := by decide +kernel

private def box12077_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram80_run0 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box12077_14_gram80_right : Option (Grid 12) := box12077_14_gram80_rightRows.map Grid.ofRows
private theorem box12077_14_gram80_right_eq : splitChild? row12077Orientation.signs box12077_14_gram80_run0 0 0 8 10 (-93654743833776) true = box12077_14_gram80_right := by decide +kernel

private def box12077_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram80_left.bind (run row12077Orientation.signs 5 0xa8b6a685658282a6a285))).map Grid.toRows)
private def box12077_14_gram81_run0 : Option (Grid 12) := box12077_14_gram81_run0Rows.map Grid.ofRows
private theorem box12077_14_gram81_run0_eq : (box12077_14_gram80_left.bind (run row12077Orientation.signs 5 0xa8b6a685658282a6a285)) = box12077_14_gram81_run0 := by decide +kernel

private theorem box12077_14_gram81_run : box12077_14_gram80_left.bind (run row12077Orientation.signs 5 0xa8b6a685658282a6a285) = box12077_14_gram81_run0 :=
  box12077_14_gram81_run0_eq

def box12077_14_gram81 : Tree 12 := .close 5 0xa8b6a685658282a6a285
private theorem box12077_14_gram81_checked : box12077_14_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram81_run (by decide +kernel)

private def box12077_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram80_right.bind (run row12077Orientation.signs 32 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8a6b876a863a872a8a38792b682b687a6b286a8b5a2b5b2958295ba85a285826595b865b876a8b5a8b586b286a68565a874a6a376a685658287ba82a6a286a685))).map Grid.toRows)
private def box12077_14_gram82_run0 : Option (Grid 12) := box12077_14_gram82_run0Rows.map Grid.ofRows
private theorem box12077_14_gram82_run0_eq : (box12077_14_gram80_right.bind (run row12077Orientation.signs 32 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8a6b876a863a872a8a38792b682b687a6b286a8b5a2b5b2958295ba85a285826595b865b876a8b5a8b586b286a68565a874a6a376a685658287ba82a6a286a685)) = box12077_14_gram82_run0 := by decide +kernel

private def box12077_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram82_run0.bind (run row12077Orientation.signs 15 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8))).map Grid.toRows)
private def box12077_14_gram82_run32 : Option (Grid 12) := box12077_14_gram82_run32Rows.map Grid.ofRows
private theorem box12077_14_gram82_run32_eq : (box12077_14_gram82_run0.bind (run row12077Orientation.signs 15 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8)) = box12077_14_gram82_run32 := by decide +kernel

private theorem box12077_14_gram82_run : box12077_14_gram80_right.bind (run row12077Orientation.signs 47 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8a6b876a863a872a8a38792b682b687a6b286a8b5a2b5b2958295ba85a285826595b865b876a8b5a8b586b286a68565a874a6a376a685658287ba82a6a286a685) = box12077_14_gram82_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8a6b876a863a872a8a38792b682b687a6b286a8b5a2b5b2958295ba85a285826595b865b876a8b5a8b586b286a68565a874a6a376a685658287ba82a6a286a685 box12077_14_gram82_run0_eq (box12077_14_gram82_run32_eq)

def box12077_14_gram82 : Tree 12 := .close 47 0xa186a685a19481949174617461839172613097ba76ba74ba84b9b4a9a9b8a6b876a863a872a8a38792b682b687a6b286a8b5a2b5b2958295ba85a285826595b865b876a8b5a8b586b286a68565a874a6a376a685658287ba82a6a286a685
private theorem box12077_14_gram82_checked : box12077_14_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram82_run (by decide +kernel)

def box12077_14_gram80 : Tree 12 := .split 1 0xa6b8 8 10 (-93654743833776) box12077_14_gram81 box12077_14_gram82
private theorem box12077_14_gram80_checked : box12077_14_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram80_run box12077_14_gram80_left_eq box12077_14_gram80_right_eq box12077_14_gram81_checked box12077_14_gram82_checked

def box12077_14_gram72 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-141622774436083) box12077_14_gram73 box12077_14_gram80
private theorem box12077_14_gram72_checked : box12077_14_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram72_run box12077_14_gram72_left_eq box12077_14_gram72_right_eq box12077_14_gram73_checked box12077_14_gram80_checked

private def box12077_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram71_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a085a083))).map Grid.toRows)
private def box12077_14_gram83_run0 : Option (Grid 12) := box12077_14_gram83_run0Rows.map Grid.ofRows
private theorem box12077_14_gram83_run0_eq : (box12077_14_gram71_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a085a083)) = box12077_14_gram83_run0 := by decide +kernel

private theorem box12077_14_gram83_run : box12077_14_gram71_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a085a083) = box12077_14_gram83_run0 :=
  box12077_14_gram83_run0_eq

private def box12077_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram83_run0 0 0 10 11 (-141622774436083) false).map Grid.toRows)
private def box12077_14_gram83_left : Option (Grid 12) := box12077_14_gram83_leftRows.map Grid.ofRows
private theorem box12077_14_gram83_left_eq : splitChild? row12077Orientation.signs box12077_14_gram83_run0 0 0 10 11 (-141622774436083) false = box12077_14_gram83_left := by decide +kernel

private def box12077_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram83_run0 0 0 10 11 (-141622774436083) true).map Grid.toRows)
private def box12077_14_gram83_right : Option (Grid 12) := box12077_14_gram83_rightRows.map Grid.ofRows
private theorem box12077_14_gram83_right_eq : splitChild? row12077Orientation.signs box12077_14_gram83_run0 0 0 10 11 (-141622774436083) true = box12077_14_gram83_right := by decide +kernel

private theorem box12077_14_gram84_run : box12077_14_gram83_left.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram83_left :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram83_left

private def box12077_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram83_left 0 0 8 10 (-50403822783732) false).map Grid.toRows)
private def box12077_14_gram84_left : Option (Grid 12) := box12077_14_gram84_leftRows.map Grid.ofRows
private theorem box12077_14_gram84_left_eq : splitChild? row12077Orientation.signs box12077_14_gram83_left 0 0 8 10 (-50403822783732) false = box12077_14_gram84_left := by decide +kernel

private def box12077_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram83_left 0 0 8 10 (-50403822783732) true).map Grid.toRows)
private def box12077_14_gram84_right : Option (Grid 12) := box12077_14_gram84_rightRows.map Grid.ofRows
private theorem box12077_14_gram84_right_eq : splitChild? row12077Orientation.signs box12077_14_gram83_left 0 0 8 10 (-50403822783732) true = box12077_14_gram84_right := by decide +kernel

private def box12077_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram84_left.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba))).map Grid.toRows)
private def box12077_14_gram85_run0 : Option (Grid 12) := box12077_14_gram85_run0Rows.map Grid.ofRows
private theorem box12077_14_gram85_run0_eq : (box12077_14_gram84_left.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba)) = box12077_14_gram85_run0 := by decide +kernel

private theorem box12077_14_gram85_run : box12077_14_gram84_left.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba) = box12077_14_gram85_run0 :=
  box12077_14_gram85_run0_eq

private def box12077_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram85_run0 0 0 10 11 (-152907215653820) false).map Grid.toRows)
private def box12077_14_gram85_left : Option (Grid 12) := box12077_14_gram85_leftRows.map Grid.ofRows
private theorem box12077_14_gram85_left_eq : splitChild? row12077Orientation.signs box12077_14_gram85_run0 0 0 10 11 (-152907215653820) false = box12077_14_gram85_left := by decide +kernel

private def box12077_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram85_run0 0 0 10 11 (-152907215653820) true).map Grid.toRows)
private def box12077_14_gram85_right : Option (Grid 12) := box12077_14_gram85_rightRows.map Grid.ofRows
private theorem box12077_14_gram85_right_eq : splitChild? row12077Orientation.signs box12077_14_gram85_run0 0 0 10 11 (-152907215653820) true = box12077_14_gram85_right := by decide +kernel

private def box12077_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram85_left.bind (run row12077Orientation.signs 23 0x917661b4b1a491a461a4a1949164a1838163a3b76174613076a8b3a863a8a387a37697ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_14_gram86_run0 : Option (Grid 12) := box12077_14_gram86_run0Rows.map Grid.ofRows
private theorem box12077_14_gram86_run0_eq : (box12077_14_gram85_left.bind (run row12077Orientation.signs 23 0x917661b4b1a491a461a4a1949164a1838163a3b76174613076a8b3a863a8a387a37697ba87ba74bab4a9a9b8a6b8)) = box12077_14_gram86_run0 := by decide +kernel

private theorem box12077_14_gram86_run : box12077_14_gram85_left.bind (run row12077Orientation.signs 23 0x917661b4b1a491a461a4a1949164a1838163a3b76174613076a8b3a863a8a387a37697ba87ba74bab4a9a9b8a6b8) = box12077_14_gram86_run0 :=
  box12077_14_gram86_run0_eq

def box12077_14_gram86 : Tree 12 := .close 23 0x917661b4b1a491a461a4a1949164a1838163a3b76174613076a8b3a863a8a387a37697ba87ba74bab4a9a9b8a6b8
private theorem box12077_14_gram86_checked : box12077_14_gram86.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram86_run (by decide +kernel)

private def box12077_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram85_right.bind (run row12077Orientation.signs 32 0x40634361604140316130432043ba63a860a8a3b7a0b742b6b295617470644031613074ba43ba76a8b3a863a8b3a7a387b286a376826587bab4a9a9b8a6b865b8b5a8))).map Grid.toRows)
private def box12077_14_gram87_run0 : Option (Grid 12) := box12077_14_gram87_run0Rows.map Grid.ofRows
private theorem box12077_14_gram87_run0_eq : (box12077_14_gram85_right.bind (run row12077Orientation.signs 32 0x40634361604140316130432043ba63a860a8a3b7a0b742b6b295617470644031613074ba43ba76a8b3a863a8b3a7a387b286a376826587bab4a9a9b8a6b865b8b5a8)) = box12077_14_gram87_run0 := by decide +kernel

private def box12077_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram87_run0.bind (run row12077Orientation.signs 1 0x4063))).map Grid.toRows)
private def box12077_14_gram87_run32 : Option (Grid 12) := box12077_14_gram87_run32Rows.map Grid.ofRows
private theorem box12077_14_gram87_run32_eq : (box12077_14_gram87_run0.bind (run row12077Orientation.signs 1 0x4063)) = box12077_14_gram87_run32 := by decide +kernel

private theorem box12077_14_gram87_run : box12077_14_gram85_right.bind (run row12077Orientation.signs 33 0x40634361604140316130432043ba63a860a8a3b7a0b742b6b295617470644031613074ba43ba76a8b3a863a8b3a7a387b286a376826587bab4a9a9b8a6b865b8b5a8) = box12077_14_gram87_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x40634361604140316130432043ba63a860a8a3b7a0b742b6b295617470644031613074ba43ba76a8b3a863a8b3a7a387b286a376826587bab4a9a9b8a6b865b8b5a8 box12077_14_gram87_run0_eq (box12077_14_gram87_run32_eq)

def box12077_14_gram87 : Tree 12 := .close 33 0x40634361604140316130432043ba63a860a8a3b7a0b742b6b295617470644031613074ba43ba76a8b3a863a8b3a7a387b286a376826587bab4a9a9b8a6b865b8b5a8
private theorem box12077_14_gram87_checked : box12077_14_gram87.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram87_run (by decide +kernel)

def box12077_14_gram85 : Tree 12 := .split 4 0x65b9b5a775a887ba 10 11 (-152907215653820) box12077_14_gram86 box12077_14_gram87
private theorem box12077_14_gram85_checked : box12077_14_gram85.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram85_run box12077_14_gram85_left_eq box12077_14_gram85_right_eq box12077_14_gram86_checked box12077_14_gram87_checked

private def box12077_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram84_right.bind (run row12077Orientation.signs 22 0x304143a640a6a083a063603263a8a3b7329593b8b3a853a8a3b7a37676a8b3a863a8a38787a687baa6b8a085))).map Grid.toRows)
private def box12077_14_gram88_run0 : Option (Grid 12) := box12077_14_gram88_run0Rows.map Grid.ofRows
private theorem box12077_14_gram88_run0_eq : (box12077_14_gram84_right.bind (run row12077Orientation.signs 22 0x304143a640a6a083a063603263a8a3b7329593b8b3a853a8a3b7a37676a8b3a863a8a38787a687baa6b8a085)) = box12077_14_gram88_run0 := by decide +kernel

private theorem box12077_14_gram88_run : box12077_14_gram84_right.bind (run row12077Orientation.signs 22 0x304143a640a6a083a063603263a8a3b7329593b8b3a853a8a3b7a37676a8b3a863a8a38787a687baa6b8a085) = box12077_14_gram88_run0 :=
  box12077_14_gram88_run0_eq

def box12077_14_gram88 : Tree 12 := .close 22 0x304143a640a6a083a063603263a8a3b7329593b8b3a853a8a3b7a37676a8b3a863a8a38787a687baa6b8a085
private theorem box12077_14_gram88_checked : box12077_14_gram88.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram88_run (by decide +kernel)

def box12077_14_gram84 : Tree 12 := .split 0 0x0 8 10 (-50403822783732) box12077_14_gram85 box12077_14_gram88
private theorem box12077_14_gram84_checked : box12077_14_gram84.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram84_run box12077_14_gram84_left_eq box12077_14_gram84_right_eq box12077_14_gram85_checked box12077_14_gram88_checked

private def box12077_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram83_right.bind (run row12077Orientation.signs 7 0x65b9b5a775a887baa6b8a0b8b0a8))).map Grid.toRows)
private def box12077_14_gram89_run0 : Option (Grid 12) := box12077_14_gram89_run0Rows.map Grid.ofRows
private theorem box12077_14_gram89_run0_eq : (box12077_14_gram83_right.bind (run row12077Orientation.signs 7 0x65b9b5a775a887baa6b8a0b8b0a8)) = box12077_14_gram89_run0 := by decide +kernel

private theorem box12077_14_gram89_run : box12077_14_gram83_right.bind (run row12077Orientation.signs 7 0x65b9b5a775a887baa6b8a0b8b0a8) = box12077_14_gram89_run0 :=
  box12077_14_gram89_run0_eq

private def box12077_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram89_run0 0 0 8 10 (-50403822783732) false).map Grid.toRows)
private def box12077_14_gram89_left : Option (Grid 12) := box12077_14_gram89_leftRows.map Grid.ofRows
private theorem box12077_14_gram89_left_eq : splitChild? row12077Orientation.signs box12077_14_gram89_run0 0 0 8 10 (-50403822783732) false = box12077_14_gram89_left := by decide +kernel

private def box12077_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram89_run0 0 0 8 10 (-50403822783732) true).map Grid.toRows)
private def box12077_14_gram89_right : Option (Grid 12) := box12077_14_gram89_rightRows.map Grid.ofRows
private theorem box12077_14_gram89_right_eq : splitChild? row12077Orientation.signs box12077_14_gram89_run0 0 0 8 10 (-50403822783732) true = box12077_14_gram89_right := by decide +kernel

private def box12077_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram89_left.bind (run row12077Orientation.signs 32 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a560323260a2b8b3a863a8a3b792b642b6b286b2958295b3a860a8a3b7a6858265a08375ba95b865b8b5a875a8b3a8b5a7a387a37697ba87bab4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_14_gram90_run0 : Option (Grid 12) := box12077_14_gram90_run0Rows.map Grid.ofRows
private theorem box12077_14_gram90_run0_eq : (box12077_14_gram89_left.bind (run row12077Orientation.signs 32 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a560323260a2b8b3a863a8a3b792b642b6b286b2958295b3a860a8a3b7a6858265a08375ba95b865b8b5a875a8b3a8b5a7a387a37697ba87bab4a9a9b8a6b875a8)) = box12077_14_gram90_run0 := by decide +kernel

private def box12077_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram90_run0.bind (run row12077Orientation.signs 28 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a5))).map Grid.toRows)
private def box12077_14_gram90_run32 : Option (Grid 12) := box12077_14_gram90_run32Rows.map Grid.ofRows
private theorem box12077_14_gram90_run32_eq : (box12077_14_gram90_run0.bind (run row12077Orientation.signs 28 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a5)) = box12077_14_gram90_run32 := by decide +kernel

private theorem box12077_14_gram90_run : box12077_14_gram89_left.bind (run row12077Orientation.signs 60 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a560323260a2b8b3a863a8a3b792b642b6b286b2958295b3a860a8a3b7a6858265a08375ba95b865b8b5a875a8b3a8b5a7a387a37697ba87bab4a9a9b8a6b875a8) = box12077_14_gram90_run32 :=
  run_from_eq row12077Orientation.signs 32 28 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a560323260a2b8b3a863a8a3b792b642b6b286b2958295b3a860a8a3b7a6858265a08375ba95b865b8b5a875a8b3a8b5a7a387a37697ba87bab4a9a9b8a6b875a8 box12077_14_gram90_run0_eq (box12077_14_gram90_run32_eq)

def box12077_14_gram90 : Tree 12 := .close 60 0x60a4a064a06340636043603232414031213043204210321063a8a3b7219743a691a4a18372638163403161302130b3a863a8a3b743a672a560323260a2b8b3a863a8a3b792b642b6b286b2958295b3a860a8a3b7a6858265a08375ba95b865b8b5a875a8b3a8b5a7a387a37697ba87bab4a9a9b8a6b875a8
private theorem box12077_14_gram90_checked : box12077_14_gram90.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram90_run (by decide +kernel)

private def box12077_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram89_right.bind (run row12077Orientation.signs 32 0x91b8b1a791a7b1a681a6b1a491a4a1946174a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a08376a8b3a8a38787a674a6a37697ba87ba74bab4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_14_gram91_run0 : Option (Grid 12) := box12077_14_gram91_run0Rows.map Grid.ofRows
private theorem box12077_14_gram91_run0_eq : (box12077_14_gram89_right.bind (run row12077Orientation.signs 32 0x91b8b1a791a7b1a681a6b1a491a4a1946174a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a08376a8b3a8a38787a674a6a37697ba87ba74bab4a9a9b8a6b876a8)) = box12077_14_gram91_run0 := by decide +kernel

private def box12077_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram91_run0.bind (run row12077Orientation.signs 7 0x91b8b1a791a7b1a681a6b1a491a4))).map Grid.toRows)
private def box12077_14_gram91_run32 : Option (Grid 12) := box12077_14_gram91_run32Rows.map Grid.ofRows
private theorem box12077_14_gram91_run32_eq : (box12077_14_gram91_run0.bind (run row12077Orientation.signs 7 0x91b8b1a791a7b1a681a6b1a491a4)) = box12077_14_gram91_run32 := by decide +kernel

private theorem box12077_14_gram91_run : box12077_14_gram89_right.bind (run row12077Orientation.signs 39 0x91b8b1a791a7b1a681a6b1a491a4a1946174a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a08376a8b3a8a38787a674a6a37697ba87ba74bab4a9a9b8a6b876a8) = box12077_14_gram91_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x91b8b1a791a7b1a681a6b1a491a4a1946174a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a08376a8b3a8a38787a674a6a37697ba87ba74bab4a9a9b8a6b876a8 box12077_14_gram91_run0_eq (box12077_14_gram91_run32_eq)

def box12077_14_gram91 : Tree 12 := .close 39 0x91b8b1a791a7b1a681a6b1a491a4a1946174a1838163913232606130213093b8b3a863a8a3b760323260b3a863a860a8a3b7a08376a8b3a8a38787a674a6a37697ba87ba74bab4a9a9b8a6b876a8
private theorem box12077_14_gram91_checked : box12077_14_gram91.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram91_run (by decide +kernel)

def box12077_14_gram89 : Tree 12 := .split 7 0x65b9b5a775a887baa6b8a0b8b0a8 8 10 (-50403822783732) box12077_14_gram90 box12077_14_gram91
private theorem box12077_14_gram89_checked : box12077_14_gram89.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram89_run box12077_14_gram89_left_eq box12077_14_gram89_right_eq box12077_14_gram90_checked box12077_14_gram91_checked

def box12077_14_gram83 : Tree 12 := .split 4 0xa6b9a9b8a085a083 10 11 (-141622774436083) box12077_14_gram84 box12077_14_gram89
private theorem box12077_14_gram83_checked : box12077_14_gram83.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram83_run box12077_14_gram83_left_eq box12077_14_gram83_right_eq box12077_14_gram84_checked box12077_14_gram89_checked

def box12077_14_gram71 : Tree 12 := .split 0 0x0 8 10 (-72029283308754) box12077_14_gram72 box12077_14_gram83
theorem box12077_14_gram71_checked : box12077_14_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram71_run box12077_14_gram71_left_eq box12077_14_gram71_right_eq box12077_14_gram72_checked box12077_14_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
