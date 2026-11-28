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
private theorem box12077_12_gram61_run : box12077_12_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram19_right

private def box12077_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram19_right 0 0 8 10 (-70861200318567) false).map Grid.toRows)
private def box12077_12_gram61_left : Option (Grid 12) := box12077_12_gram61_leftRows.map Grid.ofRows
private theorem box12077_12_gram61_left_eq : splitChild? row12077Orientation.signs box12077_12_gram19_right 0 0 8 10 (-70861200318567) false = box12077_12_gram61_left := by decide +kernel

private def box12077_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram19_right 0 0 8 10 (-70861200318567) true).map Grid.toRows)
private def box12077_12_gram61_right : Option (Grid 12) := box12077_12_gram61_rightRows.map Grid.ofRows
private theorem box12077_12_gram61_right_eq : splitChild? row12077Orientation.signs box12077_12_gram19_right 0 0 8 10 (-70861200318567) true = box12077_12_gram61_right := by decide +kernel

private def box12077_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram61_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_12_gram62_run0 : Option (Grid 12) := box12077_12_gram62_run0Rows.map Grid.ofRows
private theorem box12077_12_gram62_run0_eq : (box12077_12_gram61_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_12_gram62_run0 := by decide +kernel

private theorem box12077_12_gram62_run : box12077_12_gram61_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_12_gram62_run0 :=
  box12077_12_gram62_run0_eq

private def box12077_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram62_run0 0 0 10 11 (-140339654262072) false).map Grid.toRows)
private def box12077_12_gram62_left : Option (Grid 12) := box12077_12_gram62_leftRows.map Grid.ofRows
private theorem box12077_12_gram62_left_eq : splitChild? row12077Orientation.signs box12077_12_gram62_run0 0 0 10 11 (-140339654262072) false = box12077_12_gram62_left := by decide +kernel

private def box12077_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram62_run0 0 0 10 11 (-140339654262072) true).map Grid.toRows)
private def box12077_12_gram62_right : Option (Grid 12) := box12077_12_gram62_rightRows.map Grid.ofRows
private theorem box12077_12_gram62_right_eq : splitChild? row12077Orientation.signs box12077_12_gram62_run0 0 0 10 11 (-140339654262072) true = box12077_12_gram62_right := by decide +kernel

private theorem box12077_12_gram63_run : box12077_12_gram62_left.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram62_left :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram62_left

private def box12077_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram62_left 0 0 8 10 (-92997719735622) false).map Grid.toRows)
private def box12077_12_gram63_left : Option (Grid 12) := box12077_12_gram63_leftRows.map Grid.ofRows
private theorem box12077_12_gram63_left_eq : splitChild? row12077Orientation.signs box12077_12_gram62_left 0 0 8 10 (-92997719735622) false = box12077_12_gram63_left := by decide +kernel

private def box12077_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram62_left 0 0 8 10 (-92997719735622) true).map Grid.toRows)
private def box12077_12_gram63_right : Option (Grid 12) := box12077_12_gram63_rightRows.map Grid.ofRows
private theorem box12077_12_gram63_right_eq : splitChild? row12077Orientation.signs box12077_12_gram62_left 0 0 8 10 (-92997719735622) true = box12077_12_gram63_right := by decide +kernel

private def box12077_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram63_left.bind (run row12077Orientation.signs 32 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295a285a194917297ba72a9a9b853b872a8b3a792b682b6b286b2958295ba85a285826595b865b8b5a8b58665a8658275a882a6a37697ba87baa9b8a6b853a8a285))).map Grid.toRows)
private def box12077_12_gram64_run0 : Option (Grid 12) := box12077_12_gram64_run0Rows.map Grid.ofRows
private theorem box12077_12_gram64_run0_eq : (box12077_12_gram63_left.bind (run row12077Orientation.signs 32 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295a285a194917297ba72a9a9b853b872a8b3a792b682b6b286b2958295ba85a285826595b865b8b5a8b58665a8658275a882a6a37697ba87baa9b8a6b853a8a285)) = box12077_12_gram64_run0 := by decide +kernel

private def box12077_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram64_run0.bind (run row12077Orientation.signs 19 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295))).map Grid.toRows)
private def box12077_12_gram64_run32 : Option (Grid 12) := box12077_12_gram64_run32Rows.map Grid.ofRows
private theorem box12077_12_gram64_run32_eq : (box12077_12_gram64_run0.bind (run row12077Orientation.signs 19 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295)) = box12077_12_gram64_run32 := by decide +kernel

private theorem box12077_12_gram64_run : box12077_12_gram63_left.bind (run row12077Orientation.signs 51 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295a285a194917297ba72a9a9b853b872a8b3a792b682b6b286b2958295ba85a285826595b865b8b5a8b58665a8658275a882a6a37697ba87baa9b8a6b853a8a285) = box12077_12_gram64_run32 :=
  run_from_eq row12077Orientation.signs 32 19 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295a285a194917297ba72a9a9b853b872a8b3a792b682b6b286b2958295ba85a285826595b865b8b5a8b58665a8658275a882a6a37697ba87baa9b8a6b853a8a285 box12077_12_gram64_run0_eq (box12077_12_gram64_run32_eq)

def box12077_12_gram64 : Tree 12 := .close 51 0xb3a7b385a38553929382321021a99385a19491a22130321021a9a19491a22130321021977295a285a194917297ba72a9a9b853b872a8b3a792b682b6b286b2958295ba85a285826595b865b8b5a8b58665a8658275a882a6a37697ba87baa9b8a6b853a8a285
private theorem box12077_12_gram64_checked : box12077_12_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram64_run (by decide +kernel)

private def box12077_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram63_right.bind (run row12077Orientation.signs 23 0x72a8a28592b682b6b286b295829592b6b586b286826595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8))).map Grid.toRows)
private def box12077_12_gram65_run0 : Option (Grid 12) := box12077_12_gram65_run0Rows.map Grid.ofRows
private theorem box12077_12_gram65_run0_eq : (box12077_12_gram63_right.bind (run row12077Orientation.signs 23 0x72a8a28592b682b6b286b295829592b6b586b286826595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8)) = box12077_12_gram65_run0 := by decide +kernel

private theorem box12077_12_gram65_run : box12077_12_gram63_right.bind (run row12077Orientation.signs 23 0x72a8a28592b682b6b286b295829592b6b586b286826595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8) = box12077_12_gram65_run0 :=
  box12077_12_gram65_run0_eq

private def box12077_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram65_run0 0 0 10 11 (-151714803539834) false).map Grid.toRows)
private def box12077_12_gram65_left : Option (Grid 12) := box12077_12_gram65_leftRows.map Grid.ofRows
private theorem box12077_12_gram65_left_eq : splitChild? row12077Orientation.signs box12077_12_gram65_run0 0 0 10 11 (-151714803539834) false = box12077_12_gram65_left := by decide +kernel

private def box12077_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram65_run0 0 0 10 11 (-151714803539834) true).map Grid.toRows)
private def box12077_12_gram65_right : Option (Grid 12) := box12077_12_gram65_rightRows.map Grid.ofRows
private theorem box12077_12_gram65_right_eq : splitChild? row12077Orientation.signs box12077_12_gram65_run0 0 0 10 11 (-151714803539834) true = box12077_12_gram65_right := by decide +kernel

private def box12077_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram65_left.bind (run row12077Orientation.signs 23 0xa1b991b8b1a791a781a7b1a491a4a1947194a1b791a7b1a4a1947194b173917297ba87ba74bab4a972a9a9b8b3a7))).map Grid.toRows)
private def box12077_12_gram66_run0 : Option (Grid 12) := box12077_12_gram66_run0Rows.map Grid.ofRows
private theorem box12077_12_gram66_run0_eq : (box12077_12_gram65_left.bind (run row12077Orientation.signs 23 0xa1b991b8b1a791a781a7b1a491a4a1947194a1b791a7b1a4a1947194b173917297ba87ba74bab4a972a9a9b8b3a7)) = box12077_12_gram66_run0 := by decide +kernel

private theorem box12077_12_gram66_run : box12077_12_gram65_left.bind (run row12077Orientation.signs 23 0xa1b991b8b1a791a781a7b1a491a4a1947194a1b791a7b1a4a1947194b173917297ba87ba74bab4a972a9a9b8b3a7) = box12077_12_gram66_run0 :=
  box12077_12_gram66_run0_eq

def box12077_12_gram66 : Tree 12 := .close 23 0xa1b991b8b1a791a781a7b1a491a4a1947194a1b791a7b1a4a1947194b173917297ba87ba74bab4a972a9a9b8b3a7
private theorem box12077_12_gram66_checked : box12077_12_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram66_run (by decide +kernel)

private def box12077_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram65_right.bind (run row12077Orientation.signs 32 0x51b951b8b1a781a751a75176b194a194719461749172613097ba75ba74ba64b9b4a9a9b8b5a875a863a872a8a38792b682b674a6b286a8b5b295829587baa6b895b865b8a2b876a8b5a8))).map Grid.toRows)
private def box12077_12_gram67_run0 : Option (Grid 12) := box12077_12_gram67_run0Rows.map Grid.ofRows
private theorem box12077_12_gram67_run0_eq : (box12077_12_gram65_right.bind (run row12077Orientation.signs 32 0x51b951b8b1a781a751a75176b194a194719461749172613097ba75ba74ba64b9b4a9a9b8b5a875a863a872a8a38792b682b674a6b286a8b5b295829587baa6b895b865b8a2b876a8b5a8)) = box12077_12_gram67_run0 := by decide +kernel

private def box12077_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram67_run0.bind (run row12077Orientation.signs 5 0x51b951b8b1a781a751a7))).map Grid.toRows)
private def box12077_12_gram67_run32 : Option (Grid 12) := box12077_12_gram67_run32Rows.map Grid.ofRows
private theorem box12077_12_gram67_run32_eq : (box12077_12_gram67_run0.bind (run row12077Orientation.signs 5 0x51b951b8b1a781a751a7)) = box12077_12_gram67_run32 := by decide +kernel

private theorem box12077_12_gram67_run : box12077_12_gram65_right.bind (run row12077Orientation.signs 37 0x51b951b8b1a781a751a75176b194a194719461749172613097ba75ba74ba64b9b4a9a9b8b5a875a863a872a8a38792b682b674a6b286a8b5b295829587baa6b895b865b8a2b876a8b5a8) = box12077_12_gram67_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x51b951b8b1a781a751a75176b194a194719461749172613097ba75ba74ba64b9b4a9a9b8b5a875a863a872a8a38792b682b674a6b286a8b5b295829587baa6b895b865b8a2b876a8b5a8 box12077_12_gram67_run0_eq (box12077_12_gram67_run32_eq)

def box12077_12_gram67 : Tree 12 := .close 37 0x51b951b8b1a781a751a75176b194a194719461749172613097ba75ba74ba64b9b4a9a9b8b5a875a863a872a8a38792b682b674a6b286a8b5b295829587baa6b895b865b8a2b876a8b5a8
private theorem box12077_12_gram67_checked : box12077_12_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram67_run (by decide +kernel)

def box12077_12_gram65 : Tree 12 := .split 23 0x72a8a28592b682b6b286b295829592b6b586b286826595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8 10 11 (-151714803539834) box12077_12_gram66 box12077_12_gram67
private theorem box12077_12_gram65_checked : box12077_12_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram65_run box12077_12_gram65_left_eq box12077_12_gram65_right_eq box12077_12_gram66_checked box12077_12_gram67_checked

def box12077_12_gram63 : Tree 12 := .split 0 0x0 8 10 (-92997719735622) box12077_12_gram64 box12077_12_gram65
private theorem box12077_12_gram63_checked : box12077_12_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram63_run box12077_12_gram63_left_eq box12077_12_gram63_right_eq box12077_12_gram64_checked box12077_12_gram65_checked

private def box12077_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram62_right.bind (run row12077Orientation.signs 2 0x87baa6b8))).map Grid.toRows)
private def box12077_12_gram68_run0 : Option (Grid 12) := box12077_12_gram68_run0Rows.map Grid.ofRows
private theorem box12077_12_gram68_run0_eq : (box12077_12_gram62_right.bind (run row12077Orientation.signs 2 0x87baa6b8)) = box12077_12_gram68_run0 := by decide +kernel

private theorem box12077_12_gram68_run : box12077_12_gram62_right.bind (run row12077Orientation.signs 2 0x87baa6b8) = box12077_12_gram68_run0 :=
  box12077_12_gram68_run0_eq

private def box12077_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram68_run0 0 0 8 10 (-92997719735622) false).map Grid.toRows)
private def box12077_12_gram68_left : Option (Grid 12) := box12077_12_gram68_leftRows.map Grid.ofRows
private theorem box12077_12_gram68_left_eq : splitChild? row12077Orientation.signs box12077_12_gram68_run0 0 0 8 10 (-92997719735622) false = box12077_12_gram68_left := by decide +kernel

private def box12077_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram68_run0 0 0 8 10 (-92997719735622) true).map Grid.toRows)
private def box12077_12_gram68_right : Option (Grid 12) := box12077_12_gram68_rightRows.map Grid.ofRows
private theorem box12077_12_gram68_right_eq : splitChild? row12077Orientation.signs box12077_12_gram68_run0 0 0 8 10 (-92997719735622) true = box12077_12_gram68_right := by decide +kernel

private def box12077_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram68_left.bind (run row12077Orientation.signs 8 0xb8a6ba86a6856582a6b882a6a685a285))).map Grid.toRows)
private def box12077_12_gram69_run0 : Option (Grid 12) := box12077_12_gram69_run0Rows.map Grid.ofRows
private theorem box12077_12_gram69_run0_eq : (box12077_12_gram68_left.bind (run row12077Orientation.signs 8 0xb8a6ba86a6856582a6b882a6a685a285)) = box12077_12_gram69_run0 := by decide +kernel

private theorem box12077_12_gram69_run : box12077_12_gram68_left.bind (run row12077Orientation.signs 8 0xb8a6ba86a6856582a6b882a6a685a285) = box12077_12_gram69_run0 :=
  box12077_12_gram69_run0_eq

def box12077_12_gram69 : Tree 12 := .close 8 0xb8a6ba86a6856582a6b882a6a685a285
private theorem box12077_12_gram69_checked : box12077_12_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram69_run (by decide +kernel)

private def box12077_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram68_right.bind (run row12077Orientation.signs 11 0xb8a5b5a8b5a7a8b6ba86a6856582a6b875a882a6a286))).map Grid.toRows)
private def box12077_12_gram70_run0 : Option (Grid 12) := box12077_12_gram70_run0Rows.map Grid.ofRows
private theorem box12077_12_gram70_run0_eq : (box12077_12_gram68_right.bind (run row12077Orientation.signs 11 0xb8a5b5a8b5a7a8b6ba86a6856582a6b875a882a6a286)) = box12077_12_gram70_run0 := by decide +kernel

private theorem box12077_12_gram70_run : box12077_12_gram68_right.bind (run row12077Orientation.signs 11 0xb8a5b5a8b5a7a8b6ba86a6856582a6b875a882a6a286) = box12077_12_gram70_run0 :=
  box12077_12_gram70_run0_eq

def box12077_12_gram70 : Tree 12 := .close 11 0xb8a5b5a8b5a7a8b6ba86a6856582a6b875a882a6a286
private theorem box12077_12_gram70_checked : box12077_12_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram70_run (by decide +kernel)

def box12077_12_gram68 : Tree 12 := .split 2 0x87baa6b8 8 10 (-92997719735622) box12077_12_gram69 box12077_12_gram70
private theorem box12077_12_gram68_checked : box12077_12_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram68_run box12077_12_gram68_left_eq box12077_12_gram68_right_eq box12077_12_gram69_checked box12077_12_gram70_checked

def box12077_12_gram62 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-140339654262072) box12077_12_gram63 box12077_12_gram68
private theorem box12077_12_gram62_checked : box12077_12_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram62_run box12077_12_gram62_left_eq box12077_12_gram62_right_eq box12077_12_gram63_checked box12077_12_gram68_checked

private def box12077_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram61_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a085a083))).map Grid.toRows)
private def box12077_12_gram71_run0 : Option (Grid 12) := box12077_12_gram71_run0Rows.map Grid.ofRows
private theorem box12077_12_gram71_run0_eq : (box12077_12_gram61_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a085a083)) = box12077_12_gram71_run0 := by decide +kernel

private theorem box12077_12_gram71_run : box12077_12_gram61_right.bind (run row12077Orientation.signs 4 0xa6b9a9b8a085a083) = box12077_12_gram71_run0 :=
  box12077_12_gram71_run0_eq

private def box12077_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram71_run0 0 0 10 11 (-140339654262072) false).map Grid.toRows)
private def box12077_12_gram71_left : Option (Grid 12) := box12077_12_gram71_leftRows.map Grid.ofRows
private theorem box12077_12_gram71_left_eq : splitChild? row12077Orientation.signs box12077_12_gram71_run0 0 0 10 11 (-140339654262072) false = box12077_12_gram71_left := by decide +kernel

private def box12077_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram71_run0 0 0 10 11 (-140339654262072) true).map Grid.toRows)
private def box12077_12_gram71_right : Option (Grid 12) := box12077_12_gram71_rightRows.map Grid.ofRows
private theorem box12077_12_gram71_right_eq : splitChild? row12077Orientation.signs box12077_12_gram71_run0 0 0 10 11 (-140339654262072) true = box12077_12_gram71_right := by decide +kernel

private def box12077_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram71_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_12_gram72_run0 : Option (Grid 12) := box12077_12_gram72_run0Rows.map Grid.ofRows
private theorem box12077_12_gram72_run0_eq : (box12077_12_gram71_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_12_gram72_run0 := by decide +kernel

private theorem box12077_12_gram72_run : box12077_12_gram71_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_12_gram72_run0 :=
  box12077_12_gram72_run0_eq

private def box12077_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram72_run0 0 0 8 10 (-48724680901513) false).map Grid.toRows)
private def box12077_12_gram72_left : Option (Grid 12) := box12077_12_gram72_leftRows.map Grid.ofRows
private theorem box12077_12_gram72_left_eq : splitChild? row12077Orientation.signs box12077_12_gram72_run0 0 0 8 10 (-48724680901513) false = box12077_12_gram72_left := by decide +kernel

private def box12077_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram72_run0 0 0 8 10 (-48724680901513) true).map Grid.toRows)
private def box12077_12_gram72_right : Option (Grid 12) := box12077_12_gram72_rightRows.map Grid.ofRows
private theorem box12077_12_gram72_right_eq : splitChild? row12077Orientation.signs box12077_12_gram72_run0 0 0 8 10 (-48724680901513) true = box12077_12_gram72_right := by decide +kernel

private def box12077_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram72_left.bind (run row12077Orientation.signs 32 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b742b643a6b3a863a8a3b7b3a8a3b74297b286a376b29582957295826565b995b876a8b5a875a8b3a863a8b5a7a387a37697ba87ba74bab4a9a9b8a6b876a875a8))).map Grid.toRows)
private def box12077_12_gram73_run0 : Option (Grid 12) := box12077_12_gram73_run0Rows.map Grid.ofRows
private theorem box12077_12_gram73_run0_eq : (box12077_12_gram72_left.bind (run row12077Orientation.signs 32 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b742b643a6b3a863a8a3b7b3a8a3b74297b286a376b29582957295826565b995b876a8b5a875a8b3a863a8b5a7a387a37697ba87ba74bab4a9a9b8a6b876a875a8)) = box12077_12_gram73_run0 := by decide +kernel

private def box12077_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram73_run0.bind (run row12077Orientation.signs 16 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b7))).map Grid.toRows)
private def box12077_12_gram73_run32 : Option (Grid 12) := box12077_12_gram73_run32Rows.map Grid.ofRows
private theorem box12077_12_gram73_run32_eq : (box12077_12_gram73_run0.bind (run row12077Orientation.signs 16 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b7)) = box12077_12_gram73_run32 := by decide +kernel

private theorem box12077_12_gram73_run : box12077_12_gram72_left.bind (run row12077Orientation.signs 48 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b742b643a6b3a863a8a3b7b3a8a3b74297b286a376b29582957295826565b995b876a8b5a875a8b3a863a8b5a7a387a37697ba87ba74bab4a9a9b8a6b876a875a8) = box12077_12_gram73_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b742b643a6b3a863a8a3b7b3a8a3b74297b286a376b29582957295826565b995b876a8b5a875a8b3a863a8b5a7a387a37697ba87ba74bab4a9a9b8a6b876a875a8 box12077_12_gram73_run0_eq (box12077_12_gram73_run32_eq)

def box12077_12_gram73 : Tree 12 := .close 48 0x40636043603240313260432063a860a8a3b7a0b743a6a37670644031b3a8a3b742b643a6b3a863a8a3b7b3a8a3b74297b286a376b29582957295826565b995b876a8b5a875a8b3a863a8b5a7a387a37697ba87ba74bab4a9a9b8a6b876a875a8
private theorem box12077_12_gram73_checked : box12077_12_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram73_run (by decide +kernel)

private def box12077_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram72_right.bind (run row12077Orientation.signs 21 0x304143a640a6a083a0636032326063a860a8a3b7a376a083b3a863a8a38787a6a37687baa6b876a8a085))).map Grid.toRows)
private def box12077_12_gram74_run0 : Option (Grid 12) := box12077_12_gram74_run0Rows.map Grid.ofRows
private theorem box12077_12_gram74_run0_eq : (box12077_12_gram72_right.bind (run row12077Orientation.signs 21 0x304143a640a6a083a0636032326063a860a8a3b7a376a083b3a863a8a38787a6a37687baa6b876a8a085)) = box12077_12_gram74_run0 := by decide +kernel

private theorem box12077_12_gram74_run : box12077_12_gram72_right.bind (run row12077Orientation.signs 21 0x304143a640a6a083a0636032326063a860a8a3b7a376a083b3a863a8a38787a6a37687baa6b876a8a085) = box12077_12_gram74_run0 :=
  box12077_12_gram74_run0_eq

def box12077_12_gram74 : Tree 12 := .close 21 0x304143a640a6a083a0636032326063a860a8a3b7a376a083b3a863a8a38787a6a37687baa6b876a8a085
private theorem box12077_12_gram74_checked : box12077_12_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram74_run (by decide +kernel)

def box12077_12_gram72 : Tree 12 := .split 1 0x87ba 8 10 (-48724680901513) box12077_12_gram73 box12077_12_gram74
private theorem box12077_12_gram72_checked : box12077_12_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram72_run box12077_12_gram72_left_eq box12077_12_gram72_right_eq box12077_12_gram73_checked box12077_12_gram74_checked

private def box12077_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram71_right.bind (run row12077Orientation.signs 10 0xb58665b865b9b5a775a8a37687baa6b8a0b8b0a8))).map Grid.toRows)
private def box12077_12_gram75_run0 : Option (Grid 12) := box12077_12_gram75_run0Rows.map Grid.ofRows
private theorem box12077_12_gram75_run0_eq : (box12077_12_gram71_right.bind (run row12077Orientation.signs 10 0xb58665b865b9b5a775a8a37687baa6b8a0b8b0a8)) = box12077_12_gram75_run0 := by decide +kernel

private theorem box12077_12_gram75_run : box12077_12_gram71_right.bind (run row12077Orientation.signs 10 0xb58665b865b9b5a775a8a37687baa6b8a0b8b0a8) = box12077_12_gram75_run0 :=
  box12077_12_gram75_run0_eq

private def box12077_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram75_run0 0 0 8 10 (-48724680901513) false).map Grid.toRows)
private def box12077_12_gram75_left : Option (Grid 12) := box12077_12_gram75_leftRows.map Grid.ofRows
private theorem box12077_12_gram75_left_eq : splitChild? row12077Orientation.signs box12077_12_gram75_run0 0 0 8 10 (-48724680901513) false = box12077_12_gram75_left := by decide +kernel

private def box12077_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram75_run0 0 0 8 10 (-48724680901513) true).map Grid.toRows)
private def box12077_12_gram75_right : Option (Grid 12) := box12077_12_gram75_rightRows.map Grid.ofRows
private theorem box12077_12_gram75_right_eq : splitChild? row12077Orientation.signs box12077_12_gram75_run0 0 0 8 10 (-48724680901513) true = box12077_12_gram75_right := by decide +kernel

private def box12077_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram75_left.bind (run row12077Orientation.signs 32 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5b295b085726350626032326075baa2b875a8b3a863a860a8b3a7a38792b682b684a6b286a376b2958295826597ba87bab4a9a9b8a6b895b865b8b5a8a685a083))).map Grid.toRows)
private def box12077_12_gram76_run0 : Option (Grid 12) := box12077_12_gram76_run0Rows.map Grid.ofRows
private theorem box12077_12_gram76_run0_eq : (box12077_12_gram75_left.bind (run row12077Orientation.signs 32 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5b295b085726350626032326075baa2b875a8b3a863a860a8b3a7a38792b682b684a6b286a376b2958295826597ba87bab4a9a9b8a6b895b865b8b5a8a685a083)) = box12077_12_gram76_run0 := by decide +kernel

private def box12077_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram76_run0.bind (run row12077Orientation.signs 27 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5))).map Grid.toRows)
private def box12077_12_gram76_run32 : Option (Grid 12) := box12077_12_gram76_run32Rows.map Grid.ofRows
private theorem box12077_12_gram76_run32_eq : (box12077_12_gram76_run0.bind (run row12077Orientation.signs 27 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5)) = box12077_12_gram76_run32 := by decide +kernel

private theorem box12077_12_gram76_run : box12077_12_gram75_left.bind (run row12077Orientation.signs 59 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5b295b085726350626032326075baa2b875a8b3a863a860a8b3a7a38792b682b684a6b286a376b2958295826597ba87bab4a9a9b8a6b895b865b8b5a8a685a083) = box12077_12_gram76_run32 :=
  run_from_eq row12077Orientation.signs 32 27 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5b295b085726350626032326075baa2b875a8b3a863a860a8b3a7a38792b682b684a6b286a376b2958295826597ba87bab4a9a9b8a6b895b865b8b5a8a685a083 box12077_12_gram76_run0_eq (box12077_12_gram76_run32_eq)

def box12077_12_gram76 : Tree 12 := .close 59 0xa084a064604384b140a14381a0418431a031403181baa1b8b1a8a3b7b1a743a6b1a4a194a0639172b1302130b3a863a8a3b792b672a5b295b085726350626032326075baa2b875a8b3a863a860a8b3a7a38792b682b684a6b286a376b2958295826597ba87bab4a9a9b8a6b895b865b8b5a8a685a083
private theorem box12077_12_gram76_checked : box12077_12_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram76_run (by decide +kernel)

private def box12077_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram75_right.bind (run row12077Orientation.signs 26 0xb1a8b1a781a6a19491323260b1306130213093b8b3a863a8b0a860a8a3b7a0833260b3a860a8a3b7a376a9b8a6b8b3a8a387a083))).map Grid.toRows)
private def box12077_12_gram77_run0 : Option (Grid 12) := box12077_12_gram77_run0Rows.map Grid.ofRows
private theorem box12077_12_gram77_run0_eq : (box12077_12_gram75_right.bind (run row12077Orientation.signs 26 0xb1a8b1a781a6a19491323260b1306130213093b8b3a863a8b0a860a8a3b7a0833260b3a860a8a3b7a376a9b8a6b8b3a8a387a083)) = box12077_12_gram77_run0 := by decide +kernel

private theorem box12077_12_gram77_run : box12077_12_gram75_right.bind (run row12077Orientation.signs 26 0xb1a8b1a781a6a19491323260b1306130213093b8b3a863a8b0a860a8a3b7a0833260b3a860a8a3b7a376a9b8a6b8b3a8a387a083) = box12077_12_gram77_run0 :=
  box12077_12_gram77_run0_eq

def box12077_12_gram77 : Tree 12 := .close 26 0xb1a8b1a781a6a19491323260b1306130213093b8b3a863a8b0a860a8a3b7a0833260b3a860a8a3b7a376a9b8a6b8b3a8a387a083
private theorem box12077_12_gram77_checked : box12077_12_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram77_run (by decide +kernel)

def box12077_12_gram75 : Tree 12 := .split 10 0xb58665b865b9b5a775a8a37687baa6b8a0b8b0a8 8 10 (-48724680901513) box12077_12_gram76 box12077_12_gram77
private theorem box12077_12_gram75_checked : box12077_12_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram75_run box12077_12_gram75_left_eq box12077_12_gram75_right_eq box12077_12_gram76_checked box12077_12_gram77_checked

def box12077_12_gram71 : Tree 12 := .split 4 0xa6b9a9b8a085a083 10 11 (-140339654262072) box12077_12_gram72 box12077_12_gram75
private theorem box12077_12_gram71_checked : box12077_12_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram71_run box12077_12_gram71_left_eq box12077_12_gram71_right_eq box12077_12_gram72_checked box12077_12_gram75_checked

def box12077_12_gram61 : Tree 12 := .split 0 0x0 8 10 (-70861200318567) box12077_12_gram62 box12077_12_gram71
theorem box12077_12_gram61_checked : box12077_12_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram61_run box12077_12_gram61_left_eq box12077_12_gram61_right_eq box12077_12_gram62_checked box12077_12_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
