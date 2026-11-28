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
private theorem box12077_13_gram65_run : box12077_13_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram19_right

private def box12077_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram19_right 0 0 8 10 (-71446237879839) false).map Grid.toRows)
private def box12077_13_gram65_left : Option (Grid 12) := box12077_13_gram65_leftRows.map Grid.ofRows
private theorem box12077_13_gram65_left_eq : splitChild? row12077Orientation.signs box12077_13_gram19_right 0 0 8 10 (-71446237879839) false = box12077_13_gram65_left := by decide +kernel

private def box12077_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram19_right 0 0 8 10 (-71446237879839) true).map Grid.toRows)
private def box12077_13_gram65_right : Option (Grid 12) := box12077_13_gram65_rightRows.map Grid.ofRows
private theorem box12077_13_gram65_right_eq : splitChild? row12077Orientation.signs box12077_13_gram19_right 0 0 8 10 (-71446237879839) true = box12077_13_gram65_right := by decide +kernel

private def box12077_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram65_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_13_gram66_run0 : Option (Grid 12) := box12077_13_gram66_run0Rows.map Grid.ofRows
private theorem box12077_13_gram66_run0_eq : (box12077_13_gram65_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_13_gram66_run0 := by decide +kernel

private theorem box12077_13_gram66_run : box12077_13_gram65_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_13_gram66_run0 :=
  box12077_13_gram66_run0_eq

private def box12077_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram66_run0 0 0 10 11 (-140980850685607) false).map Grid.toRows)
private def box12077_13_gram66_left : Option (Grid 12) := box12077_13_gram66_leftRows.map Grid.ofRows
private theorem box12077_13_gram66_left_eq : splitChild? row12077Orientation.signs box12077_13_gram66_run0 0 0 10 11 (-140980850685607) false = box12077_13_gram66_left := by decide +kernel

private def box12077_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram66_run0 0 0 10 11 (-140980850685607) true).map Grid.toRows)
private def box12077_13_gram66_right : Option (Grid 12) := box12077_13_gram66_rightRows.map Grid.ofRows
private theorem box12077_13_gram66_right_eq : splitChild? row12077Orientation.signs box12077_13_gram66_run0 0 0 10 11 (-140980850685607) true = box12077_13_gram66_right := by decide +kernel

private theorem box12077_13_gram67_run : box12077_13_gram66_left.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram66_left :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram66_left

private def box12077_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram66_left 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box12077_13_gram67_left : Option (Grid 12) := box12077_13_gram67_leftRows.map Grid.ofRows
private theorem box12077_13_gram67_left_eq : splitChild? row12077Orientation.signs box12077_13_gram66_left 0 0 8 10 (-93328210768595) false = box12077_13_gram67_left := by decide +kernel

private def box12077_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram66_left 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box12077_13_gram67_right : Option (Grid 12) := box12077_13_gram67_rightRows.map Grid.ofRows
private theorem box12077_13_gram67_right_eq : splitChild? row12077Orientation.signs box12077_13_gram66_left 0 0 8 10 (-93328210768595) true = box12077_13_gram67_right := by decide +kernel

private def box12077_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram67_left.bind (run row12077Orientation.signs 32 0x21a9a19491a22130321021a9a19491a221a9a19491a2a19491a2a19491a2a285a194917272a972a892b682b6b295a28592b682b6b286b295829595b8b5a8b56265a8658274a682a697ba87baa9b8a6b8a285))).map Grid.toRows)
private def box12077_13_gram68_run0 : Option (Grid 12) := box12077_13_gram68_run0Rows.map Grid.ofRows
private theorem box12077_13_gram68_run0_eq : (box12077_13_gram67_left.bind (run row12077Orientation.signs 32 0x21a9a19491a22130321021a9a19491a221a9a19491a2a19491a2a19491a2a285a194917272a972a892b682b6b295a28592b682b6b286b295829595b8b5a8b56265a8658274a682a697ba87baa9b8a6b8a285)) = box12077_13_gram68_run0 := by decide +kernel

private def box12077_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram68_run0.bind (run row12077Orientation.signs 9 0x21a9a19491a22130321021a9a19491a221a9))).map Grid.toRows)
private def box12077_13_gram68_run32 : Option (Grid 12) := box12077_13_gram68_run32Rows.map Grid.ofRows
private theorem box12077_13_gram68_run32_eq : (box12077_13_gram68_run0.bind (run row12077Orientation.signs 9 0x21a9a19491a22130321021a9a19491a221a9)) = box12077_13_gram68_run32 := by decide +kernel

private theorem box12077_13_gram68_run : box12077_13_gram67_left.bind (run row12077Orientation.signs 41 0x21a9a19491a22130321021a9a19491a221a9a19491a2a19491a2a19491a2a285a194917272a972a892b682b6b295a28592b682b6b286b295829595b8b5a8b56265a8658274a682a697ba87baa9b8a6b8a285) = box12077_13_gram68_run32 :=
  run_from_eq row12077Orientation.signs 32 9 0x21a9a19491a22130321021a9a19491a221a9a19491a2a19491a2a19491a2a285a194917272a972a892b682b6b295a28592b682b6b286b295829595b8b5a8b56265a8658274a682a697ba87baa9b8a6b8a285 box12077_13_gram68_run0_eq (box12077_13_gram68_run32_eq)

private def box12077_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram68_run32 0 0 10 11 (-152310706543935) false).map Grid.toRows)
private def box12077_13_gram68_left : Option (Grid 12) := box12077_13_gram68_leftRows.map Grid.ofRows
private theorem box12077_13_gram68_left_eq : splitChild? row12077Orientation.signs box12077_13_gram68_run32 0 0 10 11 (-152310706543935) false = box12077_13_gram68_left := by decide +kernel

private def box12077_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram68_run32 0 0 10 11 (-152310706543935) true).map Grid.toRows)
private def box12077_13_gram68_right : Option (Grid 12) := box12077_13_gram68_rightRows.map Grid.ofRows
private theorem box12077_13_gram68_right_eq : splitChild? row12077Orientation.signs box12077_13_gram68_run32 0 0 10 11 (-152310706543935) true = box12077_13_gram68_right := by decide +kernel

private def box12077_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram68_left.bind (run row12077Orientation.signs 32 0x51a7a1949174758351838173875353929382321091ba81ba75a921a975a853a8a1b7b1a791a7a387b194a194719491a22130321097ba87ba74bab4a921a9a9b8a19491a221303210))).map Grid.toRows)
private def box12077_13_gram69_run0 : Option (Grid 12) := box12077_13_gram69_run0Rows.map Grid.ofRows
private theorem box12077_13_gram69_run0_eq : (box12077_13_gram68_left.bind (run row12077Orientation.signs 32 0x51a7a1949174758351838173875353929382321091ba81ba75a921a975a853a8a1b7b1a791a7a387b194a194719491a22130321097ba87ba74bab4a921a9a9b8a19491a221303210)) = box12077_13_gram69_run0 := by decide +kernel

private def box12077_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram69_run0.bind (run row12077Orientation.signs 4 0x51a7a19491747583))).map Grid.toRows)
private def box12077_13_gram69_run32 : Option (Grid 12) := box12077_13_gram69_run32Rows.map Grid.ofRows
private theorem box12077_13_gram69_run32_eq : (box12077_13_gram69_run0.bind (run row12077Orientation.signs 4 0x51a7a19491747583)) = box12077_13_gram69_run32 := by decide +kernel

private theorem box12077_13_gram69_run : box12077_13_gram68_left.bind (run row12077Orientation.signs 36 0x51a7a1949174758351838173875353929382321091ba81ba75a921a975a853a8a1b7b1a791a7a387b194a194719491a22130321097ba87ba74bab4a921a9a9b8a19491a221303210) = box12077_13_gram69_run32 :=
  run_from_eq row12077Orientation.signs 32 4 0x51a7a1949174758351838173875353929382321091ba81ba75a921a975a853a8a1b7b1a791a7a387b194a194719491a22130321097ba87ba74bab4a921a9a9b8a19491a221303210 box12077_13_gram69_run0_eq (box12077_13_gram69_run32_eq)

def box12077_13_gram69 : Tree 12 := .close 36 0x51a7a1949174758351838173875353929382321091ba81ba75a921a975a853a8a1b7b1a791a7a387b194a194719491a22130321097ba87ba74bab4a921a9a9b8a19491a221303210
private theorem box12077_13_gram69_checked : box12077_13_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram69_run (by decide +kernel)

private def box12077_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram68_right.bind (run row12077Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12077_13_gram70_run0 : Option (Grid 12) := box12077_13_gram70_run0Rows.map Grid.ofRows
private theorem box12077_13_gram70_run0_eq : (box12077_13_gram68_right.bind (run row12077Orientation.signs 1 0xb8a5)) = box12077_13_gram70_run0 := by decide +kernel

private theorem box12077_13_gram70_run : box12077_13_gram68_right.bind (run row12077Orientation.signs 1 0xb8a5) = box12077_13_gram70_run0 :=
  box12077_13_gram70_run0_eq

def box12077_13_gram70 : Tree 12 := .close 1 0xb8a5
private theorem box12077_13_gram70_checked : box12077_13_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram70_run (by decide +kernel)

def box12077_13_gram68 : Tree 12 := .split 41 0x21a9a19491a22130321021a9a19491a221a9a19491a2a19491a2a19491a2a285a194917272a972a892b682b6b295a28592b682b6b286b295829595b8b5a8b56265a8658274a682a697ba87baa9b8a6b8a285 10 11 (-152310706543935) box12077_13_gram69 box12077_13_gram70
private theorem box12077_13_gram68_checked : box12077_13_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram68_run box12077_13_gram68_left_eq box12077_13_gram68_right_eq box12077_13_gram69_checked box12077_13_gram70_checked

private def box12077_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram67_right.bind (run row12077Orientation.signs 14 0x92b6b286b295829595b8b5a8b5a782a675a874a6a286a37687baa6b8))).map Grid.toRows)
private def box12077_13_gram71_run0 : Option (Grid 12) := box12077_13_gram71_run0Rows.map Grid.ofRows
private theorem box12077_13_gram71_run0_eq : (box12077_13_gram67_right.bind (run row12077Orientation.signs 14 0x92b6b286b295829595b8b5a8b5a782a675a874a6a286a37687baa6b8)) = box12077_13_gram71_run0 := by decide +kernel

private theorem box12077_13_gram71_run : box12077_13_gram67_right.bind (run row12077Orientation.signs 14 0x92b6b286b295829595b8b5a8b5a782a675a874a6a286a37687baa6b8) = box12077_13_gram71_run0 :=
  box12077_13_gram71_run0_eq

private def box12077_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram71_run0 0 0 10 11 (-152310706543935) false).map Grid.toRows)
private def box12077_13_gram71_left : Option (Grid 12) := box12077_13_gram71_leftRows.map Grid.ofRows
private theorem box12077_13_gram71_left_eq : splitChild? row12077Orientation.signs box12077_13_gram71_run0 0 0 10 11 (-152310706543935) false = box12077_13_gram71_left := by decide +kernel

private def box12077_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram71_run0 0 0 10 11 (-152310706543935) true).map Grid.toRows)
private def box12077_13_gram71_right : Option (Grid 12) := box12077_13_gram71_rightRows.map Grid.ofRows
private theorem box12077_13_gram71_right_eq : splitChild? row12077Orientation.signs box12077_13_gram71_run0 0 0 10 11 (-152310706543935) true = box12077_13_gram71_right := by decide +kernel

private def box12077_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram71_left.bind (run row12077Orientation.signs 17 0xba97974191bab1a7b1a4a19471949172729575a8b17397ba87ba74bab4a9a9b8b3a7))).map Grid.toRows)
private def box12077_13_gram72_run0 : Option (Grid 12) := box12077_13_gram72_run0Rows.map Grid.ofRows
private theorem box12077_13_gram72_run0_eq : (box12077_13_gram71_left.bind (run row12077Orientation.signs 17 0xba97974191bab1a7b1a4a19471949172729575a8b17397ba87ba74bab4a9a9b8b3a7)) = box12077_13_gram72_run0 := by decide +kernel

private theorem box12077_13_gram72_run : box12077_13_gram71_left.bind (run row12077Orientation.signs 17 0xba97974191bab1a7b1a4a19471949172729575a8b17397ba87ba74bab4a9a9b8b3a7) = box12077_13_gram72_run0 :=
  box12077_13_gram72_run0_eq

def box12077_13_gram72 : Tree 12 := .close 17 0xba97974191bab1a7b1a4a19471949172729575a8b17397ba87ba74bab4a9a9b8b3a7
private theorem box12077_13_gram72_checked : box12077_13_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram72_run (by decide +kernel)

private def box12077_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram71_right.bind (run row12077Orientation.signs 32 0x91a49174a18391ba81baa3b7b1a7b1a4a1947194b1739172b3a872a8b3a7a38792b682b674a6a376b295729597ba87ba75ba74bab4a9a9b8a6b895b8a2b8b5a8))).map Grid.toRows)
private def box12077_13_gram73_run0 : Option (Grid 12) := box12077_13_gram73_run0Rows.map Grid.ofRows
private theorem box12077_13_gram73_run0_eq : (box12077_13_gram71_right.bind (run row12077Orientation.signs 32 0x91a49174a18391ba81baa3b7b1a7b1a4a1947194b1739172b3a872a8b3a7a38792b682b674a6a376b295729597ba87ba75ba74bab4a9a9b8a6b895b8a2b8b5a8)) = box12077_13_gram73_run0 := by decide +kernel

private theorem box12077_13_gram73_run : box12077_13_gram71_right.bind (run row12077Orientation.signs 32 0x91a49174a18391ba81baa3b7b1a7b1a4a1947194b1739172b3a872a8b3a7a38792b682b674a6a376b295729597ba87ba75ba74bab4a9a9b8a6b895b8a2b8b5a8) = box12077_13_gram73_run0 :=
  box12077_13_gram73_run0_eq

def box12077_13_gram73 : Tree 12 := .close 32 0x91a49174a18391ba81baa3b7b1a7b1a4a1947194b1739172b3a872a8b3a7a38792b682b674a6a376b295729597ba87ba75ba74bab4a9a9b8a6b895b8a2b8b5a8
private theorem box12077_13_gram73_checked : box12077_13_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram73_run (by decide +kernel)

def box12077_13_gram71 : Tree 12 := .split 14 0x92b6b286b295829595b8b5a8b5a782a675a874a6a286a37687baa6b8 10 11 (-152310706543935) box12077_13_gram72 box12077_13_gram73
private theorem box12077_13_gram71_checked : box12077_13_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram71_run box12077_13_gram71_left_eq box12077_13_gram71_right_eq box12077_13_gram72_checked box12077_13_gram73_checked

def box12077_13_gram67 : Tree 12 := .split 0 0x0 8 10 (-93328210768595) box12077_13_gram68 box12077_13_gram71
private theorem box12077_13_gram67_checked : box12077_13_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram67_run box12077_13_gram67_left_eq box12077_13_gram67_right_eq box12077_13_gram68_checked box12077_13_gram71_checked

private def box12077_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram66_right.bind (run row12077Orientation.signs 1 0xa6b8))).map Grid.toRows)
private def box12077_13_gram74_run0 : Option (Grid 12) := box12077_13_gram74_run0Rows.map Grid.ofRows
private theorem box12077_13_gram74_run0_eq : (box12077_13_gram66_right.bind (run row12077Orientation.signs 1 0xa6b8)) = box12077_13_gram74_run0 := by decide +kernel

private theorem box12077_13_gram74_run : box12077_13_gram66_right.bind (run row12077Orientation.signs 1 0xa6b8) = box12077_13_gram74_run0 :=
  box12077_13_gram74_run0_eq

private def box12077_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram74_run0 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box12077_13_gram74_left : Option (Grid 12) := box12077_13_gram74_leftRows.map Grid.ofRows
private theorem box12077_13_gram74_left_eq : splitChild? row12077Orientation.signs box12077_13_gram74_run0 0 0 8 10 (-93328210768595) false = box12077_13_gram74_left := by decide +kernel

private def box12077_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram74_run0 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box12077_13_gram74_right : Option (Grid 12) := box12077_13_gram74_rightRows.map Grid.ofRows
private theorem box12077_13_gram74_right_eq : splitChild? row12077Orientation.signs box12077_13_gram74_run0 0 0 8 10 (-93328210768595) true = box12077_13_gram74_right := by decide +kernel

private def box12077_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram74_left.bind (run row12077Orientation.signs 7 0xb8a6ba86a6856582a6b882a6a285))).map Grid.toRows)
private def box12077_13_gram75_run0 : Option (Grid 12) := box12077_13_gram75_run0Rows.map Grid.ofRows
private theorem box12077_13_gram75_run0_eq : (box12077_13_gram74_left.bind (run row12077Orientation.signs 7 0xb8a6ba86a6856582a6b882a6a285)) = box12077_13_gram75_run0 := by decide +kernel

private theorem box12077_13_gram75_run : box12077_13_gram74_left.bind (run row12077Orientation.signs 7 0xb8a6ba86a6856582a6b882a6a285) = box12077_13_gram75_run0 :=
  box12077_13_gram75_run0_eq

def box12077_13_gram75 : Tree 12 := .close 7 0xb8a6ba86a6856582a6b882a6a285
private theorem box12077_13_gram75_checked : box12077_13_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram75_run (by decide +kernel)

private def box12077_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram74_right.bind (run row12077Orientation.signs 7 0xb8a5b58665a8a685658282a6a685))).map Grid.toRows)
private def box12077_13_gram76_run0 : Option (Grid 12) := box12077_13_gram76_run0Rows.map Grid.ofRows
private theorem box12077_13_gram76_run0_eq : (box12077_13_gram74_right.bind (run row12077Orientation.signs 7 0xb8a5b58665a8a685658282a6a685)) = box12077_13_gram76_run0 := by decide +kernel

private theorem box12077_13_gram76_run : box12077_13_gram74_right.bind (run row12077Orientation.signs 7 0xb8a5b58665a8a685658282a6a685) = box12077_13_gram76_run0 :=
  box12077_13_gram76_run0_eq

def box12077_13_gram76 : Tree 12 := .close 7 0xb8a5b58665a8a685658282a6a685
private theorem box12077_13_gram76_checked : box12077_13_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram76_run (by decide +kernel)

def box12077_13_gram74 : Tree 12 := .split 1 0xa6b8 8 10 (-93328210768595) box12077_13_gram75 box12077_13_gram76
private theorem box12077_13_gram74_checked : box12077_13_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram74_run box12077_13_gram74_left_eq box12077_13_gram74_right_eq box12077_13_gram75_checked box12077_13_gram76_checked

def box12077_13_gram66 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-140980850685607) box12077_13_gram67 box12077_13_gram74
private theorem box12077_13_gram66_checked : box12077_13_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram66_run box12077_13_gram66_left_eq box12077_13_gram66_right_eq box12077_13_gram67_checked box12077_13_gram74_checked

private def box12077_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram65_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_13_gram77_run0 : Option (Grid 12) := box12077_13_gram77_run0Rows.map Grid.ofRows
private theorem box12077_13_gram77_run0_eq : (box12077_13_gram65_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_13_gram77_run0 := by decide +kernel

private theorem box12077_13_gram77_run : box12077_13_gram65_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_13_gram77_run0 :=
  box12077_13_gram77_run0_eq

private def box12077_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram77_run0 0 0 10 11 (-140980850685607) false).map Grid.toRows)
private def box12077_13_gram77_left : Option (Grid 12) := box12077_13_gram77_leftRows.map Grid.ofRows
private theorem box12077_13_gram77_left_eq : splitChild? row12077Orientation.signs box12077_13_gram77_run0 0 0 10 11 (-140980850685607) false = box12077_13_gram77_left := by decide +kernel

private def box12077_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram77_run0 0 0 10 11 (-140980850685607) true).map Grid.toRows)
private def box12077_13_gram77_right : Option (Grid 12) := box12077_13_gram77_rightRows.map Grid.ofRows
private theorem box12077_13_gram77_right_eq : splitChild? row12077Orientation.signs box12077_13_gram77_run0 0 0 10 11 (-140980850685607) true = box12077_13_gram77_right := by decide +kernel

private def box12077_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram77_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_13_gram78_run0 : Option (Grid 12) := box12077_13_gram78_run0Rows.map Grid.ofRows
private theorem box12077_13_gram78_run0_eq : (box12077_13_gram77_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_13_gram78_run0 := by decide +kernel

private theorem box12077_13_gram78_run : box12077_13_gram77_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_13_gram78_run0 :=
  box12077_13_gram78_run0_eq

private def box12077_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram78_run0 0 0 8 10 (-49564264991084) false).map Grid.toRows)
private def box12077_13_gram78_left : Option (Grid 12) := box12077_13_gram78_leftRows.map Grid.ofRows
private theorem box12077_13_gram78_left_eq : splitChild? row12077Orientation.signs box12077_13_gram78_run0 0 0 8 10 (-49564264991084) false = box12077_13_gram78_left := by decide +kernel

private def box12077_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram78_run0 0 0 8 10 (-49564264991084) true).map Grid.toRows)
private def box12077_13_gram78_right : Option (Grid 12) := box12077_13_gram78_rightRows.map Grid.ofRows
private theorem box12077_13_gram78_right_eq : splitChild? row12077Orientation.signs box12077_13_gram78_run0 0 0 8 10 (-49564264991084) true = box12077_13_gram78_right := by decide +kernel

private def box12077_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram78_left.bind (run row12077Orientation.signs 32 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a38782b687a674a6a376b2958295826574ba65b995b876a8b5a863a8b5a7a387b4a697ba87bab4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_13_gram79_run0 : Option (Grid 12) := box12077_13_gram79_run0Rows.map Grid.ofRows
private theorem box12077_13_gram79_run0_eq : (box12077_13_gram78_left.bind (run row12077Orientation.signs 32 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a38782b687a674a6a376b2958295826574ba65b995b876a8b5a863a8b5a7a387b4a697ba87bab4a9a9b8a6b875a8)) = box12077_13_gram79_run0 := by decide +kernel

private def box12077_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram79_run0.bind (run row12077Orientation.signs 32 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7))).map Grid.toRows)
private def box12077_13_gram79_run32 : Option (Grid 12) := box12077_13_gram79_run32Rows.map Grid.ofRows
private theorem box12077_13_gram79_run32_eq : (box12077_13_gram79_run0.bind (run row12077Orientation.signs 32 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7)) = box12077_13_gram79_run32 := by decide +kernel

private def box12077_13_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram79_run32.bind (run row12077Orientation.signs 3 0x643164306130))).map Grid.toRows)
private def box12077_13_gram79_run64 : Option (Grid 12) := box12077_13_gram79_run64Rows.map Grid.ofRows
private theorem box12077_13_gram79_run64_eq : (box12077_13_gram79_run32.bind (run row12077Orientation.signs 3 0x643164306130)) = box12077_13_gram79_run64 := by decide +kernel

private theorem box12077_13_gram79_run : box12077_13_gram78_left.bind (run row12077Orientation.signs 67 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a38782b687a674a6a376b2958295826574ba65b995b876a8b5a863a8b5a7a387b4a697ba87bab4a9a9b8a6b875a8) = box12077_13_gram79_run64 :=
  run_from_eq row12077Orientation.signs 32 35 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a38782b687a674a6a376b2958295826574ba65b995b876a8b5a863a8b5a7a387b4a697ba87bab4a9a9b8a6b875a8 box12077_13_gram79_run0_eq (run_from_eq row12077Orientation.signs 32 3 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7 box12077_13_gram79_run32_eq (box12077_13_gram79_run64_eq))

def box12077_13_gram79 : Tree 12 := .close 67 0x643164306130432063a860a8a3b7a0644263603243614031326061304310b3a863a860a8a3b7a0b7429743a67064726360324031b3a872a8a3b743a6a376a285b3a863a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a38782b687a674a6a376b2958295826574ba65b995b876a8b5a863a8b5a7a387b4a697ba87bab4a9a9b8a6b875a8
private theorem box12077_13_gram79_checked : box12077_13_gram79.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram79_run (by decide +kernel)

private def box12077_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram78_right.bind (run row12077Orientation.signs 32 0x419691a461a46174a1838163613063a860a8a3b7a194a083917260323260b3a860a8a3b7a3767295a083726376a875a8b3a863a8a38787a6a37697ba87ba74bab4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_13_gram80_run0 : Option (Grid 12) := box12077_13_gram80_run0Rows.map Grid.ofRows
private theorem box12077_13_gram80_run0_eq : (box12077_13_gram78_right.bind (run row12077Orientation.signs 32 0x419691a461a46174a1838163613063a860a8a3b7a194a083917260323260b3a860a8a3b7a3767295a083726376a875a8b3a863a8a38787a6a37697ba87ba74bab4a9a9b8a6b876a8)) = box12077_13_gram80_run0 := by decide +kernel

private def box12077_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram80_run0.bind (run row12077Orientation.signs 4 0x419691a461a46174))).map Grid.toRows)
private def box12077_13_gram80_run32 : Option (Grid 12) := box12077_13_gram80_run32Rows.map Grid.ofRows
private theorem box12077_13_gram80_run32_eq : (box12077_13_gram80_run0.bind (run row12077Orientation.signs 4 0x419691a461a46174)) = box12077_13_gram80_run32 := by decide +kernel

private theorem box12077_13_gram80_run : box12077_13_gram78_right.bind (run row12077Orientation.signs 36 0x419691a461a46174a1838163613063a860a8a3b7a194a083917260323260b3a860a8a3b7a3767295a083726376a875a8b3a863a8a38787a6a37697ba87ba74bab4a9a9b8a6b876a8) = box12077_13_gram80_run32 :=
  run_from_eq row12077Orientation.signs 32 4 0x419691a461a46174a1838163613063a860a8a3b7a194a083917260323260b3a860a8a3b7a3767295a083726376a875a8b3a863a8a38787a6a37697ba87ba74bab4a9a9b8a6b876a8 box12077_13_gram80_run0_eq (box12077_13_gram80_run32_eq)

def box12077_13_gram80 : Tree 12 := .close 36 0x419691a461a46174a1838163613063a860a8a3b7a194a083917260323260b3a860a8a3b7a3767295a083726376a875a8b3a863a8a38787a6a37697ba87ba74bab4a9a9b8a6b876a8
private theorem box12077_13_gram80_checked : box12077_13_gram80.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram80_run (by decide +kernel)

def box12077_13_gram78 : Tree 12 := .split 1 0x87ba 8 10 (-49564264991084) box12077_13_gram79 box12077_13_gram80
private theorem box12077_13_gram78_checked : box12077_13_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram78_run box12077_13_gram78_left_eq box12077_13_gram78_right_eq box12077_13_gram79_checked box12077_13_gram80_checked

private def box12077_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram77_right.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8))).map Grid.toRows)
private def box12077_13_gram81_run0 : Option (Grid 12) := box12077_13_gram81_run0Rows.map Grid.ofRows
private theorem box12077_13_gram81_run0_eq : (box12077_13_gram77_right.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8)) = box12077_13_gram81_run0 := by decide +kernel

private theorem box12077_13_gram81_run : box12077_13_gram77_right.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8) = box12077_13_gram81_run0 :=
  box12077_13_gram81_run0_eq

private def box12077_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram81_run0 0 0 8 10 (-49564264991084) false).map Grid.toRows)
private def box12077_13_gram81_left : Option (Grid 12) := box12077_13_gram81_leftRows.map Grid.ofRows
private theorem box12077_13_gram81_left_eq : splitChild? row12077Orientation.signs box12077_13_gram81_run0 0 0 8 10 (-49564264991084) false = box12077_13_gram81_left := by decide +kernel

private def box12077_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram81_run0 0 0 8 10 (-49564264991084) true).map Grid.toRows)
private def box12077_13_gram81_right : Option (Grid 12) := box12077_13_gram81_rightRows.map Grid.ofRows
private theorem box12077_13_gram81_right_eq : splitChild? row12077Orientation.signs box12077_13_gram81_run0 0 0 8 10 (-49564264991084) true = box12077_13_gram81_right := by decide +kernel

private def box12077_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram81_left.bind (run row12077Orientation.signs 32 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062603232606130b3a863a860a8a3b772a5a083726375baa2b875a8b3a863a8b3a7a38792b682b6b586b286a376b2958295826597ba87baa9b8a6b895b865b8b5a8))).map Grid.toRows)
private def box12077_13_gram82_run0 : Option (Grid 12) := box12077_13_gram82_run0Rows.map Grid.ofRows
private theorem box12077_13_gram82_run0_eq : (box12077_13_gram81_left.bind (run row12077Orientation.signs 32 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062603232606130b3a863a860a8a3b772a5a083726375baa2b875a8b3a863a8b3a7a38792b682b6b586b286a376b2958295826597ba87baa9b8a6b895b865b8b5a8)) = box12077_13_gram82_run0 := by decide +kernel

private def box12077_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram82_run0.bind (run row12077Orientation.signs 21 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062))).map Grid.toRows)
private def box12077_13_gram82_run32 : Option (Grid 12) := box12077_13_gram82_run32Rows.map Grid.ofRows
private theorem box12077_13_gram82_run32_eq : (box12077_13_gram82_run0.bind (run row12077Orientation.signs 21 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062)) = box12077_13_gram82_run32 := by decide +kernel

private theorem box12077_13_gram82_run : box12077_13_gram81_left.bind (run row12077Orientation.signs 53 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062603232606130b3a863a860a8a3b772a5a083726375baa2b875a8b3a863a8b3a7a38792b682b6b586b286a376b2958295826597ba87baa9b8a6b895b865b8b5a8) = box12077_13_gram82_run32 :=
  run_from_eq row12077Orientation.signs 32 21 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062603232606130b3a863a860a8a3b772a5a083726375baa2b875a8b3a863a8b3a7a38792b682b6b586b286a376b2958295826597ba87baa9b8a6b895b865b8b5a8 box12077_13_gram82_run0_eq (box12077_13_gram82_run32_eq)

def box12077_13_gram82 : Tree 12 := .close 53 0x61b9b1a96198b1a781a791a4a194a1839172b1306130213063a8a3b781a7b085a1947263816391725062603232606130b3a863a860a8a3b772a5a083726375baa2b875a8b3a863a8b3a7a38792b682b6b586b286a376b2958295826597ba87baa9b8a6b895b865b8b5a8
private theorem box12077_13_gram82_checked : box12077_13_gram82.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram82_run (by decide +kernel)

private def box12077_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram81_right.bind (run row12077Orientation.signs 32 0x643161a843a681a6a1946174913232606130213093b8b3a863a860a8a3b7a08391726032326076a8b3a860a8a38787a6a37672a597ba87ba75ba74bab4a9a9b8a6b876a875a887a6a286a083))).map Grid.toRows)
private def box12077_13_gram83_run0 : Option (Grid 12) := box12077_13_gram83_run0Rows.map Grid.ofRows
private theorem box12077_13_gram83_run0_eq : (box12077_13_gram81_right.bind (run row12077Orientation.signs 32 0x643161a843a681a6a1946174913232606130213093b8b3a863a860a8a3b7a08391726032326076a8b3a860a8a38787a6a37672a597ba87ba75ba74bab4a9a9b8a6b876a875a887a6a286a083)) = box12077_13_gram83_run0 := by decide +kernel

private def box12077_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram83_run0.bind (run row12077Orientation.signs 6 0x643161a843a681a6a1946174))).map Grid.toRows)
private def box12077_13_gram83_run32 : Option (Grid 12) := box12077_13_gram83_run32Rows.map Grid.ofRows
private theorem box12077_13_gram83_run32_eq : (box12077_13_gram83_run0.bind (run row12077Orientation.signs 6 0x643161a843a681a6a1946174)) = box12077_13_gram83_run32 := by decide +kernel

private theorem box12077_13_gram83_run : box12077_13_gram81_right.bind (run row12077Orientation.signs 38 0x643161a843a681a6a1946174913232606130213093b8b3a863a860a8a3b7a08391726032326076a8b3a860a8a38787a6a37672a597ba87ba75ba74bab4a9a9b8a6b876a875a887a6a286a083) = box12077_13_gram83_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x643161a843a681a6a1946174913232606130213093b8b3a863a860a8a3b7a08391726032326076a8b3a860a8a38787a6a37672a597ba87ba75ba74bab4a9a9b8a6b876a875a887a6a286a083 box12077_13_gram83_run0_eq (box12077_13_gram83_run32_eq)

def box12077_13_gram83 : Tree 12 := .close 38 0x643161a843a681a6a1946174913232606130213093b8b3a863a860a8a3b7a08391726032326076a8b3a860a8a38787a6a37672a597ba87ba75ba74bab4a9a9b8a6b876a875a887a6a286a083
private theorem box12077_13_gram83_checked : box12077_13_gram83.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram83_run (by decide +kernel)

def box12077_13_gram81 : Tree 12 := .split 5 0x65b9b5a775a887baa6b8 8 10 (-49564264991084) box12077_13_gram82 box12077_13_gram83
private theorem box12077_13_gram81_checked : box12077_13_gram81.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram81_run box12077_13_gram81_left_eq box12077_13_gram81_right_eq box12077_13_gram82_checked box12077_13_gram83_checked

def box12077_13_gram77 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-140980850685607) box12077_13_gram78 box12077_13_gram81
private theorem box12077_13_gram77_checked : box12077_13_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram77_run box12077_13_gram77_left_eq box12077_13_gram77_right_eq box12077_13_gram78_checked box12077_13_gram81_checked

def box12077_13_gram65 : Tree 12 := .split 0 0x0 8 10 (-71446237879839) box12077_13_gram66 box12077_13_gram77
theorem box12077_13_gram65_checked : box12077_13_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram65_run box12077_13_gram65_left_eq box12077_13_gram65_right_eq box12077_13_gram66_checked box12077_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
