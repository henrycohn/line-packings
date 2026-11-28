module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram523_run : box27686_26_gram522_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram522_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram522_left

private def box27686_26_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram522_left 0 0 1 7 (-99249943738787) false).map Grid.toRows)
private def box27686_26_gram523_left : Option (Grid 12) := box27686_26_gram523_leftRows.map Grid.ofRows
private theorem box27686_26_gram523_left_eq : splitChild? row27686Orientation.signs box27686_26_gram522_left 0 0 1 7 (-99249943738787) false = box27686_26_gram523_left := by decide +kernel

private def box27686_26_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram522_left 0 0 1 7 (-99249943738787) true).map Grid.toRows)
private def box27686_26_gram523_right : Option (Grid 12) := box27686_26_gram523_rightRows.map Grid.ofRows
private theorem box27686_26_gram523_right_eq : splitChild? row27686Orientation.signs box27686_26_gram522_left 0 0 1 7 (-99249943738787) true = box27686_26_gram523_right := by decide +kernel

private def box27686_26_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram523_left.bind (run row27686Orientation.signs 11 0x97409831843170314031a0739143a371437197417341))).map Grid.toRows)
private def box27686_26_gram524_run0 : Option (Grid 12) := box27686_26_gram524_run0Rows.map Grid.ofRows
private theorem box27686_26_gram524_run0_eq : (box27686_26_gram523_left.bind (run row27686Orientation.signs 11 0x97409831843170314031a0739143a371437197417341)) = box27686_26_gram524_run0 := by decide +kernel

private theorem box27686_26_gram524_run : box27686_26_gram523_left.bind (run row27686Orientation.signs 11 0x97409831843170314031a0739143a371437197417341) = box27686_26_gram524_run0 :=
  box27686_26_gram524_run0_eq

private def box27686_26_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram524_run0 0 0 1 10 (128376255168193) false).map Grid.toRows)
private def box27686_26_gram524_left : Option (Grid 12) := box27686_26_gram524_leftRows.map Grid.ofRows
private theorem box27686_26_gram524_left_eq : splitChild? row27686Orientation.signs box27686_26_gram524_run0 0 0 1 10 (128376255168193) false = box27686_26_gram524_left := by decide +kernel

private def box27686_26_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram524_run0 0 0 1 10 (128376255168193) true).map Grid.toRows)
private def box27686_26_gram524_right : Option (Grid 12) := box27686_26_gram524_rightRows.map Grid.ofRows
private theorem box27686_26_gram524_right_eq : splitChild? row27686Orientation.signs box27686_26_gram524_run0 0 0 1 10 (128376255168193) true = box27686_26_gram524_right := by decide +kernel

private def box27686_26_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram524_left.bind (run row27686Orientation.signs 12 0x87939840914087a380a3849380918471a341a04187a3a471))).map Grid.toRows)
private def box27686_26_gram525_run0 : Option (Grid 12) := box27686_26_gram525_run0Rows.map Grid.ofRows
private theorem box27686_26_gram525_run0_eq : (box27686_26_gram524_left.bind (run row27686Orientation.signs 12 0x87939840914087a380a3849380918471a341a04187a3a471)) = box27686_26_gram525_run0 := by decide +kernel

private theorem box27686_26_gram525_run : box27686_26_gram524_left.bind (run row27686Orientation.signs 12 0x87939840914087a380a3849380918471a341a04187a3a471) = box27686_26_gram525_run0 :=
  box27686_26_gram525_run0_eq

private def box27686_26_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram525_run0 0 0 1 7 (-108739361865502) false).map Grid.toRows)
private def box27686_26_gram525_left : Option (Grid 12) := box27686_26_gram525_leftRows.map Grid.ofRows
private theorem box27686_26_gram525_left_eq : splitChild? row27686Orientation.signs box27686_26_gram525_run0 0 0 1 7 (-108739361865502) false = box27686_26_gram525_left := by decide +kernel

private def box27686_26_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram525_run0 0 0 1 7 (-108739361865502) true).map Grid.toRows)
private def box27686_26_gram525_right : Option (Grid 12) := box27686_26_gram525_rightRows.map Grid.ofRows
private theorem box27686_26_gram525_right_eq : splitChild? row27686Orientation.signs box27686_26_gram525_run0 0 0 1 7 (-108739361865502) true = box27686_26_gram525_right := by decide +kernel

private def box27686_26_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram525_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a983a471a3717341))).map Grid.toRows)
private def box27686_26_gram526_run0 : Option (Grid 12) := box27686_26_gram526_run0Rows.map Grid.ofRows
private theorem box27686_26_gram526_run0_eq : (box27686_26_gram525_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a983a471a3717341)) = box27686_26_gram526_run0 := by decide +kernel

private theorem box27686_26_gram526_run : box27686_26_gram525_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a38493a983a471a3717341) = box27686_26_gram526_run0 :=
  box27686_26_gram526_run0_eq

def box27686_26_gram526 : Tree 12 := .close 9 0x40a880a4a09480a38493a983a471a3717341
private theorem box27686_26_gram526_checked : box27686_26_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram525_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram526_run (by decide +kernel)

private def box27686_26_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram525_right.bind (run row27686Orientation.signs 29 0x85b995b8b59898a395a385a3a9839873b5739573857385715371a341a940b398b79487a38793a983b7839873a07375a1a471a371734197317031))).map Grid.toRows)
private def box27686_26_gram527_run0 : Option (Grid 12) := box27686_26_gram527_run0Rows.map Grid.ofRows
private theorem box27686_26_gram527_run0_eq : (box27686_26_gram525_right.bind (run row27686Orientation.signs 29 0x85b995b8b59898a395a385a3a9839873b5739573857385715371a341a940b398b79487a38793a983b7839873a07375a1a471a371734197317031)) = box27686_26_gram527_run0 := by decide +kernel

private theorem box27686_26_gram527_run : box27686_26_gram525_right.bind (run row27686Orientation.signs 29 0x85b995b8b59898a395a385a3a9839873b5739573857385715371a341a940b398b79487a38793a983b7839873a07375a1a471a371734197317031) = box27686_26_gram527_run0 :=
  box27686_26_gram527_run0_eq

def box27686_26_gram527 : Tree 12 := .close 29 0x85b995b8b59898a395a385a3a9839873b5739573857385715371a341a940b398b79487a38793a983b7839873a07375a1a471a371734197317031
private theorem box27686_26_gram527_checked : box27686_26_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram527_run (by decide +kernel)

def box27686_26_gram525 : Tree 12 := .split 12 0x87939840914087a380a3849380918471a341a04187a3a471 1 7 (-108739361865502) box27686_26_gram526 box27686_26_gram527
private theorem box27686_26_gram525_checked : box27686_26_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram524_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram525_run box27686_26_gram525_left_eq box27686_26_gram525_right_eq box27686_26_gram526_checked box27686_26_gram527_checked

private def box27686_26_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram524_right.bind (run row27686Orientation.signs 13 0x9840809184938471984087a380a384938471a341a04187a3a471))).map Grid.toRows)
private def box27686_26_gram528_run0 : Option (Grid 12) := box27686_26_gram528_run0Rows.map Grid.ofRows
private theorem box27686_26_gram528_run0_eq : (box27686_26_gram524_right.bind (run row27686Orientation.signs 13 0x9840809184938471984087a380a384938471a341a04187a3a471)) = box27686_26_gram528_run0 := by decide +kernel

private theorem box27686_26_gram528_run : box27686_26_gram524_right.bind (run row27686Orientation.signs 13 0x9840809184938471984087a380a384938471a341a04187a3a471) = box27686_26_gram528_run0 :=
  box27686_26_gram528_run0_eq

private def box27686_26_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram528_run0 0 0 1 7 (-108739361865502) false).map Grid.toRows)
private def box27686_26_gram528_left : Option (Grid 12) := box27686_26_gram528_leftRows.map Grid.ofRows
private theorem box27686_26_gram528_left_eq : splitChild? row27686Orientation.signs box27686_26_gram528_run0 0 0 1 7 (-108739361865502) false = box27686_26_gram528_left := by decide +kernel

private def box27686_26_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram528_run0 0 0 1 7 (-108739361865502) true).map Grid.toRows)
private def box27686_26_gram528_right : Option (Grid 12) := box27686_26_gram528_rightRows.map Grid.ofRows
private theorem box27686_26_gram528_right_eq : splitChild? row27686Orientation.signs box27686_26_gram528_run0 0 0 1 7 (-108739361865502) true = box27686_26_gram528_right := by decide +kernel

private def box27686_26_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram528_left.bind (run row27686Orientation.signs 28 0x93a8a38787a38793a9839873a341a490a940974073a887a390a38793a983a341a04170314031a9409740a9839043a471a371437173417031))).map Grid.toRows)
private def box27686_26_gram529_run0 : Option (Grid 12) := box27686_26_gram529_run0Rows.map Grid.ofRows
private theorem box27686_26_gram529_run0_eq : (box27686_26_gram528_left.bind (run row27686Orientation.signs 28 0x93a8a38787a38793a9839873a341a490a940974073a887a390a38793a983a341a04170314031a9409740a9839043a471a371437173417031)) = box27686_26_gram529_run0 := by decide +kernel

private theorem box27686_26_gram529_run : box27686_26_gram528_left.bind (run row27686Orientation.signs 28 0x93a8a38787a38793a9839873a341a490a940974073a887a390a38793a983a341a04170314031a9409740a9839043a471a371437173417031) = box27686_26_gram529_run0 :=
  box27686_26_gram529_run0_eq

def box27686_26_gram529 : Tree 12 := .close 28 0x93a8a38787a38793a9839873a341a490a940974073a887a390a38793a983a341a04170314031a9409740a9839043a471a371437173417031
private theorem box27686_26_gram529_checked : box27686_26_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram529_run (by decide +kernel)

private def box27686_26_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram528_right.bind (run row27686Orientation.signs 32 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a94097409140b398b79487a390a3a983b7839873527354715371a341a0419731703140313270a94097409140b39887a38793a983987375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_26_gram530_run0 : Option (Grid 12) := box27686_26_gram530_run0Rows.map Grid.ofRows
private theorem box27686_26_gram530_run0_eq : (box27686_26_gram528_right.bind (run row27686Orientation.signs 32 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a94097409140b398b79487a390a3a983b7839873527354715371a341a0419731703140313270a94097409140b39887a38793a983987375a1a471a3714371734197317031)) = box27686_26_gram530_run0 := by decide +kernel

private def box27686_26_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram530_run0.bind (run row27686Orientation.signs 32 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a9409740))).map Grid.toRows)
private def box27686_26_gram530_run32 : Option (Grid 12) := box27686_26_gram530_run32Rows.map Grid.ofRows
private theorem box27686_26_gram530_run32_eq : (box27686_26_gram530_run0.bind (run row27686Orientation.signs 32 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a9409740)) = box27686_26_gram530_run32 := by decide +kernel

private def box27686_26_gram530_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram530_run32.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_26_gram530_run64 : Option (Grid 12) := box27686_26_gram530_run64Rows.map Grid.ofRows
private theorem box27686_26_gram530_run64_eq : (box27686_26_gram530_run32.bind (run row27686Orientation.signs 1 0xb753)) = box27686_26_gram530_run64 := by decide +kernel

private theorem box27686_26_gram530_run : box27686_26_gram528_right.bind (run row27686Orientation.signs 65 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a94097409140b398b79487a390a3a983b7839873527354715371a341a0419731703140313270a94097409140b39887a38793a983987375a1a471a3714371734197317031) = box27686_26_gram530_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a94097409140b398b79487a390a3a983b7839873527354715371a341a0419731703140313270a94097409140b39887a38793a983987375a1a471a3714371734197317031 box27686_26_gram530_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a9409740 box27686_26_gram530_run32_eq (box27686_26_gram530_run64_eq))

def box27686_26_gram530 : Tree 12 := .close 65 0xb753b791b790b3a9a9b8b7a8b1a5b065b573b732b781ba90b3a9b398b198b265b065b7948793b193b0939873b57352739173817360525041973150313270a94097409140b398b79487a390a3a983b7839873527354715371a341a0419731703140313270a94097409140b39887a38793a983987375a1a471a3714371734197317031
private theorem box27686_26_gram530_checked : box27686_26_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram530_run (by decide +kernel)

def box27686_26_gram528 : Tree 12 := .split 13 0x9840809184938471984087a380a384938471a341a04187a3a471 1 7 (-108739361865502) box27686_26_gram529 box27686_26_gram530
private theorem box27686_26_gram528_checked : box27686_26_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram528_run box27686_26_gram528_left_eq box27686_26_gram528_right_eq box27686_26_gram529_checked box27686_26_gram530_checked

def box27686_26_gram524 : Tree 12 := .split 11 0x97409831843170314031a0739143a371437197417341 1 10 (128376255168193) box27686_26_gram525 box27686_26_gram528
private theorem box27686_26_gram524_checked : box27686_26_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram523_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram524_run box27686_26_gram524_left_eq box27686_26_gram524_right_eq box27686_26_gram525_checked box27686_26_gram528_checked

private def box27686_26_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram523_right.bind (run row27686Orientation.signs 7 0x3270914070314031914343717341))).map Grid.toRows)
private def box27686_26_gram531_run0 : Option (Grid 12) := box27686_26_gram531_run0Rows.map Grid.ofRows
private theorem box27686_26_gram531_run0_eq : (box27686_26_gram523_right.bind (run row27686Orientation.signs 7 0x3270914070314031914343717341)) = box27686_26_gram531_run0 := by decide +kernel

private theorem box27686_26_gram531_run : box27686_26_gram523_right.bind (run row27686Orientation.signs 7 0x3270914070314031914343717341) = box27686_26_gram531_run0 :=
  box27686_26_gram531_run0_eq

private def box27686_26_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram531_run0 0 0 1 10 (128376255168193) false).map Grid.toRows)
private def box27686_26_gram531_left : Option (Grid 12) := box27686_26_gram531_leftRows.map Grid.ofRows
private theorem box27686_26_gram531_left_eq : splitChild? row27686Orientation.signs box27686_26_gram531_run0 0 0 1 10 (128376255168193) false = box27686_26_gram531_left := by decide +kernel

private def box27686_26_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram531_run0 0 0 1 10 (128376255168193) true).map Grid.toRows)
private def box27686_26_gram531_right : Option (Grid 12) := box27686_26_gram531_rightRows.map Grid.ofRows
private theorem box27686_26_gram531_right_eq : splitChild? row27686Orientation.signs box27686_26_gram531_run0 0 0 1 10 (128376255168193) true = box27686_26_gram531_right := by decide +kernel

private def box27686_26_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram531_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram532_run0 : Option (Grid 12) := box27686_26_gram532_run0Rows.map Grid.ofRows
private theorem box27686_26_gram532_run0_eq : (box27686_26_gram531_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram532_run0 := by decide +kernel

private theorem box27686_26_gram532_run : box27686_26_gram531_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram532_run0 :=
  box27686_26_gram532_run0_eq

private def box27686_26_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram532_run0 0 0 1 7 (-89760525612072) false).map Grid.toRows)
private def box27686_26_gram532_left : Option (Grid 12) := box27686_26_gram532_leftRows.map Grid.ofRows
private theorem box27686_26_gram532_left_eq : splitChild? row27686Orientation.signs box27686_26_gram532_run0 0 0 1 7 (-89760525612072) false = box27686_26_gram532_left := by decide +kernel

private def box27686_26_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram532_run0 0 0 1 7 (-89760525612072) true).map Grid.toRows)
private def box27686_26_gram532_right : Option (Grid 12) := box27686_26_gram532_rightRows.map Grid.ofRows
private theorem box27686_26_gram532_right_eq : splitChild? row27686Orientation.signs box27686_26_gram532_run0 0 0 1 7 (-89760525612072) true = box27686_26_gram532_right := by decide +kernel

private def box27686_26_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram532_left.bind (run row27686Orientation.signs 32 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270a94097406320b39887a38793a98398739273527360529871a341a041973170315031403132709740a67587a35273a07375a1a471a37153714371974173417031))).map Grid.toRows)
private def box27686_26_gram533_run0 : Option (Grid 12) := box27686_26_gram533_run0Rows.map Grid.ofRows
private theorem box27686_26_gram533_run0_eq : (box27686_26_gram532_left.bind (run row27686Orientation.signs 32 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270a94097406320b39887a38793a98398739273527360529871a341a041973170315031403132709740a67587a35273a07375a1a471a37153714371974173417031)) = box27686_26_gram533_run0 := by decide +kernel

private def box27686_26_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram533_run0.bind (run row27686Orientation.signs 28 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270))).map Grid.toRows)
private def box27686_26_gram533_run32 : Option (Grid 12) := box27686_26_gram533_run32Rows.map Grid.ofRows
private theorem box27686_26_gram533_run32_eq : (box27686_26_gram533_run0.bind (run row27686Orientation.signs 28 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270)) = box27686_26_gram533_run32 := by decide +kernel

private theorem box27686_26_gram533_run : box27686_26_gram532_left.bind (run row27686Orientation.signs 60 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270a94097406320b39887a38793a98398739273527360529871a341a041973170315031403132709740a67587a35273a07375a1a471a37153714371974173417031) = box27686_26_gram533_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270a94097406320b39887a38793a98398739273527360529871a341a041973170315031403132709740a67587a35273a07375a1a471a37153714371974173417031 box27686_26_gram533_run0_eq (box27686_26_gram533_run32_eq)

def box27686_26_gram533 : Tree 12 := .close 60 0x85b995b69673b57376926352763296a1b7818571874163b8b398b19861a5b79492a38493b19398739573a273527391738173a65363523270a94097406320b39887a38793a98398739273527360529871a341a041973170315031403132709740a67587a35273a07375a1a471a37153714371974173417031
private theorem box27686_26_gram533_checked : box27686_26_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram532_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram533_run (by decide +kernel)

private def box27686_26_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram532_right.bind (run row27686Orientation.signs 32 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320321087a38793a98321739043605298715371a341a041703150314031327097402130321087a352732173a0739143904375a1a471a37153714371974173417031))).map Grid.toRows)
private def box27686_26_gram534_run0 : Option (Grid 12) := box27686_26_gram534_run0Rows.map Grid.ofRows
private theorem box27686_26_gram534_run0_eq : (box27686_26_gram532_right.bind (run row27686Orientation.signs 32 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320321087a38793a98321739043605298715371a341a041703150314031327097402130321087a352732173a0739143904375a1a471a37153714371974173417031)) = box27686_26_gram534_run0 := by decide +kernel

private def box27686_26_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram534_run0.bind (run row27686Orientation.signs 32 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320))).map Grid.toRows)
private def box27686_26_gram534_run32 : Option (Grid 12) := box27686_26_gram534_run32Rows.map Grid.ofRows
private theorem box27686_26_gram534_run32_eq : (box27686_26_gram534_run0.bind (run row27686Orientation.signs 32 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320)) = box27686_26_gram534_run32 := by decide +kernel

private theorem box27686_26_gram534_run : box27686_26_gram532_right.bind (run row27686Orientation.signs 64 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320321087a38793a98321739043605298715371a341a041703150314031327097402130321087a352732173a0739143904375a1a471a37153714371974173417031) = box27686_26_gram534_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320321087a38793a98321739043605298715371a341a041703150314031327097402130321087a352732173a0739143904375a1a471a37153714371974173417031 box27686_26_gram534_run0_eq (box27686_26_gram534_run32_eq)

private def box27686_26_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram534_run32 0 0 3 7 (-32558450047240) false).map Grid.toRows)
private def box27686_26_gram534_left : Option (Grid 12) := box27686_26_gram534_leftRows.map Grid.ofRows
private theorem box27686_26_gram534_left_eq : splitChild? row27686Orientation.signs box27686_26_gram534_run32 0 0 3 7 (-32558450047240) false = box27686_26_gram534_left := by decide +kernel

private def box27686_26_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram534_run32 0 0 3 7 (-32558450047240) true).map Grid.toRows)
private def box27686_26_gram534_right : Option (Grid 12) := box27686_26_gram534_rightRows.map Grid.ofRows
private theorem box27686_26_gram534_right_eq : splitChild? row27686Orientation.signs box27686_26_gram534_run32 0 0 3 7 (-32558450047240) true = box27686_26_gram534_right := by decide +kernel

private def box27686_26_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram534_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_26_gram535_run0 : Option (Grid 12) := box27686_26_gram535_run0Rows.map Grid.ofRows
private theorem box27686_26_gram535_run0_eq : (box27686_26_gram534_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_26_gram535_run0 := by decide +kernel

private theorem box27686_26_gram535_run : box27686_26_gram534_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_26_gram535_run0 :=
  box27686_26_gram535_run0_eq

def box27686_26_gram535 : Tree 12 := .close 1 0x3174
private theorem box27686_26_gram535_checked : box27686_26_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram534_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram535_run (by decide +kernel)

private def box27686_26_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram534_right.bind (run row27686Orientation.signs 32 0x81628691968182618621619086b996b898b661a5a69398739673827381732173769263526052763253718621a94097402130321086b961a587a396a375a392a38793a9839873a2739273827352732173a073a6536352a3716371703121303210))).map Grid.toRows)
private def box27686_26_gram536_run0 : Option (Grid 12) := box27686_26_gram536_run0Rows.map Grid.ofRows
private theorem box27686_26_gram536_run0_eq : (box27686_26_gram534_right.bind (run row27686Orientation.signs 32 0x81628691968182618621619086b996b898b661a5a69398739673827381732173769263526052763253718621a94097402130321086b961a587a396a375a392a38793a9839873a2739273827352732173a073a6536352a3716371703121303210)) = box27686_26_gram536_run0 := by decide +kernel

private def box27686_26_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram536_run0.bind (run row27686Orientation.signs 16 0x81628691968182618621619086b996b898b661a5a69398739673827381732173))).map Grid.toRows)
private def box27686_26_gram536_run32 : Option (Grid 12) := box27686_26_gram536_run32Rows.map Grid.ofRows
private theorem box27686_26_gram536_run32_eq : (box27686_26_gram536_run0.bind (run row27686Orientation.signs 16 0x81628691968182618621619086b996b898b661a5a69398739673827381732173)) = box27686_26_gram536_run32 := by decide +kernel

private theorem box27686_26_gram536_run : box27686_26_gram534_right.bind (run row27686Orientation.signs 48 0x81628691968182618621619086b996b898b661a5a69398739673827381732173769263526052763253718621a94097402130321086b961a587a396a375a392a38793a9839873a2739273827352732173a073a6536352a3716371703121303210) = box27686_26_gram536_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81628691968182618621619086b996b898b661a5a69398739673827381732173769263526052763253718621a94097402130321086b961a587a396a375a392a38793a9839873a2739273827352732173a073a6536352a3716371703121303210 box27686_26_gram536_run0_eq (box27686_26_gram536_run32_eq)

def box27686_26_gram536 : Tree 12 := .close 48 0x81628691968182618621619086b996b898b661a5a69398739673827381732173769263526052763253718621a94097402130321086b961a587a396a375a392a38793a9839873a2739273827352732173a073a6536352a3716371703121303210
private theorem box27686_26_gram536_checked : box27686_26_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram534_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram536_run (by decide +kernel)

def box27686_26_gram534 : Tree 12 := .split 64 0xa675527321737632321021736352213032105273217321303210217321309610321061a52173a6536352605221303210527321739731a9409740914021306320321087a38793a98321739043605298715371a341a041703150314031327097402130321087a352732173a0739143904375a1a471a37153714371974173417031 3 7 (-32558450047240) box27686_26_gram535 box27686_26_gram536
private theorem box27686_26_gram534_checked : box27686_26_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram534_run box27686_26_gram534_left_eq box27686_26_gram534_right_eq box27686_26_gram535_checked box27686_26_gram536_checked

def box27686_26_gram532 : Tree 12 := .split 1 0x75a1 1 7 (-89760525612072) box27686_26_gram533 box27686_26_gram534
private theorem box27686_26_gram532_checked : box27686_26_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram531_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram532_run box27686_26_gram532_left_eq box27686_26_gram532_right_eq box27686_26_gram533_checked box27686_26_gram534_checked

private def box27686_26_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram531_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram537_run0 : Option (Grid 12) := box27686_26_gram537_run0Rows.map Grid.ofRows
private theorem box27686_26_gram537_run0_eq : (box27686_26_gram531_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram537_run0 := by decide +kernel

private theorem box27686_26_gram537_run : box27686_26_gram531_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram537_run0 :=
  box27686_26_gram537_run0_eq

private def box27686_26_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram537_run0 0 0 1 7 (-89760525612072) false).map Grid.toRows)
private def box27686_26_gram537_left : Option (Grid 12) := box27686_26_gram537_leftRows.map Grid.ofRows
private theorem box27686_26_gram537_left_eq : splitChild? row27686Orientation.signs box27686_26_gram537_run0 0 0 1 7 (-89760525612072) false = box27686_26_gram537_left := by decide +kernel

private def box27686_26_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram537_run0 0 0 1 7 (-89760525612072) true).map Grid.toRows)
private def box27686_26_gram537_right : Option (Grid 12) := box27686_26_gram537_rightRows.map Grid.ofRows
private theorem box27686_26_gram537_right_eq : splitChild? row27686Orientation.signs box27686_26_gram537_run0 0 0 1 7 (-89760525612072) true = box27686_26_gram537_right := by decide +kernel

private def box27686_26_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram537_left.bind (run row27686Orientation.signs 32 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a2739273527391735041973192a092703270a940974091406320b39880a387939873a273904360529871a041703150314031974087a35273a07375a1a4715471a37153714371974173417031))).map Grid.toRows)
private def box27686_26_gram538_run0 : Option (Grid 12) := box27686_26_gram538_run0Rows.map Grid.ofRows
private theorem box27686_26_gram538_run0_eq : (box27686_26_gram537_left.bind (run row27686Orientation.signs 32 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a2739273527391735041973192a092703270a940974091406320b39880a387939873a273904360529871a041703150314031974087a35273a07375a1a4715471a37153714371974173417031)) = box27686_26_gram538_run0 := by decide +kernel

private def box27686_26_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram538_run0.bind (run row27686Orientation.signs 32 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a27392735273917350419731))).map Grid.toRows)
private def box27686_26_gram538_run32 : Option (Grid 12) := box27686_26_gram538_run32Rows.map Grid.ofRows
private theorem box27686_26_gram538_run32_eq : (box27686_26_gram538_run0.bind (run row27686Orientation.signs 32 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a27392735273917350419731)) = box27686_26_gram538_run32 := by decide +kernel

private def box27686_26_gram538_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram538_run32.bind (run row27686Orientation.signs 13 0x76939653765396526352763263b9b3a8529696a5b37592a3b793))).map Grid.toRows)
private def box27686_26_gram538_run64 : Option (Grid 12) := box27686_26_gram538_run64Rows.map Grid.ofRows
private theorem box27686_26_gram538_run64_eq : (box27686_26_gram538_run32.bind (run row27686Orientation.signs 13 0x76939653765396526352763263b9b3a8529696a5b37592a3b793)) = box27686_26_gram538_run64 := by decide +kernel

private theorem box27686_26_gram538_run : box27686_26_gram537_left.bind (run row27686Orientation.signs 77 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a2739273527391735041973192a092703270a940974091406320b39880a387939873a273904360529871a041703150314031974087a35273a07375a1a4715471a37153714371974173417031) = box27686_26_gram538_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a2739273527391735041973192a092703270a940974091406320b39880a387939873a273904360529871a041703150314031974087a35273a07375a1a4715471a37153714371974173417031 box27686_26_gram538_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a27392735273917350419731 box27686_26_gram538_run32_eq (box27686_26_gram538_run64_eq))

def box27686_26_gram538 : Tree 12 := .close 77 0x76939653765396526352763263b9b3a8529696a5b37592a3b793b792b352ba90a9b8b7a8b0a895b6b265b065b573b792ba90961061a5b265b065b093b573a65363526052b398b794b78398739573a2739273527391735041973192a092703270a940974091406320b39880a387939873a273904360529871a041703150314031974087a35273a07375a1a4715471a37153714371974173417031
private theorem box27686_26_gram538_checked : box27686_26_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram537_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram538_run (by decide +kernel)

private def box27686_26_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram537_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a9409740914021306320321085732173a073904360529871a041703150314031327097402130321087a39273527321739143904387a175a1a471a37153714371974173417031))).map Grid.toRows)
private def box27686_26_gram539_run0 : Option (Grid 12) := box27686_26_gram539_run0Rows.map Grid.ofRows
private theorem box27686_26_gram539_run0_eq : (box27686_26_gram537_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a9409740914021306320321085732173a073904360529871a041703150314031327097402130321087a39273527321739143904387a175a1a471a37153714371974173417031)) = box27686_26_gram539_run0 := by decide +kernel

private def box27686_26_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram539_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a94097409140))).map Grid.toRows)
private def box27686_26_gram539_run32 : Option (Grid 12) := box27686_26_gram539_run32Rows.map Grid.ofRows
private theorem box27686_26_gram539_run32_eq : (box27686_26_gram539_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a94097409140)) = box27686_26_gram539_run32 := by decide +kernel

private def box27686_26_gram539_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram539_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b696a5))).map Grid.toRows)
private def box27686_26_gram539_run64 : Option (Grid 12) := box27686_26_gram539_run64Rows.map Grid.ofRows
private theorem box27686_26_gram539_run64_eq : (box27686_26_gram539_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b696a5)) = box27686_26_gram539_run64 := by decide +kernel

private theorem box27686_26_gram539_run : box27686_26_gram537_right.bind (run row27686Orientation.signs 68 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a9409740914021306320321085732173a073904360529871a041703150314031327097402130321087a39273527321739143904387a175a1a471a37153714371974173417031) = box27686_26_gram539_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a9409740914021306320321085732173a073904360529871a041703150314031327097402130321087a39273527321739143904387a175a1a471a37153714371974173417031 box27686_26_gram539_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a94097409140 box27686_26_gram539_run32_eq (box27686_26_gram539_run64_eq))

def box27686_26_gram539 : Tree 12 := .close 68 0x63b8b39898b696a586a563a5a675a69395626352321086b952962130961061a592a3a27352732173a653635260523210527321732130321098739573217395719731a9409740914021306320321085732173a073904360529871a041703150314031327097402130321087a39273527321739143904387a175a1a471a37153714371974173417031
private theorem box27686_26_gram539_checked : box27686_26_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram537_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram539_run (by decide +kernel)

def box27686_26_gram537 : Tree 12 := .split 1 0x75a1 1 7 (-89760525612072) box27686_26_gram538 box27686_26_gram539
private theorem box27686_26_gram537_checked : box27686_26_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram537_run box27686_26_gram537_left_eq box27686_26_gram537_right_eq box27686_26_gram538_checked box27686_26_gram539_checked

def box27686_26_gram531 : Tree 12 := .split 7 0x3270914070314031914343717341 1 10 (128376255168193) box27686_26_gram532 box27686_26_gram537
private theorem box27686_26_gram531_checked : box27686_26_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram523_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram531_run box27686_26_gram531_left_eq box27686_26_gram531_right_eq box27686_26_gram532_checked box27686_26_gram537_checked

def box27686_26_gram523 : Tree 12 := .split 0 0x0 1 7 (-99249943738787) box27686_26_gram524 box27686_26_gram531
theorem box27686_26_gram523_checked : box27686_26_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram522_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram523_run box27686_26_gram523_left_eq box27686_26_gram523_right_eq box27686_26_gram524_checked box27686_26_gram531_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
