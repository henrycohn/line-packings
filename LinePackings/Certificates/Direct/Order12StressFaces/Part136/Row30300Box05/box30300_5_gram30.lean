module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram18_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_5_gram30_run0 : Option (Grid 12) := box30300_5_gram30_run0Rows.map Grid.ofRows
private theorem box30300_5_gram30_run0_eq : (box30300_5_gram18_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_5_gram30_run0 := by decide +kernel

private theorem box30300_5_gram30_run : box30300_5_gram18_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_5_gram30_run0 :=
  box30300_5_gram30_run0_eq

private def box30300_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram30_run0 0 0 5 6 (83958068608856) false).map Grid.toRows)
private def box30300_5_gram30_left : Option (Grid 12) := box30300_5_gram30_leftRows.map Grid.ofRows
private theorem box30300_5_gram30_left_eq : splitChild? row30300Orientation.signs box30300_5_gram30_run0 0 0 5 6 (83958068608856) false = box30300_5_gram30_left := by decide +kernel

private def box30300_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram30_run0 0 0 5 6 (83958068608856) true).map Grid.toRows)
private def box30300_5_gram30_right : Option (Grid 12) := box30300_5_gram30_rightRows.map Grid.ofRows
private theorem box30300_5_gram30_right_eq : splitChild? row30300Orientation.signs box30300_5_gram30_run0 0 0 5 6 (83958068608856) true = box30300_5_gram30_right := by decide +kernel

private theorem box30300_5_gram31_run : box30300_5_gram30_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram30_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram30_left

private def box30300_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram30_left 0 0 4 5 (100805217387496) false).map Grid.toRows)
private def box30300_5_gram31_left : Option (Grid 12) := box30300_5_gram31_leftRows.map Grid.ofRows
private theorem box30300_5_gram31_left_eq : splitChild? row30300Orientation.signs box30300_5_gram30_left 0 0 4 5 (100805217387496) false = box30300_5_gram31_left := by decide +kernel

private def box30300_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram30_left 0 0 4 5 (100805217387496) true).map Grid.toRows)
private def box30300_5_gram31_right : Option (Grid 12) := box30300_5_gram31_rightRows.map Grid.ofRows
private theorem box30300_5_gram31_right_eq : splitChild? row30300Orientation.signs box30300_5_gram30_left 0 0 4 5 (100805217387496) true = box30300_5_gram31_right := by decide +kernel

private def box30300_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram31_left.bind (run row30300Orientation.signs 18 0x3120321053a831a6a19521656194a9549654a3619651a9413120a6852165856491546154))).map Grid.toRows)
private def box30300_5_gram32_run0 : Option (Grid 12) := box30300_5_gram32_run0Rows.map Grid.ofRows
private theorem box30300_5_gram32_run0_eq : (box30300_5_gram31_left.bind (run row30300Orientation.signs 18 0x3120321053a831a6a19521656194a9549654a3619651a9413120a6852165856491546154)) = box30300_5_gram32_run0 := by decide +kernel

private theorem box30300_5_gram32_run : box30300_5_gram31_left.bind (run row30300Orientation.signs 18 0x3120321053a831a6a19521656194a9549654a3619651a9413120a6852165856491546154) = box30300_5_gram32_run0 :=
  box30300_5_gram32_run0_eq

private def box30300_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram32_run0 0 0 5 6 (73128982880327) false).map Grid.toRows)
private def box30300_5_gram32_left : Option (Grid 12) := box30300_5_gram32_leftRows.map Grid.ofRows
private theorem box30300_5_gram32_left_eq : splitChild? row30300Orientation.signs box30300_5_gram32_run0 0 0 5 6 (73128982880327) false = box30300_5_gram32_left := by decide +kernel

private def box30300_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram32_run0 0 0 5 6 (73128982880327) true).map Grid.toRows)
private def box30300_5_gram32_right : Option (Grid 12) := box30300_5_gram32_rightRows.map Grid.ofRows
private theorem box30300_5_gram32_right_eq : splitChild? row30300Orientation.signs box30300_5_gram32_run0 0 0 5 6 (73128982880327) true = box30300_5_gram32_right := by decide +kernel

private def box30300_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram32_left.bind (run row30300Orientation.signs 18 0x5183856381636352315263a153613120321053a831a6a6858165216561948564a6549654))).map Grid.toRows)
private def box30300_5_gram33_run0 : Option (Grid 12) := box30300_5_gram33_run0Rows.map Grid.ofRows
private theorem box30300_5_gram33_run0_eq : (box30300_5_gram32_left.bind (run row30300Orientation.signs 18 0x5183856381636352315263a153613120321053a831a6a6858165216561948564a6549654)) = box30300_5_gram33_run0 := by decide +kernel

private theorem box30300_5_gram33_run : box30300_5_gram32_left.bind (run row30300Orientation.signs 18 0x5183856381636352315263a153613120321053a831a6a6858165216561948564a6549654) = box30300_5_gram33_run0 :=
  box30300_5_gram33_run0_eq

def box30300_5_gram33 : Tree 12 := .close 18 0x5183856381636352315263a153613120321053a831a6a6858165216561948564a6549654
private theorem box30300_5_gram33_checked : box30300_5_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram33_run (by decide +kernel)

private def box30300_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram32_right.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585645362))).map Grid.toRows)
private def box30300_5_gram34_run0 : Option (Grid 12) := box30300_5_gram34_run0Rows.map Grid.ofRows
private theorem box30300_5_gram34_run0_eq : (box30300_5_gram32_right.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585645362)) = box30300_5_gram34_run0 := by decide +kernel

private theorem box30300_5_gram34_run : box30300_5_gram32_right.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585645362) = box30300_5_gram34_run0 :=
  box30300_5_gram34_run0_eq

def box30300_5_gram34 : Tree 12 := .close 9 0x856353626352321053a83165216585645362
private theorem box30300_5_gram34_checked : box30300_5_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram34_run (by decide +kernel)

def box30300_5_gram32 : Tree 12 := .split 18 0x3120321053a831a6a19521656194a9549654a3619651a9413120a6852165856491546154 5 6 (73128982880327) box30300_5_gram33 box30300_5_gram34
private theorem box30300_5_gram32_checked : box30300_5_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram32_run box30300_5_gram32_left_eq box30300_5_gram32_right_eq box30300_5_gram33_checked box30300_5_gram34_checked

private def box30300_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram31_right.bind (run row30300Orientation.signs 18 0xa361a941a195a6b1a941a195a954a941a195b1949651a9413120b4652165a95491546154))).map Grid.toRows)
private def box30300_5_gram35_run0 : Option (Grid 12) := box30300_5_gram35_run0Rows.map Grid.ofRows
private theorem box30300_5_gram35_run0_eq : (box30300_5_gram31_right.bind (run row30300Orientation.signs 18 0xa361a941a195a6b1a941a195a954a941a195b1949651a9413120b4652165a95491546154)) = box30300_5_gram35_run0 := by decide +kernel

private theorem box30300_5_gram35_run : box30300_5_gram31_right.bind (run row30300Orientation.signs 18 0xa361a941a195a6b1a941a195a954a941a195b1949651a9413120b4652165a95491546154) = box30300_5_gram35_run0 :=
  box30300_5_gram35_run0_eq

private def box30300_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram35_run0 0 0 5 6 (73128982880327) false).map Grid.toRows)
private def box30300_5_gram35_left : Option (Grid 12) := box30300_5_gram35_leftRows.map Grid.ofRows
private theorem box30300_5_gram35_left_eq : splitChild? row30300Orientation.signs box30300_5_gram35_run0 0 0 5 6 (73128982880327) false = box30300_5_gram35_left := by decide +kernel

private def box30300_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram35_run0 0 0 5 6 (73128982880327) true).map Grid.toRows)
private def box30300_5_gram35_right : Option (Grid 12) := box30300_5_gram35_rightRows.map Grid.ofRows
private theorem box30300_5_gram35_right_eq : splitChild? row30300Orientation.signs box30300_5_gram35_run0 0 0 5 6 (73128982880327) true = box30300_5_gram35_right := by decide +kernel

private def box30300_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram35_left.bind (run row30300Orientation.signs 26 0x6583856353626352321053a8a3b7b38563853165ba6153613120321053a8b59831a6a195a985a685b16521656194986485649654))).map Grid.toRows)
private def box30300_5_gram36_run0 : Option (Grid 12) := box30300_5_gram36_run0Rows.map Grid.ofRows
private theorem box30300_5_gram36_run0_eq : (box30300_5_gram35_left.bind (run row30300Orientation.signs 26 0x6583856353626352321053a8a3b7b38563853165ba6153613120321053a8b59831a6a195a985a685b16521656194986485649654)) = box30300_5_gram36_run0 := by decide +kernel

private theorem box30300_5_gram36_run : box30300_5_gram35_left.bind (run row30300Orientation.signs 26 0x6583856353626352321053a8a3b7b38563853165ba6153613120321053a8b59831a6a195a985a685b16521656194986485649654) = box30300_5_gram36_run0 :=
  box30300_5_gram36_run0_eq

def box30300_5_gram36 : Tree 12 := .close 26 0x6583856353626352321053a8a3b7b38563853165ba6153613120321053a8b59831a6a195a985a685b16521656194986485649654
private theorem box30300_5_gram36_checked : box30300_5_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram36_run (by decide +kernel)

private def box30300_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram35_right.bind (run row30300Orientation.signs 25 0x76a174b9b3a797b571a575ba7063605253a1ba61b361a3615021312093b853a8b5984265b1652165619498648564a6549654))).map Grid.toRows)
private def box30300_5_gram37_run0 : Option (Grid 12) := box30300_5_gram37_run0Rows.map Grid.ofRows
private theorem box30300_5_gram37_run0_eq : (box30300_5_gram35_right.bind (run row30300Orientation.signs 25 0x76a174b9b3a797b571a575ba7063605253a1ba61b361a3615021312093b853a8b5984265b1652165619498648564a6549654)) = box30300_5_gram37_run0 := by decide +kernel

private theorem box30300_5_gram37_run : box30300_5_gram35_right.bind (run row30300Orientation.signs 25 0x76a174b9b3a797b571a575ba7063605253a1ba61b361a3615021312093b853a8b5984265b1652165619498648564a6549654) = box30300_5_gram37_run0 :=
  box30300_5_gram37_run0_eq

private def box30300_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram37_run0 0 0 4 5 (106649621898197) false).map Grid.toRows)
private def box30300_5_gram37_left : Option (Grid 12) := box30300_5_gram37_leftRows.map Grid.ofRows
private theorem box30300_5_gram37_left_eq : splitChild? row30300Orientation.signs box30300_5_gram37_run0 0 0 4 5 (106649621898197) false = box30300_5_gram37_left := by decide +kernel

private def box30300_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram37_run0 0 0 4 5 (106649621898197) true).map Grid.toRows)
private def box30300_5_gram37_right : Option (Grid 12) := box30300_5_gram37_rightRows.map Grid.ofRows
private theorem box30300_5_gram37_right_eq : splitChild? row30300Orientation.signs box30300_5_gram37_run0 0 0 4 5 (106649621898197) true = box30300_5_gram37_right := by decide +kernel

private def box30300_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram37_left.bind (run row30300Orientation.signs 13 0x856353626352321053a831a6a195a985a6856194856496549154))).map Grid.toRows)
private def box30300_5_gram38_run0 : Option (Grid 12) := box30300_5_gram38_run0Rows.map Grid.ofRows
private theorem box30300_5_gram38_run0_eq : (box30300_5_gram37_left.bind (run row30300Orientation.signs 13 0x856353626352321053a831a6a195a985a6856194856496549154)) = box30300_5_gram38_run0 := by decide +kernel

private theorem box30300_5_gram38_run : box30300_5_gram37_left.bind (run row30300Orientation.signs 13 0x856353626352321053a831a6a195a985a6856194856496549154) = box30300_5_gram38_run0 :=
  box30300_5_gram38_run0_eq

def box30300_5_gram38 : Tree 12 := .close 13 0x856353626352321053a831a6a195a985a6856194856496549154
private theorem box30300_5_gram38_checked : box30300_5_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram38_run (by decide +kernel)

private def box30300_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram37_right.bind (run row30300Orientation.signs 27 0x93b7b3a7b38597329761a3619361536171303120321053a8b59893b771a5a195a6853165216572a46194219485649654a25492549154))).map Grid.toRows)
private def box30300_5_gram39_run0 : Option (Grid 12) := box30300_5_gram39_run0Rows.map Grid.ofRows
private theorem box30300_5_gram39_run0_eq : (box30300_5_gram37_right.bind (run row30300Orientation.signs 27 0x93b7b3a7b38597329761a3619361536171303120321053a8b59893b771a5a195a6853165216572a46194219485649654a25492549154)) = box30300_5_gram39_run0 := by decide +kernel

private theorem box30300_5_gram39_run : box30300_5_gram37_right.bind (run row30300Orientation.signs 27 0x93b7b3a7b38597329761a3619361536171303120321053a8b59893b771a5a195a6853165216572a46194219485649654a25492549154) = box30300_5_gram39_run0 :=
  box30300_5_gram39_run0_eq

def box30300_5_gram39 : Tree 12 := .close 27 0x93b7b3a7b38597329761a3619361536171303120321053a8b59893b771a5a195a6853165216572a46194219485649654a25492549154
private theorem box30300_5_gram39_checked : box30300_5_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram39_run (by decide +kernel)

def box30300_5_gram37 : Tree 12 := .split 25 0x76a174b9b3a797b571a575ba7063605253a1ba61b361a3615021312093b853a8b5984265b1652165619498648564a6549654 4 5 (106649621898197) box30300_5_gram38 box30300_5_gram39
private theorem box30300_5_gram37_checked : box30300_5_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram37_run box30300_5_gram37_left_eq box30300_5_gram37_right_eq box30300_5_gram38_checked box30300_5_gram39_checked

def box30300_5_gram35 : Tree 12 := .split 18 0xa361a941a195a6b1a941a195a954a941a195b1949651a9413120b4652165a95491546154 5 6 (73128982880327) box30300_5_gram36 box30300_5_gram37
private theorem box30300_5_gram35_checked : box30300_5_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram35_run box30300_5_gram35_left_eq box30300_5_gram35_right_eq box30300_5_gram36_checked box30300_5_gram37_checked

def box30300_5_gram31 : Tree 12 := .split 0 0x0 4 5 (100805217387496) box30300_5_gram32 box30300_5_gram35
private theorem box30300_5_gram31_checked : box30300_5_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram31_run box30300_5_gram31_left_eq box30300_5_gram31_right_eq box30300_5_gram32_checked box30300_5_gram35_checked

private theorem box30300_5_gram40_run : box30300_5_gram30_right.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram30_right :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram30_right

private def box30300_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram30_right 0 0 4 5 (100805217387496) false).map Grid.toRows)
private def box30300_5_gram40_left : Option (Grid 12) := box30300_5_gram40_leftRows.map Grid.ofRows
private theorem box30300_5_gram40_left_eq : splitChild? row30300Orientation.signs box30300_5_gram30_right 0 0 4 5 (100805217387496) false = box30300_5_gram40_left := by decide +kernel

private def box30300_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram30_right 0 0 4 5 (100805217387496) true).map Grid.toRows)
private def box30300_5_gram40_right : Option (Grid 12) := box30300_5_gram40_rightRows.map Grid.ofRows
private theorem box30300_5_gram40_right_eq : splitChild? row30300Orientation.signs box30300_5_gram30_right 0 0 4 5 (100805217387496) true = box30300_5_gram40_right := by decide +kernel

private def box30300_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram40_left.bind (run row30300Orientation.signs 5 0xa361a195a954a9419154))).map Grid.toRows)
private def box30300_5_gram41_run0 : Option (Grid 12) := box30300_5_gram41_run0Rows.map Grid.ofRows
private theorem box30300_5_gram41_run0_eq : (box30300_5_gram40_left.bind (run row30300Orientation.signs 5 0xa361a195a954a9419154)) = box30300_5_gram41_run0 := by decide +kernel

private theorem box30300_5_gram41_run : box30300_5_gram40_left.bind (run row30300Orientation.signs 5 0xa361a195a954a9419154) = box30300_5_gram41_run0 :=
  box30300_5_gram41_run0_eq

private def box30300_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram41_run0 0 0 5 6 (94787154337384) false).map Grid.toRows)
private def box30300_5_gram41_left : Option (Grid 12) := box30300_5_gram41_leftRows.map Grid.ofRows
private theorem box30300_5_gram41_left_eq : splitChild? row30300Orientation.signs box30300_5_gram41_run0 0 0 5 6 (94787154337384) false = box30300_5_gram41_left := by decide +kernel

private def box30300_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram41_run0 0 0 5 6 (94787154337384) true).map Grid.toRows)
private def box30300_5_gram41_right : Option (Grid 12) := box30300_5_gram41_rightRows.map Grid.ofRows
private theorem box30300_5_gram41_right_eq : splitChild? row30300Orientation.signs box30300_5_gram41_run0 0 0 5 6 (94787154337384) true = box30300_5_gram41_right := by decide +kernel

private def box30300_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram41_left.bind (run row30300Orientation.signs 32 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210b3853165a2434382536263523210436531655361531053a8b598938631652165619498649654a25453a1a36196515021312053a8a68582654265216585646154))).map Grid.toRows)
private def box30300_5_gram42_run0 : Option (Grid 12) := box30300_5_gram42_run0Rows.map Grid.ofRows
private theorem box30300_5_gram42_run0_eq : (box30300_5_gram41_left.bind (run row30300Orientation.signs 32 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210b3853165a2434382536263523210436531655361531053a8b598938631652165619498649654a25453a1a36196515021312053a8a68582654265216585646154)) = box30300_5_gram42_run0 := by decide +kernel

private def box30300_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram42_run0.bind (run row30300Orientation.signs 32 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210))).map Grid.toRows)
private def box30300_5_gram42_run32 : Option (Grid 12) := box30300_5_gram42_run32Rows.map Grid.ofRows
private theorem box30300_5_gram42_run32_eq : (box30300_5_gram42_run0.bind (run row30300Orientation.signs 32 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210)) = box30300_5_gram42_run32 := by decide +kernel

private def box30300_5_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram42_run32.bind (run row30300Orientation.signs 2 0x539893b7))).map Grid.toRows)
private def box30300_5_gram42_run64 : Option (Grid 12) := box30300_5_gram42_run64Rows.map Grid.ofRows
private theorem box30300_5_gram42_run64_eq : (box30300_5_gram42_run32.bind (run row30300Orientation.signs 2 0x539893b7)) = box30300_5_gram42_run64 := by decide +kernel

private theorem box30300_5_gram42_run : box30300_5_gram41_left.bind (run row30300Orientation.signs 66 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210b3853165a2434382536263523210436531655361531053a8b598938631652165619498649654a25453a1a36196515021312053a8a68582654265216585646154) = box30300_5_gram42_run64 :=
  run_from_eq row30300Orientation.signs 32 34 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210b3853165a2434382536263523210436531655361531053a8b598938631652165619498649654a25453a1a36196515021312053a8a68582654265216585646154 box30300_5_gram42_run0_eq (run_from_eq row30300Orientation.signs 32 2 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210 box30300_5_gram42_run32_eq (box30300_5_gram42_run64_eq))

def box30300_5_gram42 : Tree 12 := .close 66 0x539893b797a5b38575b3756353626352934276a1321063a8b3a7b385a3653165ba737163a6535362635276a1321063a8b3a73165ba737163a6535362a6526352a3423210b3853165a2434382536263523210436531655361531053a8b598938631652165619498649654a25453a1a36196515021312053a8a68582654265216585646154
private theorem box30300_5_gram42_checked : box30300_5_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram42_run (by decide +kernel)

private def box30300_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram41_right.bind (run row30300Orientation.signs 12 0xa6b1b36131208196b194b298b465826521658564a6549654))).map Grid.toRows)
private def box30300_5_gram43_run0 : Option (Grid 12) := box30300_5_gram43_run0Rows.map Grid.ofRows
private theorem box30300_5_gram43_run0_eq : (box30300_5_gram41_right.bind (run row30300Orientation.signs 12 0xa6b1b36131208196b194b298b465826521658564a6549654)) = box30300_5_gram43_run0 := by decide +kernel

private theorem box30300_5_gram43_run : box30300_5_gram41_right.bind (run row30300Orientation.signs 12 0xa6b1b36131208196b194b298b465826521658564a6549654) = box30300_5_gram43_run0 :=
  box30300_5_gram43_run0_eq

private def box30300_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram43_run0 0 0 4 5 (94960812876795) false).map Grid.toRows)
private def box30300_5_gram43_left : Option (Grid 12) := box30300_5_gram43_leftRows.map Grid.ofRows
private theorem box30300_5_gram43_left_eq : splitChild? row30300Orientation.signs box30300_5_gram43_run0 0 0 4 5 (94960812876795) false = box30300_5_gram43_left := by decide +kernel

private def box30300_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram43_run0 0 0 4 5 (94960812876795) true).map Grid.toRows)
private def box30300_5_gram43_right : Option (Grid 12) := box30300_5_gram43_rightRows.map Grid.ofRows
private theorem box30300_5_gram43_right_eq : splitChild? row30300Orientation.signs box30300_5_gram43_run0 0 0 4 5 (94960812876795) true = box30300_5_gram43_right := by decide +kernel

private def box30300_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram43_left.bind (run row30300Orientation.signs 32 0x93b797329361312032103298319893b7b3a7b385a3655362321072a897b53165536175ba63a853a8b598539898649654a25492548154a6b1ba61a36193619651312093b8a195826542652165b1948564a95491546154))).map Grid.toRows)
private def box30300_5_gram44_run0 : Option (Grid 12) := box30300_5_gram44_run0Rows.map Grid.ofRows
private theorem box30300_5_gram44_run0_eq : (box30300_5_gram43_left.bind (run row30300Orientation.signs 32 0x93b797329361312032103298319893b7b3a7b385a3655362321072a897b53165536175ba63a853a8b598539898649654a25492548154a6b1ba61a36193619651312093b8a195826542652165b1948564a95491546154)) = box30300_5_gram44_run0 := by decide +kernel

private def box30300_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram44_run0.bind (run row30300Orientation.signs 11 0x93b797329361312032103298319893b7b3a7b385a365))).map Grid.toRows)
private def box30300_5_gram44_run32 : Option (Grid 12) := box30300_5_gram44_run32Rows.map Grid.ofRows
private theorem box30300_5_gram44_run32_eq : (box30300_5_gram44_run0.bind (run row30300Orientation.signs 11 0x93b797329361312032103298319893b7b3a7b385a365)) = box30300_5_gram44_run32 := by decide +kernel

private theorem box30300_5_gram44_run : box30300_5_gram43_left.bind (run row30300Orientation.signs 43 0x93b797329361312032103298319893b7b3a7b385a3655362321072a897b53165536175ba63a853a8b598539898649654a25492548154a6b1ba61a36193619651312093b8a195826542652165b1948564a95491546154) = box30300_5_gram44_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x93b797329361312032103298319893b7b3a7b385a3655362321072a897b53165536175ba63a853a8b598539898649654a25492548154a6b1ba61a36193619651312093b8a195826542652165b1948564a95491546154 box30300_5_gram44_run0_eq (box30300_5_gram44_run32_eq)

def box30300_5_gram44 : Tree 12 := .close 43 0x93b797329361312032103298319893b7b3a7b385a3655362321072a897b53165536175ba63a853a8b598539898649654a25492548154a6b1ba61a36193619651312093b8a195826542652165b1948564a95491546154
private theorem box30300_5_gram44_checked : box30300_5_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram44_run (by decide +kernel)

private def box30300_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram43_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6a1957465216575a4b594b1946184b86498548154a6b1ba61a361a941312093b8a195b4657465b26582652165b594b19461848564a954a6549654a25491548154))).map Grid.toRows)
private def box30300_5_gram45_run0 : Option (Grid 12) := box30300_5_gram45_run0Rows.map Grid.ofRows
private theorem box30300_5_gram45_run0_eq : (box30300_5_gram43_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6a1957465216575a4b594b1946184b86498548154a6b1ba61a361a941312093b8a195b4657465b26582652165b594b19461848564a954a6549654a25491548154)) = box30300_5_gram45_run0 := by decide +kernel

private def box30300_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram45_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6))).map Grid.toRows)
private def box30300_5_gram45_run32 : Option (Grid 12) := box30300_5_gram45_run32Rows.map Grid.ofRows
private theorem box30300_5_gram45_run32_eq : (box30300_5_gram45_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6)) = box30300_5_gram45_run32 := by decide +kernel

private def box30300_5_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram45_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b5))).map Grid.toRows)
private def box30300_5_gram45_run64 : Option (Grid 12) := box30300_5_gram45_run64Rows.map Grid.ofRows
private theorem box30300_5_gram45_run64_eq : (box30300_5_gram45_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b5)) = box30300_5_gram45_run64 := by decide +kernel

private def box30300_5_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram45_run64.bind (run row30300Orientation.signs 14 0x9321213031203298319893b7b3a7a39553629732b36193615361a941))).map Grid.toRows)
private def box30300_5_gram45_run96 : Option (Grid 12) := box30300_5_gram45_run96Rows.map Grid.ofRows
private theorem box30300_5_gram45_run96_eq : (box30300_5_gram45_run64.bind (run row30300Orientation.signs 14 0x9321213031203298319893b7b3a7a39553629732b36193615361a941)) = box30300_5_gram45_run96 := by decide +kernel

private theorem box30300_5_gram45_run : box30300_5_gram43_right.bind (run row30300Orientation.signs 110 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6a1957465216575a4b594b1946184b86498548154a6b1ba61a361a941312093b8a195b4657465b26582652165b594b19461848564a954a6549654a25491548154) = box30300_5_gram45_run96 :=
  run_from_eq row30300Orientation.signs 32 78 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6a1957465216575a4b594b1946184b86498548154a6b1ba61a361a941312093b8a195b4657465b26582652165b594b19461848564a954a6549654a25491548154 box30300_5_gram45_run0_eq (run_from_eq row30300Orientation.signs 32 46 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6 box30300_5_gram45_run32_eq (run_from_eq row30300Orientation.signs 32 14 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b5 box30300_5_gram45_run64_eq (box30300_5_gram45_run96_eq)))

def box30300_5_gram45 : Tree 12 := .close 110 0x9321213031203298319893b7b3a7a39553629732b36193615361a941321063a893b7b3a731967263a342a6b176a19761b3617130321093b7b3a73196709671a5a195438276a19761b361a3617130321063a893b7b3a73196709697b571a54392a6b176a1b361a361936190619051a94175ba63a893b7b3a797b571a5a195a26575a492546052a6b1ba61b361a3615061a941312075ba96b863a842b6a1957465216575a4b594b1946184b86498548154a6b1ba61a361a941312093b8a195b4657465b26582652165b594b19461848564a954a6549654a25491548154
private theorem box30300_5_gram45_checked : box30300_5_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram45_run (by decide +kernel)

def box30300_5_gram43 : Tree 12 := .split 12 0xa6b1b36131208196b194b298b465826521658564a6549654 4 5 (94960812876795) box30300_5_gram44 box30300_5_gram45
private theorem box30300_5_gram43_checked : box30300_5_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram43_run box30300_5_gram43_left_eq box30300_5_gram43_right_eq box30300_5_gram44_checked box30300_5_gram45_checked

def box30300_5_gram41 : Tree 12 := .split 5 0xa361a195a954a9419154 5 6 (94787154337384) box30300_5_gram42 box30300_5_gram43
private theorem box30300_5_gram41_checked : box30300_5_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram41_run box30300_5_gram41_left_eq box30300_5_gram41_right_eq box30300_5_gram42_checked box30300_5_gram43_checked

private def box30300_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram40_right.bind (run row30300Orientation.signs 29 0x71a5a36175baa195a6b1ba61a941a195a954a9413120a1952165b594b19461849051a9418196b286b46582658564a954a6549654915481545042))).map Grid.toRows)
private def box30300_5_gram46_run0 : Option (Grid 12) := box30300_5_gram46_run0Rows.map Grid.ofRows
private theorem box30300_5_gram46_run0_eq : (box30300_5_gram40_right.bind (run row30300Orientation.signs 29 0x71a5a36175baa195a6b1ba61a941a195a954a9413120a1952165b594b19461849051a9418196b286b46582658564a954a6549654915481545042)) = box30300_5_gram46_run0 := by decide +kernel

private theorem box30300_5_gram46_run : box30300_5_gram40_right.bind (run row30300Orientation.signs 29 0x71a5a36175baa195a6b1ba61a941a195a954a9413120a1952165b594b19461849051a9418196b286b46582658564a954a6549654915481545042) = box30300_5_gram46_run0 :=
  box30300_5_gram46_run0_eq

private def box30300_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram46_run0 0 0 5 6 (94787154337384) false).map Grid.toRows)
private def box30300_5_gram46_left : Option (Grid 12) := box30300_5_gram46_leftRows.map Grid.ofRows
private theorem box30300_5_gram46_left_eq : splitChild? row30300Orientation.signs box30300_5_gram46_run0 0 0 5 6 (94787154337384) false = box30300_5_gram46_left := by decide +kernel

private def box30300_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram46_run0 0 0 5 6 (94787154337384) true).map Grid.toRows)
private def box30300_5_gram46_right : Option (Grid 12) := box30300_5_gram46_rightRows.map Grid.ofRows
private theorem box30300_5_gram46_right_eq : splitChild? row30300Orientation.signs box30300_5_gram46_run0 0 0 5 6 (94787154337384) true = box30300_5_gram46_right := by decide +kernel

private def box30300_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram46_left.bind (run row30300Orientation.signs 3 0x93b842b6b265))).map Grid.toRows)
private def box30300_5_gram47_run0 : Option (Grid 12) := box30300_5_gram47_run0Rows.map Grid.ofRows
private theorem box30300_5_gram47_run0_eq : (box30300_5_gram46_left.bind (run row30300Orientation.signs 3 0x93b842b6b265)) = box30300_5_gram47_run0 := by decide +kernel

private theorem box30300_5_gram47_run : box30300_5_gram46_left.bind (run row30300Orientation.signs 3 0x93b842b6b265) = box30300_5_gram47_run0 :=
  box30300_5_gram47_run0_eq

private def box30300_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram47_run0 0 0 4 5 (106649621898197) false).map Grid.toRows)
private def box30300_5_gram47_left : Option (Grid 12) := box30300_5_gram47_leftRows.map Grid.ofRows
private theorem box30300_5_gram47_left_eq : splitChild? row30300Orientation.signs box30300_5_gram47_run0 0 0 4 5 (106649621898197) false = box30300_5_gram47_left := by decide +kernel

private def box30300_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram47_run0 0 0 4 5 (106649621898197) true).map Grid.toRows)
private def box30300_5_gram47_right : Option (Grid 12) := box30300_5_gram47_rightRows.map Grid.ofRows
private theorem box30300_5_gram47_right_eq : splitChild? row30300Orientation.signs box30300_5_gram47_run0 0 0 4 5 (106649621898197) true = box30300_5_gram47_right := by decide +kernel

private def box30300_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram47_left.bind (run row30300Orientation.signs 32 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a19531652165619421949864965492548154706360525042a6b176a153a1ba61a36196514051a9415021312053a871a5a195826542652165b1948564a95491546154))).map Grid.toRows)
private def box30300_5_gram48_run0 : Option (Grid 12) := box30300_5_gram48_run0Rows.map Grid.ofRows
private theorem box30300_5_gram48_run0_eq : (box30300_5_gram47_left.bind (run row30300Orientation.signs 32 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a19531652165619421949864965492548154706360525042a6b176a153a1ba61a36196514051a9415021312053a871a5a195826542652165b1948564a95491546154)) = box30300_5_gram48_run0 := by decide +kernel

private def box30300_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram48_run0.bind (run row30300Orientation.signs 29 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a195))).map Grid.toRows)
private def box30300_5_gram48_run32 : Option (Grid 12) := box30300_5_gram48_run32Rows.map Grid.ofRows
private theorem box30300_5_gram48_run32_eq : (box30300_5_gram48_run0.bind (run row30300Orientation.signs 29 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a195)) = box30300_5_gram48_run32 := by decide +kernel

private theorem box30300_5_gram48_run : box30300_5_gram47_left.bind (run row30300Orientation.signs 61 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a19531652165619421949864965492548154706360525042a6b176a153a1ba61a36196514051a9415021312053a871a5a195826542652165b1948564a95491546154) = box30300_5_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 29 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a19531652165619421949864965492548154706360525042a6b176a153a1ba61a36196514051a9415021312053a871a5a195826542652165b1948564a95491546154 box30300_5_gram48_run0_eq (box30300_5_gram48_run32_eq)

def box30300_5_gram48 : Tree 12 := .close 61 0xa973a95353629761a361936171303120321053983298319893b7b3a7709697b571a5b385a361936153619051a9415021312075ba63a8b598a19531652165619421949864965492548154706360525042a6b176a153a1ba61a36196514051a9415021312053a871a5a195826542652165b1948564a95491546154
private theorem box30300_5_gram48_checked : box30300_5_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram48_run (by decide +kernel)

private def box30300_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram47_right.bind (run row30300Orientation.signs 32 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a797b571a5a1957465216575a4b594b1942194618498548154a6b1ba61a361a941a195b46574658265b19461848564a954a6549654a25492549154815460525342))).map Grid.toRows)
private def box30300_5_gram49_run0 : Option (Grid 12) := box30300_5_gram49_run0Rows.map Grid.ofRows
private theorem box30300_5_gram49_run0_eq : (box30300_5_gram47_right.bind (run row30300Orientation.signs 32 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a797b571a5a1957465216575a4b594b1942194618498548154a6b1ba61a361a941a195b46574658265b19461848564a954a6549654a25492549154815460525342)) = box30300_5_gram49_run0 := by decide +kernel

private def box30300_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram49_run0.bind (run row30300Orientation.signs 32 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a7))).map Grid.toRows)
private def box30300_5_gram49_run32 : Option (Grid 12) := box30300_5_gram49_run32Rows.map Grid.ofRows
private theorem box30300_5_gram49_run32_eq : (box30300_5_gram49_run0.bind (run row30300Orientation.signs 32 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a7)) = box30300_5_gram49_run32 := by decide +kernel

private def box30300_5_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram49_run32.bind (run row30300Orientation.signs 9 0x71b671966194769397637163965393825362))).map Grid.toRows)
private def box30300_5_gram49_run64 : Option (Grid 12) := box30300_5_gram49_run64Rows.map Grid.ofRows
private theorem box30300_5_gram49_run64_eq : (box30300_5_gram49_run32.bind (run row30300Orientation.signs 9 0x71b671966194769397637163965393825362)) = box30300_5_gram49_run64 := by decide +kernel

private theorem box30300_5_gram49_run : box30300_5_gram47_right.bind (run row30300Orientation.signs 73 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a797b571a5a1957465216575a4b594b1942194618498548154a6b1ba61a361a941a195b46574658265b19461848564a954a6549654a25492549154815460525342) = box30300_5_gram49_run64 :=
  run_from_eq row30300Orientation.signs 32 41 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a797b571a5a1957465216575a4b594b1942194618498548154a6b1ba61a361a941a195b46574658265b19461848564a954a6549654a25492549154815460525342 box30300_5_gram49_run0_eq (run_from_eq row30300Orientation.signs 32 9 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a7 box30300_5_gram49_run32_eq (box30300_5_gram49_run64_eq))

def box30300_5_gram49 : Tree 12 := .close 73 0x71b67196619476939763716396539382536276b197617130321063a85398319893b7b3a73196709697b592a571a5a195a26575a49042a6b176a1b361a36193614051a94190215021312075ba63a8b59893a797b571a5a1957465216575a4b594b1942194618498548154a6b1ba61a361a941a195b46574658265b19461848564a954a6549654a25492549154815460525342
private theorem box30300_5_gram49_checked : box30300_5_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram49_run (by decide +kernel)

def box30300_5_gram47 : Tree 12 := .split 3 0x93b842b6b265 4 5 (106649621898197) box30300_5_gram48 box30300_5_gram49
private theorem box30300_5_gram47_checked : box30300_5_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram47_run box30300_5_gram47_left_eq box30300_5_gram47_right_eq box30300_5_gram48_checked box30300_5_gram49_checked

private def box30300_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram46_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b36193619061312075ba96b863a893b7b37697b5216575a4b594b1946184b864815476a1b361a361312075ba93b863a853a8b598b46574658265b165216598648564a65496546052))).map Grid.toRows)
private def box30300_5_gram50_run0 : Option (Grid 12) := box30300_5_gram50_run0Rows.map Grid.ofRows
private theorem box30300_5_gram50_run0_eq : (box30300_5_gram46_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b36193619061312075ba96b863a893b7b37697b5216575a4b594b1946184b864815476a1b361a361312075ba93b863a853a8b598b46574658265b165216598648564a65496546052)) = box30300_5_gram50_run0 := by decide +kernel

private def box30300_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram50_run0.bind (run row30300Orientation.signs 25 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b361936190613120))).map Grid.toRows)
private def box30300_5_gram50_run32 : Option (Grid 12) := box30300_5_gram50_run32Rows.map Grid.ofRows
private theorem box30300_5_gram50_run32_eq : (box30300_5_gram50_run0.bind (run row30300Orientation.signs 25 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b361936190613120)) = box30300_5_gram50_run32 := by decide +kernel

private theorem box30300_5_gram50_run : box30300_5_gram46_right.bind (run row30300Orientation.signs 57 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b36193619061312075ba96b863a893b7b37697b5216575a4b594b1946184b864815476a1b361a361312075ba93b863a853a8b598b46574658265b165216598648564a65496546052) = box30300_5_gram50_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b36193619061312075ba96b863a893b7b37697b5216575a4b594b1946184b864815476a1b361a361312075ba93b863a853a8b598b46574658265b165216598648564a65496546052 box30300_5_gram50_run0_eq (box30300_5_gram50_run32_eq)

def box30300_5_gram50 : Tree 12 := .close 57 0x93b7b3a7b3a5a365935497634382536276b197617130321063a893b731967096b37671a5a6b176a1ba61b36193619061312075ba96b863a893b7b37697b5216575a4b594b1946184b864815476a1b361a361312075ba93b863a853a8b598b46574658265b165216598648564a65496546052
private theorem box30300_5_gram50_checked : box30300_5_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram50_run (by decide +kernel)

def box30300_5_gram46 : Tree 12 := .split 29 0x71a5a36175baa195a6b1ba61a941a195a954a9413120a1952165b594b19461849051a9418196b286b46582658564a954a6549654915481545042 5 6 (94787154337384) box30300_5_gram47 box30300_5_gram50
private theorem box30300_5_gram46_checked : box30300_5_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram46_run box30300_5_gram46_left_eq box30300_5_gram46_right_eq box30300_5_gram47_checked box30300_5_gram50_checked

def box30300_5_gram40 : Tree 12 := .split 0 0x0 4 5 (100805217387496) box30300_5_gram41 box30300_5_gram46
private theorem box30300_5_gram40_checked : box30300_5_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram40_run box30300_5_gram40_left_eq box30300_5_gram40_right_eq box30300_5_gram41_checked box30300_5_gram46_checked

def box30300_5_gram30 : Tree 12 := .split 2 0x21949154 5 6 (83958068608856) box30300_5_gram31 box30300_5_gram40
theorem box30300_5_gram30_checked : box30300_5_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram30_run box30300_5_gram30_left_eq box30300_5_gram30_right_eq box30300_5_gram31_checked box30300_5_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
