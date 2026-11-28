module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

/-! # Gram checks for row 30300 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram26_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_10_gram27_run0 : Option (Grid 12) := box30300_10_gram27_run0Rows.map Grid.ofRows
private theorem box30300_10_gram27_run0_eq : (box30300_10_gram26_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_10_gram27_run0 := by decide +kernel

private theorem box30300_10_gram27_run : box30300_10_gram26_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_10_gram27_run0 :=
  box30300_10_gram27_run0_eq

private def box30300_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram27_run0 0 0 5 6 (85943371418467) false).map Grid.toRows)
private def box30300_10_gram27_left : Option (Grid 12) := box30300_10_gram27_leftRows.map Grid.ofRows
private theorem box30300_10_gram27_left_eq : splitChild? row30300Orientation.signs box30300_10_gram27_run0 0 0 5 6 (85943371418467) false = box30300_10_gram27_left := by decide +kernel

private def box30300_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram27_run0 0 0 5 6 (85943371418467) true).map Grid.toRows)
private def box30300_10_gram27_right : Option (Grid 12) := box30300_10_gram27_rightRows.map Grid.ofRows
private theorem box30300_10_gram27_right_eq : splitChild? row30300Orientation.signs box30300_10_gram27_run0 0 0 5 6 (85943371418467) true = box30300_10_gram27_right := by decide +kernel

private theorem box30300_10_gram28_run : box30300_10_gram27_left.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram27_left :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram27_left

private def box30300_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram27_left 0 0 4 5 (80514211819335) false).map Grid.toRows)
private def box30300_10_gram28_left : Option (Grid 12) := box30300_10_gram28_leftRows.map Grid.ofRows
private theorem box30300_10_gram28_left_eq : splitChild? row30300Orientation.signs box30300_10_gram27_left 0 0 4 5 (80514211819335) false = box30300_10_gram28_left := by decide +kernel

private def box30300_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram27_left 0 0 4 5 (80514211819335) true).map Grid.toRows)
private def box30300_10_gram28_right : Option (Grid 12) := box30300_10_gram28_rightRows.map Grid.ofRows
private theorem box30300_10_gram28_right_eq : splitChild? row30300Orientation.signs box30300_10_gram27_left 0 0 4 5 (80514211819335) true = box30300_10_gram28_right := by decide +kernel

private def box30300_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram28_left.bind (run row30300Orientation.signs 15 0x5361a1953165a95453a8a9649654a36196513120a6852165856491546154))).map Grid.toRows)
private def box30300_10_gram29_run0 : Option (Grid 12) := box30300_10_gram29_run0Rows.map Grid.ofRows
private theorem box30300_10_gram29_run0_eq : (box30300_10_gram28_left.bind (run row30300Orientation.signs 15 0x5361a1953165a95453a8a9649654a36196513120a6852165856491546154)) = box30300_10_gram29_run0 := by decide +kernel

private theorem box30300_10_gram29_run : box30300_10_gram28_left.bind (run row30300Orientation.signs 15 0x5361a1953165a95453a8a9649654a36196513120a6852165856491546154) = box30300_10_gram29_run0 :=
  box30300_10_gram29_run0_eq

private def box30300_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram29_run0 0 0 5 6 (75687095992764) false).map Grid.toRows)
private def box30300_10_gram29_left : Option (Grid 12) := box30300_10_gram29_leftRows.map Grid.ofRows
private theorem box30300_10_gram29_left_eq : splitChild? row30300Orientation.signs box30300_10_gram29_run0 0 0 5 6 (75687095992764) false = box30300_10_gram29_left := by decide +kernel

private def box30300_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram29_run0 0 0 5 6 (75687095992764) true).map Grid.toRows)
private def box30300_10_gram29_right : Option (Grid 12) := box30300_10_gram29_rightRows.map Grid.ofRows
private theorem box30300_10_gram29_right_eq : splitChild? row30300Orientation.signs box30300_10_gram29_run0 0 0 5 6 (75687095992764) true = box30300_10_gram29_right := by decide +kernel

private def box30300_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram29_left.bind (run row30300Orientation.signs 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194986485649654))).map Grid.toRows)
private def box30300_10_gram30_run0 : Option (Grid 12) := box30300_10_gram30_run0Rows.map Grid.ofRows
private theorem box30300_10_gram30_run0_eq : (box30300_10_gram29_left.bind (run row30300Orientation.signs 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194986485649654)) = box30300_10_gram30_run0 := by decide +kernel

private theorem box30300_10_gram30_run : box30300_10_gram29_left.bind (run row30300Orientation.signs 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194986485649654) = box30300_10_gram30_run0 :=
  box30300_10_gram30_run0_eq

def box30300_10_gram30 : Tree 12 := .close 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194986485649654
private theorem box30300_10_gram30_checked : box30300_10_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram30_run (by decide +kernel)

private def box30300_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram29_right.bind (run row30300Orientation.signs 26 0xa653536263526532321053a8a3b7a365316553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654))).map Grid.toRows)
private def box30300_10_gram31_run0 : Option (Grid 12) := box30300_10_gram31_run0Rows.map Grid.ofRows
private theorem box30300_10_gram31_run0_eq : (box30300_10_gram29_right.bind (run row30300Orientation.signs 26 0xa653536263526532321053a8a3b7a365316553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654)) = box30300_10_gram31_run0 := by decide +kernel

private theorem box30300_10_gram31_run : box30300_10_gram29_right.bind (run row30300Orientation.signs 26 0xa653536263526532321053a8a3b7a365316553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654) = box30300_10_gram31_run0 :=
  box30300_10_gram31_run0_eq

def box30300_10_gram31 : Tree 12 := .close 26 0xa653536263526532321053a8a3b7a365316553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654
private theorem box30300_10_gram31_checked : box30300_10_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram31_run (by decide +kernel)

def box30300_10_gram29 : Tree 12 := .split 15 0x5361a1953165a95453a8a9649654a36196513120a6852165856491546154 5 6 (75687095992764) box30300_10_gram30 box30300_10_gram31
private theorem box30300_10_gram29_checked : box30300_10_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram29_run box30300_10_gram29_left_eq box30300_10_gram29_right_eq box30300_10_gram30_checked box30300_10_gram31_checked

private def box30300_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram28_right.bind (run row30300Orientation.signs 13 0x53a8a3613120b19831a65386a685816521658564a95491546154))).map Grid.toRows)
private def box30300_10_gram32_run0 : Option (Grid 12) := box30300_10_gram32_run0Rows.map Grid.ofRows
private theorem box30300_10_gram32_run0_eq : (box30300_10_gram28_right.bind (run row30300Orientation.signs 13 0x53a8a3613120b19831a65386a685816521658564a95491546154)) = box30300_10_gram32_run0 := by decide +kernel

private theorem box30300_10_gram32_run : box30300_10_gram28_right.bind (run row30300Orientation.signs 13 0x53a8a3613120b19831a65386a685816521658564a95491546154) = box30300_10_gram32_run0 :=
  box30300_10_gram32_run0_eq

private def box30300_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram32_run0 0 0 5 6 (75687095992764) false).map Grid.toRows)
private def box30300_10_gram32_left : Option (Grid 12) := box30300_10_gram32_leftRows.map Grid.ofRows
private theorem box30300_10_gram32_left_eq : splitChild? row30300Orientation.signs box30300_10_gram32_run0 0 0 5 6 (75687095992764) false = box30300_10_gram32_left := by decide +kernel

private def box30300_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram32_run0 0 0 5 6 (75687095992764) true).map Grid.toRows)
private def box30300_10_gram32_right : Option (Grid 12) := box30300_10_gram32_rightRows.map Grid.ofRows
private theorem box30300_10_gram32_right_eq : splitChild? row30300Orientation.signs box30300_10_gram32_run0 0 0 5 6 (75687095992764) true = box30300_10_gram32_right := by decide +kernel

private def box30300_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram32_left.bind (run row30300Orientation.signs 27 0x628382636352321053a8a3b73165ba61b361a3615361312053a8b196a195a985a6858265b165316521656194a96498648564a6549654))).map Grid.toRows)
private def box30300_10_gram33_run0 : Option (Grid 12) := box30300_10_gram33_run0Rows.map Grid.ofRows
private theorem box30300_10_gram33_run0_eq : (box30300_10_gram32_left.bind (run row30300Orientation.signs 27 0x628382636352321053a8a3b73165ba61b361a3615361312053a8b196a195a985a6858265b165316521656194a96498648564a6549654)) = box30300_10_gram33_run0 := by decide +kernel

private theorem box30300_10_gram33_run : box30300_10_gram32_left.bind (run row30300Orientation.signs 27 0x628382636352321053a8a3b73165ba61b361a3615361312053a8b196a195a985a6858265b165316521656194a96498648564a6549654) = box30300_10_gram33_run0 :=
  box30300_10_gram33_run0_eq

def box30300_10_gram33 : Tree 12 := .close 27 0x628382636352321053a8a3b73165ba61b361a3615361312053a8b196a195a985a6858265b165316521656194a96498648564a6549654
private theorem box30300_10_gram33_checked : box30300_10_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram33_run (by decide +kernel)

private def box30300_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram32_right.bind (run row30300Orientation.signs 26 0x63a5a6856385856465838563536263523210538663853165536263523210316553623120321053a83165216561948564a6549654))).map Grid.toRows)
private def box30300_10_gram34_run0 : Option (Grid 12) := box30300_10_gram34_run0Rows.map Grid.ofRows
private theorem box30300_10_gram34_run0_eq : (box30300_10_gram32_right.bind (run row30300Orientation.signs 26 0x63a5a6856385856465838563536263523210538663853165536263523210316553623120321053a83165216561948564a6549654)) = box30300_10_gram34_run0 := by decide +kernel

private theorem box30300_10_gram34_run : box30300_10_gram32_right.bind (run row30300Orientation.signs 26 0x63a5a6856385856465838563536263523210538663853165536263523210316553623120321053a83165216561948564a6549654) = box30300_10_gram34_run0 :=
  box30300_10_gram34_run0_eq

def box30300_10_gram34 : Tree 12 := .close 26 0x63a5a6856385856465838563536263523210538663853165536263523210316553623120321053a83165216561948564a6549654
private theorem box30300_10_gram34_checked : box30300_10_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram34_run (by decide +kernel)

def box30300_10_gram32 : Tree 12 := .split 13 0x53a8a3613120b19831a65386a685816521658564a95491546154 5 6 (75687095992764) box30300_10_gram33 box30300_10_gram34
private theorem box30300_10_gram32_checked : box30300_10_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram32_run box30300_10_gram32_left_eq box30300_10_gram32_right_eq box30300_10_gram33_checked box30300_10_gram34_checked

def box30300_10_gram28 : Tree 12 := .split 0 0x0 4 5 (80514211819335) box30300_10_gram29 box30300_10_gram32
private theorem box30300_10_gram28_checked : box30300_10_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram28_run box30300_10_gram28_left_eq box30300_10_gram28_right_eq box30300_10_gram29_checked box30300_10_gram32_checked

private theorem box30300_10_gram35_run : box30300_10_gram27_right.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram27_right :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram27_right

private def box30300_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram27_right 0 0 4 5 (80514211819335) false).map Grid.toRows)
private def box30300_10_gram35_left : Option (Grid 12) := box30300_10_gram35_leftRows.map Grid.ofRows
private theorem box30300_10_gram35_left_eq : splitChild? row30300Orientation.signs box30300_10_gram27_right 0 0 4 5 (80514211819335) false = box30300_10_gram35_left := by decide +kernel

private def box30300_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram27_right 0 0 4 5 (80514211819335) true).map Grid.toRows)
private def box30300_10_gram35_right : Option (Grid 12) := box30300_10_gram35_rightRows.map Grid.ofRows
private theorem box30300_10_gram35_right_eq : splitChild? row30300Orientation.signs box30300_10_gram27_right 0 0 4 5 (80514211819335) true = box30300_10_gram35_right := by decide +kernel

private def box30300_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram35_left.bind (run row30300Orientation.signs 6 0xa3613120a685216585646154))).map Grid.toRows)
private def box30300_10_gram36_run0 : Option (Grid 12) := box30300_10_gram36_run0Rows.map Grid.ofRows
private theorem box30300_10_gram36_run0_eq : (box30300_10_gram35_left.bind (run row30300Orientation.signs 6 0xa3613120a685216585646154)) = box30300_10_gram36_run0 := by decide +kernel

private theorem box30300_10_gram36_run : box30300_10_gram35_left.bind (run row30300Orientation.signs 6 0xa3613120a685216585646154) = box30300_10_gram36_run0 :=
  box30300_10_gram36_run0_eq

private def box30300_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram36_run0 0 0 5 6 (96199646844170) false).map Grid.toRows)
private def box30300_10_gram36_left : Option (Grid 12) := box30300_10_gram36_leftRows.map Grid.ofRows
private theorem box30300_10_gram36_left_eq : splitChild? row30300Orientation.signs box30300_10_gram36_run0 0 0 5 6 (96199646844170) false = box30300_10_gram36_left := by decide +kernel

private def box30300_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram36_run0 0 0 5 6 (96199646844170) true).map Grid.toRows)
private def box30300_10_gram36_right : Option (Grid 12) := box30300_10_gram36_rightRows.map Grid.ofRows
private theorem box30300_10_gram36_right_eq : splitChild? row30300Orientation.signs box30300_10_gram36_run0 0 0 5 6 (96199646844170) true = box30300_10_gram36_right := by decide +kernel

private def box30300_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram36_left.bind (run row30300Orientation.signs 20 0x8563536263523210538631656352321053a8a365316553623120321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_10_gram37_run0 : Option (Grid 12) := box30300_10_gram37_run0Rows.map Grid.ofRows
private theorem box30300_10_gram37_run0_eq : (box30300_10_gram36_left.bind (run row30300Orientation.signs 20 0x8563536263523210538631656352321053a8a365316553623120321053a831a6a685216585646154)) = box30300_10_gram37_run0 := by decide +kernel

private theorem box30300_10_gram37_run : box30300_10_gram36_left.bind (run row30300Orientation.signs 20 0x8563536263523210538631656352321053a8a365316553623120321053a831a6a685216585646154) = box30300_10_gram37_run0 :=
  box30300_10_gram37_run0_eq

def box30300_10_gram37 : Tree 12 := .close 20 0x8563536263523210538631656352321053a8a365316553623120321053a831a6a685216585646154
private theorem box30300_10_gram37_checked : box30300_10_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram37_run (by decide +kernel)

private def box30300_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram36_right.bind (run row30300Orientation.signs 17 0x53623210316553a85398a961a3619361312093b831a6a68521659864856496546154))).map Grid.toRows)
private def box30300_10_gram38_run0 : Option (Grid 12) := box30300_10_gram38_run0Rows.map Grid.ofRows
private theorem box30300_10_gram38_run0_eq : (box30300_10_gram36_right.bind (run row30300Orientation.signs 17 0x53623210316553a85398a961a3619361312093b831a6a68521659864856496546154)) = box30300_10_gram38_run0 := by decide +kernel

private theorem box30300_10_gram38_run : box30300_10_gram36_right.bind (run row30300Orientation.signs 17 0x53623210316553a85398a961a3619361312093b831a6a68521659864856496546154) = box30300_10_gram38_run0 :=
  box30300_10_gram38_run0_eq

private def box30300_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram38_run0 0 0 4 5 (74903362523826) false).map Grid.toRows)
private def box30300_10_gram38_left : Option (Grid 12) := box30300_10_gram38_leftRows.map Grid.ofRows
private theorem box30300_10_gram38_left_eq : splitChild? row30300Orientation.signs box30300_10_gram38_run0 0 0 4 5 (74903362523826) false = box30300_10_gram38_left := by decide +kernel

private def box30300_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram38_run0 0 0 4 5 (74903362523826) true).map Grid.toRows)
private def box30300_10_gram38_right : Option (Grid 12) := box30300_10_gram38_rightRows.map Grid.ofRows
private theorem box30300_10_gram38_right_eq : splitChild? row30300Orientation.signs box30300_10_gram38_run0 0 0 4 5 (74903362523826) true = box30300_10_gram38_right := by decide +kernel

private def box30300_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram38_left.bind (run row30300Orientation.signs 17 0x8643438263524352321053a831a6a195a68543658265426521658564a954a6546154))).map Grid.toRows)
private def box30300_10_gram39_run0 : Option (Grid 12) := box30300_10_gram39_run0Rows.map Grid.ofRows
private theorem box30300_10_gram39_run0_eq : (box30300_10_gram38_left.bind (run row30300Orientation.signs 17 0x8643438263524352321053a831a6a195a68543658265426521658564a954a6546154)) = box30300_10_gram39_run0 := by decide +kernel

private theorem box30300_10_gram39_run : box30300_10_gram38_left.bind (run row30300Orientation.signs 17 0x8643438263524352321053a831a6a195a68543658265426521658564a954a6546154) = box30300_10_gram39_run0 :=
  box30300_10_gram39_run0_eq

def box30300_10_gram39 : Tree 12 := .close 17 0x8643438263524352321053a831a6a195a68543658265426521658564a954a6546154
private theorem box30300_10_gram39_checked : box30300_10_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram39_run (by decide +kernel)

private def box30300_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram38_right.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585646154))).map Grid.toRows)
private def box30300_10_gram40_run0 : Option (Grid 12) := box30300_10_gram40_run0Rows.map Grid.ofRows
private theorem box30300_10_gram40_run0_eq : (box30300_10_gram38_right.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585646154)) = box30300_10_gram40_run0 := by decide +kernel

private theorem box30300_10_gram40_run : box30300_10_gram38_right.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585646154) = box30300_10_gram40_run0 :=
  box30300_10_gram40_run0_eq

def box30300_10_gram40 : Tree 12 := .close 9 0x856353626352321053a83165216585646154
private theorem box30300_10_gram40_checked : box30300_10_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram40_run (by decide +kernel)

def box30300_10_gram38 : Tree 12 := .split 17 0x53623210316553a85398a961a3619361312093b831a6a68521659864856496546154 4 5 (74903362523826) box30300_10_gram39 box30300_10_gram40
private theorem box30300_10_gram38_checked : box30300_10_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram38_run box30300_10_gram38_left_eq box30300_10_gram38_right_eq box30300_10_gram39_checked box30300_10_gram40_checked

def box30300_10_gram36 : Tree 12 := .split 6 0xa3613120a685216585646154 5 6 (96199646844170) box30300_10_gram37 box30300_10_gram38
private theorem box30300_10_gram36_checked : box30300_10_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram36_run box30300_10_gram36_left_eq box30300_10_gram36_right_eq box30300_10_gram37_checked box30300_10_gram38_checked

private def box30300_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram35_right.bind (run row30300Orientation.signs 2 0xa6549154))).map Grid.toRows)
private def box30300_10_gram41_run0 : Option (Grid 12) := box30300_10_gram41_run0Rows.map Grid.ofRows
private theorem box30300_10_gram41_run0_eq : (box30300_10_gram35_right.bind (run row30300Orientation.signs 2 0xa6549154)) = box30300_10_gram41_run0 := by decide +kernel

private theorem box30300_10_gram41_run : box30300_10_gram35_right.bind (run row30300Orientation.signs 2 0xa6549154) = box30300_10_gram41_run0 :=
  box30300_10_gram41_run0_eq

private def box30300_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram41_run0 0 0 5 6 (96199646844170) false).map Grid.toRows)
private def box30300_10_gram41_left : Option (Grid 12) := box30300_10_gram41_leftRows.map Grid.ofRows
private theorem box30300_10_gram41_left_eq : splitChild? row30300Orientation.signs box30300_10_gram41_run0 0 0 5 6 (96199646844170) false = box30300_10_gram41_left := by decide +kernel

private def box30300_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram41_run0 0 0 5 6 (96199646844170) true).map Grid.toRows)
private def box30300_10_gram41_right : Option (Grid 12) := box30300_10_gram41_rightRows.map Grid.ofRows
private theorem box30300_10_gram41_right_eq : splitChild? row30300Orientation.signs box30300_10_gram41_run0 0 0 5 6 (96199646844170) true = box30300_10_gram41_right := by decide +kernel

private def box30300_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram41_left.bind (run row30300Orientation.signs 26 0xa36553623210316563a8a365536232103165a942536153a85398a265a3619361312093b8a6854265b16521659864856496546154))).map Grid.toRows)
private def box30300_10_gram42_run0 : Option (Grid 12) := box30300_10_gram42_run0Rows.map Grid.ofRows
private theorem box30300_10_gram42_run0_eq : (box30300_10_gram41_left.bind (run row30300Orientation.signs 26 0xa36553623210316563a8a365536232103165a942536153a85398a265a3619361312093b8a6854265b16521659864856496546154)) = box30300_10_gram42_run0 := by decide +kernel

private theorem box30300_10_gram42_run : box30300_10_gram41_left.bind (run row30300Orientation.signs 26 0xa36553623210316563a8a365536232103165a942536153a85398a265a3619361312093b8a6854265b16521659864856496546154) = box30300_10_gram42_run0 :=
  box30300_10_gram42_run0_eq

private def box30300_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram42_run0 0 0 4 5 (86125061114843) false).map Grid.toRows)
private def box30300_10_gram42_left : Option (Grid 12) := box30300_10_gram42_leftRows.map Grid.ofRows
private theorem box30300_10_gram42_left_eq : splitChild? row30300Orientation.signs box30300_10_gram42_run0 0 0 4 5 (86125061114843) false = box30300_10_gram42_left := by decide +kernel

private def box30300_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram42_run0 0 0 4 5 (86125061114843) true).map Grid.toRows)
private def box30300_10_gram42_right : Option (Grid 12) := box30300_10_gram42_rightRows.map Grid.ofRows
private theorem box30300_10_gram42_right_eq : splitChild? row30300Orientation.signs box30300_10_gram42_run0 0 0 4 5 (86125061114843) true = box30300_10_gram42_right := by decide +kernel

private def box30300_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram42_left.bind (run row30300Orientation.signs 23 0x8463438263524352321063a853a831a6a195a985a685a365436582654265216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_10_gram43_run0 : Option (Grid 12) := box30300_10_gram43_run0Rows.map Grid.ofRows
private theorem box30300_10_gram43_run0_eq : (box30300_10_gram42_left.bind (run row30300Orientation.signs 23 0x8463438263524352321063a853a831a6a195a985a685a365436582654265216598648564a954a654965491546154)) = box30300_10_gram43_run0 := by decide +kernel

private theorem box30300_10_gram43_run : box30300_10_gram42_left.bind (run row30300Orientation.signs 23 0x8463438263524352321063a853a831a6a195a985a685a365436582654265216598648564a954a654965491546154) = box30300_10_gram43_run0 :=
  box30300_10_gram43_run0_eq

def box30300_10_gram43 : Tree 12 := .close 23 0x8463438263524352321063a853a831a6a195a985a685a365436582654265216598648564a954a654965491546154
private theorem box30300_10_gram43_checked : box30300_10_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram43_run (by decide +kernel)

private def box30300_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram42_right.bind (run row30300Orientation.signs 32 0x503150212130312053a832a8a3b7b385a2653165a283825353626352ba61321063a853a8b598b196a195a985a68582653165216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_10_gram44_run0 : Option (Grid 12) := box30300_10_gram44_run0Rows.map Grid.ofRows
private theorem box30300_10_gram44_run0_eq : (box30300_10_gram42_right.bind (run row30300Orientation.signs 32 0x503150212130312053a832a8a3b7b385a2653165a283825353626352ba61321063a853a8b598b196a195a985a68582653165216598648564a954a654965491546154)) = box30300_10_gram44_run0 := by decide +kernel

private def box30300_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram44_run0.bind (run row30300Orientation.signs 1 0x5031))).map Grid.toRows)
private def box30300_10_gram44_run32 : Option (Grid 12) := box30300_10_gram44_run32Rows.map Grid.ofRows
private theorem box30300_10_gram44_run32_eq : (box30300_10_gram44_run0.bind (run row30300Orientation.signs 1 0x5031)) = box30300_10_gram44_run32 := by decide +kernel

private theorem box30300_10_gram44_run : box30300_10_gram42_right.bind (run row30300Orientation.signs 33 0x503150212130312053a832a8a3b7b385a2653165a283825353626352ba61321063a853a8b598b196a195a985a68582653165216598648564a954a654965491546154) = box30300_10_gram44_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0x503150212130312053a832a8a3b7b385a2653165a283825353626352ba61321063a853a8b598b196a195a985a68582653165216598648564a954a654965491546154 box30300_10_gram44_run0_eq (box30300_10_gram44_run32_eq)

def box30300_10_gram44 : Tree 12 := .close 33 0x503150212130312053a832a8a3b7b385a2653165a283825353626352ba61321063a853a8b598b196a195a985a68582653165216598648564a954a654965491546154
private theorem box30300_10_gram44_checked : box30300_10_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram44_run (by decide +kernel)

def box30300_10_gram42 : Tree 12 := .split 26 0xa36553623210316563a8a365536232103165a942536153a85398a265a3619361312093b8a6854265b16521659864856496546154 4 5 (86125061114843) box30300_10_gram43 box30300_10_gram44
private theorem box30300_10_gram42_checked : box30300_10_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram42_run box30300_10_gram42_left_eq box30300_10_gram42_right_eq box30300_10_gram43_checked box30300_10_gram44_checked

private def box30300_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram41_right.bind (run row30300Orientation.signs 11 0x6184a942a254925481548196a37642658564a6549654))).map Grid.toRows)
private def box30300_10_gram45_run0 : Option (Grid 12) := box30300_10_gram45_run0Rows.map Grid.ofRows
private theorem box30300_10_gram45_run0_eq : (box30300_10_gram41_right.bind (run row30300Orientation.signs 11 0x6184a942a254925481548196a37642658564a6549654)) = box30300_10_gram45_run0 := by decide +kernel

private theorem box30300_10_gram45_run : box30300_10_gram41_right.bind (run row30300Orientation.signs 11 0x6184a942a254925481548196a37642658564a6549654) = box30300_10_gram45_run0 :=
  box30300_10_gram45_run0_eq

private def box30300_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram45_run0 0 0 4 5 (86125061114843) false).map Grid.toRows)
private def box30300_10_gram45_left : Option (Grid 12) := box30300_10_gram45_leftRows.map Grid.ofRows
private theorem box30300_10_gram45_left_eq : splitChild? row30300Orientation.signs box30300_10_gram45_run0 0 0 4 5 (86125061114843) false = box30300_10_gram45_left := by decide +kernel

private def box30300_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram45_run0 0 0 4 5 (86125061114843) true).map Grid.toRows)
private def box30300_10_gram45_right : Option (Grid 12) := box30300_10_gram45_rightRows.map Grid.ofRows
private theorem box30300_10_gram45_right_eq : splitChild? row30300Orientation.signs box30300_10_gram45_run0 0 0 4 5 (86125061114843) true = box30300_10_gram45_right := by decide +kernel

private def box30300_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram45_left.bind (run row30300Orientation.signs 32 0x63a5a685856353626352321063a83165a65353626352321063a8a36531655362321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154))).map Grid.toRows)
private def box30300_10_gram46_run0 : Option (Grid 12) := box30300_10_gram46_run0Rows.map Grid.ofRows
private theorem box30300_10_gram46_run0_eq : (box30300_10_gram45_left.bind (run row30300Orientation.signs 32 0x63a5a685856353626352321063a83165a65353626352321063a8a36531655362321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154)) = box30300_10_gram46_run0 := by decide +kernel

private def box30300_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram46_run0.bind (run row30300Orientation.signs 1 0x63a5))).map Grid.toRows)
private def box30300_10_gram46_run32 : Option (Grid 12) := box30300_10_gram46_run32Rows.map Grid.ofRows
private theorem box30300_10_gram46_run32_eq : (box30300_10_gram46_run0.bind (run row30300Orientation.signs 1 0x63a5)) = box30300_10_gram46_run32 := by decide +kernel

private theorem box30300_10_gram46_run : box30300_10_gram45_left.bind (run row30300Orientation.signs 33 0x63a5a685856353626352321063a83165a65353626352321063a8a36531655362321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154) = box30300_10_gram46_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0x63a5a685856353626352321063a83165a65353626352321063a8a36531655362321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154 box30300_10_gram46_run0_eq (box30300_10_gram46_run32_eq)

def box30300_10_gram46 : Tree 12 := .close 33 0x63a5a685856353626352321063a83165a65353626352321063a8a36531655362321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154
private theorem box30300_10_gram46_checked : box30300_10_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram46_run (by decide +kernel)

private def box30300_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram45_right.bind (run row30300Orientation.signs 15 0x5398a3619361312093b853a8a195216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_10_gram47_run0 : Option (Grid 12) := box30300_10_gram47_run0Rows.map Grid.ofRows
private theorem box30300_10_gram47_run0_eq : (box30300_10_gram45_right.bind (run row30300Orientation.signs 15 0x5398a3619361312093b853a8a195216598648564a954a654965491546154)) = box30300_10_gram47_run0 := by decide +kernel

private theorem box30300_10_gram47_run : box30300_10_gram45_right.bind (run row30300Orientation.signs 15 0x5398a3619361312093b853a8a195216598648564a954a654965491546154) = box30300_10_gram47_run0 :=
  box30300_10_gram47_run0_eq

private def box30300_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram47_run0 0 0 5 6 (101327784557021) false).map Grid.toRows)
private def box30300_10_gram47_left : Option (Grid 12) := box30300_10_gram47_leftRows.map Grid.ofRows
private theorem box30300_10_gram47_left_eq : splitChild? row30300Orientation.signs box30300_10_gram47_run0 0 0 5 6 (101327784557021) false = box30300_10_gram47_left := by decide +kernel

private def box30300_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram47_run0 0 0 5 6 (101327784557021) true).map Grid.toRows)
private def box30300_10_gram47_right : Option (Grid 12) := box30300_10_gram47_rightRows.map Grid.ofRows
private theorem box30300_10_gram47_right_eq : splitChild? row30300Orientation.signs box30300_10_gram47_run0 0 0 5 6 (101327784557021) true = box30300_10_gram47_right := by decide +kernel

private def box30300_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram47_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385a36575a49254815474a3a38243825362ba61a3613120321053a8b59831a6b896b196a195a985a685a485a28574658265426521659864856496546154))).map Grid.toRows)
private def box30300_10_gram48_run0 : Option (Grid 12) := box30300_10_gram48_run0Rows.map Grid.ofRows
private theorem box30300_10_gram48_run0_eq : (box30300_10_gram47_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385a36575a49254815474a3a38243825362ba61a3613120321053a8b59831a6b896b196a195a985a685a485a28574658265426521659864856496546154)) = box30300_10_gram48_run0 := by decide +kernel

private def box30300_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram48_run0.bind (run row30300Orientation.signs 5 0x32103298319893b7b3a7))).map Grid.toRows)
private def box30300_10_gram48_run32 : Option (Grid 12) := box30300_10_gram48_run32Rows.map Grid.ofRows
private theorem box30300_10_gram48_run32_eq : (box30300_10_gram48_run0.bind (run row30300Orientation.signs 5 0x32103298319893b7b3a7)) = box30300_10_gram48_run32 := by decide +kernel

private theorem box30300_10_gram48_run : box30300_10_gram47_left.bind (run row30300Orientation.signs 37 0x32103298319893b7b3a797b5b385a36575a49254815474a3a38243825362ba61a3613120321053a8b59831a6b896b196a195a985a685a485a28574658265426521659864856496546154) = box30300_10_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0x32103298319893b7b3a797b5b385a36575a49254815474a3a38243825362ba61a3613120321053a8b59831a6b896b196a195a985a685a485a28574658265426521659864856496546154 box30300_10_gram48_run0_eq (box30300_10_gram48_run32_eq)

def box30300_10_gram48 : Tree 12 := .close 37 0x32103298319893b7b3a797b5b385a36575a49254815474a3a38243825362ba61a3613120321053a8b59831a6b896b196a195a985a685a485a28574658265426521659864856496546154
private theorem box30300_10_gram48_checked : box30300_10_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram48_run (by decide +kernel)

private def box30300_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram47_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5b385b365b265a265316592548154605276a1a361536190515021316087b963a853a8b598b298b896a685826542653165216598648564a6549654615460525061))).map Grid.toRows)
private def box30300_10_gram49_run0 : Option (Grid 12) := box30300_10_gram49_run0Rows.map Grid.ofRows
private theorem box30300_10_gram49_run0_eq : (box30300_10_gram47_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5b385b365b265a265316592548154605276a1a361536190515021316087b963a853a8b598b298b896a685826542653165216598648564a6549654615460525061)) = box30300_10_gram49_run0 := by decide +kernel

private def box30300_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram49_run0.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5))).map Grid.toRows)
private def box30300_10_gram49_run32 : Option (Grid 12) := box30300_10_gram49_run32Rows.map Grid.ofRows
private theorem box30300_10_gram49_run32_eq : (box30300_10_gram49_run0.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5)) = box30300_10_gram49_run32 := by decide +kernel

private theorem box30300_10_gram49_run : box30300_10_gram47_right.bind (run row30300Orientation.signs 52 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5b385b365b265a265316592548154605276a1a361536190515021316087b963a853a8b598b298b896a685826542653165216598648564a6549654615460525061) = box30300_10_gram49_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5b385b365b265a265316592548154605276a1a361536190515021316087b963a853a8b598b298b896a685826542653165216598648564a6549654615460525061 box30300_10_gram49_run0_eq (box30300_10_gram49_run32_eq)

def box30300_10_gram49 : Tree 12 := .close 52 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a893b772b6709697b5b385b365b265a265316592548154605276a1a361536190515021316087b963a853a8b598b298b896a685826542653165216598648564a6549654615460525061
private theorem box30300_10_gram49_checked : box30300_10_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram49_run (by decide +kernel)

def box30300_10_gram47 : Tree 12 := .split 15 0x5398a3619361312093b853a8a195216598648564a954a654965491546154 5 6 (101327784557021) box30300_10_gram48 box30300_10_gram49
private theorem box30300_10_gram47_checked : box30300_10_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram47_run box30300_10_gram47_left_eq box30300_10_gram47_right_eq box30300_10_gram48_checked box30300_10_gram49_checked

def box30300_10_gram45 : Tree 12 := .split 11 0x6184a942a254925481548196a37642658564a6549654 4 5 (86125061114843) box30300_10_gram46 box30300_10_gram47
private theorem box30300_10_gram45_checked : box30300_10_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram45_run box30300_10_gram45_left_eq box30300_10_gram45_right_eq box30300_10_gram46_checked box30300_10_gram47_checked

def box30300_10_gram41 : Tree 12 := .split 2 0xa6549154 5 6 (96199646844170) box30300_10_gram42 box30300_10_gram45
private theorem box30300_10_gram41_checked : box30300_10_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram41_run box30300_10_gram41_left_eq box30300_10_gram41_right_eq box30300_10_gram42_checked box30300_10_gram45_checked

def box30300_10_gram35 : Tree 12 := .split 0 0x0 4 5 (80514211819335) box30300_10_gram36 box30300_10_gram41
private theorem box30300_10_gram35_checked : box30300_10_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram35_run box30300_10_gram35_left_eq box30300_10_gram35_right_eq box30300_10_gram36_checked box30300_10_gram41_checked

def box30300_10_gram27 : Tree 12 := .split 2 0x21949154 5 6 (85943371418467) box30300_10_gram28 box30300_10_gram35
theorem box30300_10_gram27_checked : box30300_10_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram27_run box30300_10_gram27_left_eq box30300_10_gram27_right_eq box30300_10_gram28_checked box30300_10_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
