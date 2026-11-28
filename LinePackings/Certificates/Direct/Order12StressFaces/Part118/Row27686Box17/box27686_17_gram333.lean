module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram332_left.bind (run row27686Orientation.signs 9 0x974198319140a941954140319143a4714371))).map Grid.toRows)
private def box27686_17_gram333_run0 : Option (Grid 12) := box27686_17_gram333_run0Rows.map Grid.ofRows
private theorem box27686_17_gram333_run0_eq : (box27686_17_gram332_left.bind (run row27686Orientation.signs 9 0x974198319140a941954140319143a4714371)) = box27686_17_gram333_run0 := by decide +kernel

private theorem box27686_17_gram333_run : box27686_17_gram332_left.bind (run row27686Orientation.signs 9 0x974198319140a941954140319143a4714371) = box27686_17_gram333_run0 :=
  box27686_17_gram333_run0_eq

private def box27686_17_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram333_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram333_left : Option (Grid 12) := box27686_17_gram333_leftRows.map Grid.ofRows
private theorem box27686_17_gram333_left_eq : splitChild? row27686Orientation.signs box27686_17_gram333_run0 0 0 1 10 (137985745758451) false = box27686_17_gram333_left := by decide +kernel

private def box27686_17_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram333_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram333_right : Option (Grid 12) := box27686_17_gram333_rightRows.map Grid.ofRows
private theorem box27686_17_gram333_right_eq : splitChild? row27686Orientation.signs box27686_17_gram333_run0 0 0 1 10 (137985745758451) true = box27686_17_gram333_right := by decide +kernel

private def box27686_17_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram333_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram334_run0 : Option (Grid 12) := box27686_17_gram334_run0Rows.map Grid.ofRows
private theorem box27686_17_gram334_run0_eq : (box27686_17_gram333_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram334_run0 := by decide +kernel

private theorem box27686_17_gram334_run : box27686_17_gram333_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram334_run0 :=
  box27686_17_gram334_run0_eq

private def box27686_17_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram334_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram334_left : Option (Grid 12) := box27686_17_gram334_leftRows.map Grid.ofRows
private theorem box27686_17_gram334_left_eq : splitChild? row27686Orientation.signs box27686_17_gram334_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram334_left := by decide +kernel

private def box27686_17_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram334_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram334_right : Option (Grid 12) := box27686_17_gram334_rightRows.map Grid.ofRows
private theorem box27686_17_gram334_right_eq : splitChild? row27686Orientation.signs box27686_17_gram334_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram334_right := by decide +kernel

private theorem box27686_17_gram335_run : box27686_17_gram334_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram334_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram334_left

private def box27686_17_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram334_left 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram335_left : Option (Grid 12) := box27686_17_gram335_leftRows.map Grid.ofRows
private theorem box27686_17_gram335_left_eq : splitChild? row27686Orientation.signs box27686_17_gram334_left 0 0 1 7 (-103422215487223) false = box27686_17_gram335_left := by decide +kernel

private def box27686_17_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram334_left 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram335_right : Option (Grid 12) := box27686_17_gram335_rightRows.map Grid.ofRows
private theorem box27686_17_gram335_right_eq : splitChild? row27686Orientation.signs box27686_17_gram334_left 0 0 1 7 (-103422215487223) true = box27686_17_gram335_right := by decide +kernel

private def box27686_17_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram335_left.bind (run row27686Orientation.signs 9 0x73a8a37173a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_17_gram336_run0 : Option (Grid 12) := box27686_17_gram336_run0Rows.map Grid.ofRows
private theorem box27686_17_gram336_run0_eq : (box27686_17_gram335_left.bind (run row27686Orientation.signs 9 0x73a8a37173a887939871974087a3a3717031)) = box27686_17_gram336_run0 := by decide +kernel

private theorem box27686_17_gram336_run : box27686_17_gram335_left.bind (run row27686Orientation.signs 9 0x73a8a37173a887939871974087a3a3717031) = box27686_17_gram336_run0 :=
  box27686_17_gram336_run0_eq

def box27686_17_gram336 : Tree 12 := .close 9 0x73a8a37173a887939871974087a3a3717031
private theorem box27686_17_gram336_checked : box27686_17_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram336_run (by decide +kernel)

private def box27686_17_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram335_right.bind (run row27686Orientation.signs 19 0xb783b3988793987397319740914087939871403192703270974087a3a471a371437197317031))).map Grid.toRows)
private def box27686_17_gram337_run0 : Option (Grid 12) := box27686_17_gram337_run0Rows.map Grid.ofRows
private theorem box27686_17_gram337_run0_eq : (box27686_17_gram335_right.bind (run row27686Orientation.signs 19 0xb783b3988793987397319740914087939871403192703270974087a3a471a371437197317031)) = box27686_17_gram337_run0 := by decide +kernel

private theorem box27686_17_gram337_run : box27686_17_gram335_right.bind (run row27686Orientation.signs 19 0xb783b3988793987397319740914087939871403192703270974087a3a471a371437197317031) = box27686_17_gram337_run0 :=
  box27686_17_gram337_run0_eq

private def box27686_17_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram337_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram337_left : Option (Grid 12) := box27686_17_gram337_leftRows.map Grid.ofRows
private theorem box27686_17_gram337_left_eq : splitChild? row27686Orientation.signs box27686_17_gram337_run0 0 0 1 10 (126464569001375) false = box27686_17_gram337_left := by decide +kernel

private def box27686_17_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram337_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram337_right : Option (Grid 12) := box27686_17_gram337_rightRows.map Grid.ofRows
private theorem box27686_17_gram337_right_eq : splitChild? row27686Orientation.signs box27686_17_gram337_run0 0 0 1 10 (126464569001375) true = box27686_17_gram337_right := by decide +kernel

private def box27686_17_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram337_left.bind (run row27686Orientation.signs 8 0x817487a3a37173a8a38787a38493a371))).map Grid.toRows)
private def box27686_17_gram338_run0 : Option (Grid 12) := box27686_17_gram338_run0Rows.map Grid.ofRows
private theorem box27686_17_gram338_run0_eq : (box27686_17_gram337_left.bind (run row27686Orientation.signs 8 0x817487a3a37173a8a38787a38493a371)) = box27686_17_gram338_run0 := by decide +kernel

private theorem box27686_17_gram338_run : box27686_17_gram337_left.bind (run row27686Orientation.signs 8 0x817487a3a37173a8a38787a38493a371) = box27686_17_gram338_run0 :=
  box27686_17_gram338_run0_eq

def box27686_17_gram338 : Tree 12 := .close 8 0x817487a3a37173a8a38787a38493a371
private theorem box27686_17_gram338_checked : box27686_17_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram338_run (by decide +kernel)

private def box27686_17_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram337_right.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573b792ba32b3a9b398b265b79497a392a3a9839873b573a27352735371a341a940b79487a3a07375a1a471a371a341a041))).map Grid.toRows)
private def box27686_17_gram339_run0 : Option (Grid 12) := box27686_17_gram339_run0Rows.map Grid.ofRows
private theorem box27686_17_gram339_run0_eq : (box27686_17_gram337_right.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573b792ba32b3a9b398b265b79497a392a3a9839873b573a27352735371a341a940b79487a3a07375a1a471a371a341a041)) = box27686_17_gram339_run0 := by decide +kernel

private theorem box27686_17_gram339_run : box27686_17_gram337_right.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573b792ba32b3a9b398b265b79497a392a3a9839873b573a27352735371a341a940b79487a3a07375a1a471a371a341a041) = box27686_17_gram339_run0 :=
  box27686_17_gram339_run0_eq

def box27686_17_gram339 : Tree 12 := .close 28 0x52b6b265b2a3b573b792ba32b3a9b398b265b79497a392a3a9839873b573a27352735371a341a940b79487a3a07375a1a471a371a341a041
private theorem box27686_17_gram339_checked : box27686_17_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram339_run (by decide +kernel)

def box27686_17_gram337 : Tree 12 := .split 19 0xb783b3988793987397319740914087939871403192703270974087a3a471a371437197317031 1 10 (126464569001375) box27686_17_gram338 box27686_17_gram339
private theorem box27686_17_gram337_checked : box27686_17_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram337_run box27686_17_gram337_left_eq box27686_17_gram337_right_eq box27686_17_gram338_checked box27686_17_gram339_checked

def box27686_17_gram335 : Tree 12 := .split 0 0x0 1 7 (-103422215487223) box27686_17_gram336 box27686_17_gram337
private theorem box27686_17_gram335_checked : box27686_17_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram335_run box27686_17_gram335_left_eq box27686_17_gram335_right_eq box27686_17_gram336_checked box27686_17_gram337_checked

private def box27686_17_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram334_right.bind (run row27686Orientation.signs 4 0xa940a073a3717031))).map Grid.toRows)
private def box27686_17_gram340_run0 : Option (Grid 12) := box27686_17_gram340_run0Rows.map Grid.ofRows
private theorem box27686_17_gram340_run0_eq : (box27686_17_gram334_right.bind (run row27686Orientation.signs 4 0xa940a073a3717031)) = box27686_17_gram340_run0 := by decide +kernel

private theorem box27686_17_gram340_run : box27686_17_gram334_right.bind (run row27686Orientation.signs 4 0xa940a073a3717031) = box27686_17_gram340_run0 :=
  box27686_17_gram340_run0_eq

private def box27686_17_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram340_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram340_left : Option (Grid 12) := box27686_17_gram340_leftRows.map Grid.ofRows
private theorem box27686_17_gram340_left_eq : splitChild? row27686Orientation.signs box27686_17_gram340_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram340_left := by decide +kernel

private def box27686_17_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram340_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram340_right : Option (Grid 12) := box27686_17_gram340_rightRows.map Grid.ofRows
private theorem box27686_17_gram340_right_eq : splitChild? row27686Orientation.signs box27686_17_gram340_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram340_right := by decide +kernel

private def box27686_17_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram340_left.bind (run row27686Orientation.signs 32 0x30a7a387a09487a38793a983a3717031974073a8a38787a38793a3717031974073a8879398739073974097a38793a983907398714031974097a387a3a9839143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram341_run0 : Option (Grid 12) := box27686_17_gram341_run0Rows.map Grid.ofRows
private theorem box27686_17_gram341_run0_eq : (box27686_17_gram340_left.bind (run row27686Orientation.signs 32 0x30a7a387a09487a38793a983a3717031974073a8a38787a38793a3717031974073a8879398739073974097a38793a983907398714031974097a387a3a9839143a471a37143717031)) = box27686_17_gram341_run0 := by decide +kernel

private def box27686_17_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram341_run0.bind (run row27686Orientation.signs 4 0x30a7a387a09487a3))).map Grid.toRows)
private def box27686_17_gram341_run32 : Option (Grid 12) := box27686_17_gram341_run32Rows.map Grid.ofRows
private theorem box27686_17_gram341_run32_eq : (box27686_17_gram341_run0.bind (run row27686Orientation.signs 4 0x30a7a387a09487a3)) = box27686_17_gram341_run32 := by decide +kernel

private theorem box27686_17_gram341_run : box27686_17_gram340_left.bind (run row27686Orientation.signs 36 0x30a7a387a09487a38793a983a3717031974073a8a38787a38793a3717031974073a8879398739073974097a38793a983907398714031974097a387a3a9839143a471a37143717031) = box27686_17_gram341_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x30a7a387a09487a38793a983a3717031974073a8a38787a38793a3717031974073a8879398739073974097a38793a983907398714031974097a387a3a9839143a471a37143717031 box27686_17_gram341_run0_eq (box27686_17_gram341_run32_eq)

def box27686_17_gram341 : Tree 12 := .close 36 0x30a7a387a09487a38793a983a3717031974073a8a38787a38793a3717031974073a8879398739073974097a38793a983907398714031974097a387a3a9839143a471a37143717031
private theorem box27686_17_gram341_checked : box27686_17_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram341_run (by decide +kernel)

private def box27686_17_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram340_right.bind (run row27686Orientation.signs 22 0xb7838793a940984097408493927380738091987184719741a04184314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram342_run0 : Option (Grid 12) := box27686_17_gram342_run0Rows.map Grid.ofRows
private theorem box27686_17_gram342_run0_eq : (box27686_17_gram340_right.bind (run row27686Orientation.signs 22 0xb7838793a940984097408493927380738091987184719741a04184314031327087a39143a471a37143717031)) = box27686_17_gram342_run0 := by decide +kernel

private theorem box27686_17_gram342_run : box27686_17_gram340_right.bind (run row27686Orientation.signs 22 0xb7838793a940984097408493927380738091987184719741a04184314031327087a39143a471a37143717031) = box27686_17_gram342_run0 :=
  box27686_17_gram342_run0_eq

private def box27686_17_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram342_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram342_left : Option (Grid 12) := box27686_17_gram342_leftRows.map Grid.ofRows
private theorem box27686_17_gram342_left_eq : splitChild? row27686Orientation.signs box27686_17_gram342_run0 0 0 1 10 (126464569001375) false = box27686_17_gram342_left := by decide +kernel

private def box27686_17_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram342_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram342_right : Option (Grid 12) := box27686_17_gram342_rightRows.map Grid.ofRows
private theorem box27686_17_gram342_right_eq : splitChild? row27686Orientation.signs box27686_17_gram342_run0 0 0 1 10 (126464569001375) true = box27686_17_gram342_right := by decide +kernel

private def box27686_17_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram342_left.bind (run row27686Orientation.signs 15 0xa08484938073431040a884a780a4a09487a380a38493a983a471a371a041))).map Grid.toRows)
private def box27686_17_gram343_run0 : Option (Grid 12) := box27686_17_gram343_run0Rows.map Grid.ofRows
private theorem box27686_17_gram343_run0_eq : (box27686_17_gram342_left.bind (run row27686Orientation.signs 15 0xa08484938073431040a884a780a4a09487a380a38493a983a471a371a041)) = box27686_17_gram343_run0 := by decide +kernel

private theorem box27686_17_gram343_run : box27686_17_gram342_left.bind (run row27686Orientation.signs 15 0xa08484938073431040a884a780a4a09487a380a38493a983a471a371a041) = box27686_17_gram343_run0 :=
  box27686_17_gram343_run0_eq

def box27686_17_gram343 : Tree 12 := .close 15 0xa08484938073431040a884a780a4a09487a380a38493a983a471a371a041
private theorem box27686_17_gram343_checked : box27686_17_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram342_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram343_run (by decide +kernel)

private def box27686_17_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram342_right.bind (run row27686Orientation.signs 31 0x735252b6b2a3b573b792b352ba3292a0b3a9b265b573a940b3a9b39890a3987352735371a041a940b79497a387a392a390a3a983a27375a1a471a371a041))).map Grid.toRows)
private def box27686_17_gram344_run0 : Option (Grid 12) := box27686_17_gram344_run0Rows.map Grid.ofRows
private theorem box27686_17_gram344_run0_eq : (box27686_17_gram342_right.bind (run row27686Orientation.signs 31 0x735252b6b2a3b573b792b352ba3292a0b3a9b265b573a940b3a9b39890a3987352735371a041a940b79497a387a392a390a3a983a27375a1a471a371a041)) = box27686_17_gram344_run0 := by decide +kernel

private theorem box27686_17_gram344_run : box27686_17_gram342_right.bind (run row27686Orientation.signs 31 0x735252b6b2a3b573b792b352ba3292a0b3a9b265b573a940b3a9b39890a3987352735371a041a940b79497a387a392a390a3a983a27375a1a471a371a041) = box27686_17_gram344_run0 :=
  box27686_17_gram344_run0_eq

def box27686_17_gram344 : Tree 12 := .close 31 0x735252b6b2a3b573b792b352ba3292a0b3a9b265b573a940b3a9b39890a3987352735371a041a940b79497a387a392a390a3a983a27375a1a471a371a041
private theorem box27686_17_gram344_checked : box27686_17_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram342_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram344_run (by decide +kernel)

def box27686_17_gram342 : Tree 12 := .split 22 0xb7838793a940984097408493927380738091987184719741a04184314031327087a39143a471a37143717031 1 10 (126464569001375) box27686_17_gram343 box27686_17_gram344
private theorem box27686_17_gram342_checked : box27686_17_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram342_run box27686_17_gram342_left_eq box27686_17_gram342_right_eq box27686_17_gram343_checked box27686_17_gram344_checked

def box27686_17_gram340 : Tree 12 := .split 4 0xa940a073a3717031 1 7 (-103422215487223) box27686_17_gram341 box27686_17_gram342
private theorem box27686_17_gram340_checked : box27686_17_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram340_run box27686_17_gram340_left_eq box27686_17_gram340_right_eq box27686_17_gram341_checked box27686_17_gram342_checked

def box27686_17_gram334 : Tree 12 := .split 1 0xa471 3 7 (-19427885268775) box27686_17_gram335 box27686_17_gram340
private theorem box27686_17_gram334_checked : box27686_17_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram333_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram334_run box27686_17_gram334_left_eq box27686_17_gram334_right_eq box27686_17_gram335_checked box27686_17_gram340_checked

private def box27686_17_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram333_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_17_gram345_run0 : Option (Grid 12) := box27686_17_gram345_run0Rows.map Grid.ofRows
private theorem box27686_17_gram345_run0_eq : (box27686_17_gram333_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_17_gram345_run0 := by decide +kernel

private theorem box27686_17_gram345_run : box27686_17_gram333_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_17_gram345_run0 :=
  box27686_17_gram345_run0_eq

private def box27686_17_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram345_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram345_left : Option (Grid 12) := box27686_17_gram345_leftRows.map Grid.ofRows
private theorem box27686_17_gram345_left_eq : splitChild? row27686Orientation.signs box27686_17_gram345_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram345_left := by decide +kernel

private def box27686_17_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram345_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram345_right : Option (Grid 12) := box27686_17_gram345_rightRows.map Grid.ofRows
private theorem box27686_17_gram345_right_eq : splitChild? row27686Orientation.signs box27686_17_gram345_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram345_right := by decide +kernel

private def box27686_17_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram345_left.bind (run row27686Orientation.signs 17 0x9840847180a384939871a0414031a940974087a375a3a07380739143a37143717031))).map Grid.toRows)
private def box27686_17_gram346_run0 : Option (Grid 12) := box27686_17_gram346_run0Rows.map Grid.ofRows
private theorem box27686_17_gram346_run0_eq : (box27686_17_gram345_left.bind (run row27686Orientation.signs 17 0x9840847180a384939871a0414031a940974087a375a3a07380739143a37143717031)) = box27686_17_gram346_run0 := by decide +kernel

private theorem box27686_17_gram346_run : box27686_17_gram345_left.bind (run row27686Orientation.signs 17 0x9840847180a384939871a0414031a940974087a375a3a07380739143a37143717031) = box27686_17_gram346_run0 :=
  box27686_17_gram346_run0_eq

private def box27686_17_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram346_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram346_left : Option (Grid 12) := box27686_17_gram346_leftRows.map Grid.ofRows
private theorem box27686_17_gram346_left_eq : splitChild? row27686Orientation.signs box27686_17_gram346_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram346_left := by decide +kernel

private def box27686_17_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram346_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram346_right : Option (Grid 12) := box27686_17_gram346_rightRows.map Grid.ofRows
private theorem box27686_17_gram346_right_eq : splitChild? row27686Orientation.signs box27686_17_gram346_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram346_right := by decide +kernel

private def box27686_17_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram346_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81b781a9b8b7a8b1988173ba81b1988793b1939740b39880a39873a2735273917321738741a041403132709840974087a38073904375a1a471a371537143717031))).map Grid.toRows)
private def box27686_17_gram347_run0 : Option (Grid 12) := box27686_17_gram347_run0Rows.map Grid.ofRows
private theorem box27686_17_gram347_run0_eq : (box27686_17_gram346_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81b781a9b8b7a8b1988173ba81b1988793b1939740b39880a39873a2735273917321738741a041403132709840974087a38073904375a1a471a371537143717031)) = box27686_17_gram347_run0 := by decide +kernel

private def box27686_17_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram347_run0.bind (run row27686Orientation.signs 15 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81))).map Grid.toRows)
private def box27686_17_gram347_run32 : Option (Grid 12) := box27686_17_gram347_run32Rows.map Grid.ofRows
private theorem box27686_17_gram347_run32_eq : (box27686_17_gram347_run0.bind (run row27686Orientation.signs 15 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81)) = box27686_17_gram347_run32 := by decide +kernel

private theorem box27686_17_gram347_run : box27686_17_gram346_left.bind (run row27686Orientation.signs 47 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81b781a9b8b7a8b1988173ba81b1988793b1939740b39880a39873a2735273917321738741a041403132709840974087a38073904375a1a471a371537143717031) = box27686_17_gram347_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81b781a9b8b7a8b1988173ba81b1988793b1939740b39880a39873a2735273917321738741a041403132709840974087a38073904375a1a471a371537143717031 box27686_17_gram347_run0_eq (box27686_17_gram347_run32_eq)

def box27686_17_gram347 : Tree 12 := .close 47 0x803181b991b8b1a5b573ba32b732b321b7a8b397b1a5b26597a3b573ba81b781a9b8b7a8b1988173ba81b1988793b1939740b39880a39873a2735273917321738741a041403132709840974087a38073904375a1a471a371537143717031
private theorem box27686_17_gram347_checked : box27686_17_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram346_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram347_run (by decide +kernel)

private def box27686_17_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram346_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398b79492a3b783a97398739273973197409140b39892a387939873a27392735273904387419731403132709740914087a38493a983a97375a1a371537143717031))).map Grid.toRows)
private def box27686_17_gram348_run0 : Option (Grid 12) := box27686_17_gram348_run0Rows.map Grid.ofRows
private theorem box27686_17_gram348_run0_eq : (box27686_17_gram346_right.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398b79492a3b783a97398739273973197409140b39892a387939873a27392735273904387419731403132709740914087a38493a983a97375a1a371537143717031)) = box27686_17_gram348_run0 := by decide +kernel

private def box27686_17_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram348_run0.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398))).map Grid.toRows)
private def box27686_17_gram348_run32 : Option (Grid 12) := box27686_17_gram348_run32Rows.map Grid.ofRows
private theorem box27686_17_gram348_run32_eq : (box27686_17_gram348_run0.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398)) = box27686_17_gram348_run32 := by decide +kernel

private theorem box27686_17_gram348_run : box27686_17_gram346_right.bind (run row27686Orientation.signs 64 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398b79492a3b783a97398739273973197409140b39892a387939873a27392735273904387419731403132709740914087a38493a983a97375a1a371537143717031) = box27686_17_gram348_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398b79492a3b783a97398739273973197409140b39892a387939873a27392735273904387419731403132709740914087a38493a983a97375a1a371537143717031 box27686_17_gram348_run0_eq (box27686_17_gram348_run32_eq)

def box27686_17_gram348 : Tree 12 := .close 64 0x43b9b375b793b375b793b792b375b26592a3b573b792a9b8b7a8b26592a3b573b792ba32a9b8b7a8b265b573b792ba32b7a8b265b573b792ba32b265b573b398b79492a3b783a97398739273973197409140b39892a387939873a27392735273904387419731403132709740914087a38493a983a97375a1a371537143717031
private theorem box27686_17_gram348_checked : box27686_17_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram346_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram348_run (by decide +kernel)

def box27686_17_gram346 : Tree 12 := .split 17 0x9840847180a384939871a0414031a940974087a375a3a07380739143a37143717031 1 7 (-103422215487223) box27686_17_gram347 box27686_17_gram348
private theorem box27686_17_gram346_checked : box27686_17_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram345_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram346_run box27686_17_gram346_left_eq box27686_17_gram346_right_eq box27686_17_gram347_checked box27686_17_gram348_checked

private theorem box27686_17_gram349_run : box27686_17_gram345_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram345_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram345_right

private def box27686_17_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram345_right 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram349_left : Option (Grid 12) := box27686_17_gram349_leftRows.map Grid.ofRows
private theorem box27686_17_gram349_left_eq : splitChild? row27686Orientation.signs box27686_17_gram345_right 0 0 1 7 (-103422215487223) false = box27686_17_gram349_left := by decide +kernel

private def box27686_17_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram345_right 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram349_right : Option (Grid 12) := box27686_17_gram349_rightRows.map Grid.ofRows
private theorem box27686_17_gram349_right_eq : splitChild? row27686Orientation.signs box27686_17_gram345_right 0 0 1 7 (-103422215487223) true = box27686_17_gram349_right := by decide +kernel

private def box27686_17_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram349_left.bind (run row27686Orientation.signs 16 0x879398739173974087939073987140313270974087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_17_gram350_run0 : Option (Grid 12) := box27686_17_gram350_run0Rows.map Grid.ofRows
private theorem box27686_17_gram350_run0_eq : (box27686_17_gram349_left.bind (run row27686Orientation.signs 16 0x879398739173974087939073987140313270974087a3a0739143a37143717031)) = box27686_17_gram350_run0 := by decide +kernel

private theorem box27686_17_gram350_run : box27686_17_gram349_left.bind (run row27686Orientation.signs 16 0x879398739173974087939073987140313270974087a3a0739143a37143717031) = box27686_17_gram350_run0 :=
  box27686_17_gram350_run0_eq

private def box27686_17_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram350_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram350_left : Option (Grid 12) := box27686_17_gram350_leftRows.map Grid.ofRows
private theorem box27686_17_gram350_left_eq : splitChild? row27686Orientation.signs box27686_17_gram350_run0 0 0 1 10 (149506922515527) false = box27686_17_gram350_left := by decide +kernel

private def box27686_17_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram350_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram350_right : Option (Grid 12) := box27686_17_gram350_rightRows.map Grid.ofRows
private theorem box27686_17_gram350_right_eq : splitChild? row27686Orientation.signs box27686_17_gram350_run0 0 0 1 10 (149506922515527) true = box27686_17_gram350_right := by decide +kernel

private def box27686_17_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram350_left.bind (run row27686Orientation.signs 8 0xa940b3989873a04187a375a1a471a371))).map Grid.toRows)
private def box27686_17_gram351_run0 : Option (Grid 12) := box27686_17_gram351_run0Rows.map Grid.ofRows
private theorem box27686_17_gram351_run0_eq : (box27686_17_gram350_left.bind (run row27686Orientation.signs 8 0xa940b3989873a04187a375a1a471a371)) = box27686_17_gram351_run0 := by decide +kernel

private theorem box27686_17_gram351_run : box27686_17_gram350_left.bind (run row27686Orientation.signs 8 0xa940b3989873a04187a375a1a471a371) = box27686_17_gram351_run0 :=
  box27686_17_gram351_run0_eq

private def box27686_17_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram351_run0 0 0 3 7 (-13466288122205) false).map Grid.toRows)
private def box27686_17_gram351_left : Option (Grid 12) := box27686_17_gram351_leftRows.map Grid.ofRows
private theorem box27686_17_gram351_left_eq : splitChild? row27686Orientation.signs box27686_17_gram351_run0 0 0 3 7 (-13466288122205) false = box27686_17_gram351_left := by decide +kernel

private def box27686_17_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram351_run0 0 0 3 7 (-13466288122205) true).map Grid.toRows)
private def box27686_17_gram351_right : Option (Grid 12) := box27686_17_gram351_rightRows.map Grid.ofRows
private theorem box27686_17_gram351_right_eq : splitChild? row27686Orientation.signs box27686_17_gram351_run0 0 0 3 7 (-13466288122205) true = box27686_17_gram351_right := by decide +kernel

private def box27686_17_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram351_left.bind (run row27686Orientation.signs 30 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b7813270b398b198b79497a387a38793b193a983987391738173a37153717031))).map Grid.toRows)
private def box27686_17_gram352_run0 : Option (Grid 12) := box27686_17_gram352_run0Rows.map Grid.ofRows
private theorem box27686_17_gram352_run0_eq : (box27686_17_gram351_left.bind (run row27686Orientation.signs 30 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b7813270b398b198b79497a387a38793b193a983987391738173a37153717031)) = box27686_17_gram352_run0 := by decide +kernel

private theorem box27686_17_gram352_run : box27686_17_gram351_left.bind (run row27686Orientation.signs 30 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b7813270b398b198b79497a387a38793b193a983987391738173a37153717031) = box27686_17_gram352_run0 :=
  box27686_17_gram352_run0_eq

def box27686_17_gram352 : Tree 12 := .close 30 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b7813270b398b198b79497a387a38793b193a983987391738173a37153717031
private theorem box27686_17_gram352_checked : box27686_17_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram352_run (by decide +kernel)

private def box27686_17_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram351_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a27352733270b3a9b398b794a983b78397839873a37153717031))).map Grid.toRows)
private def box27686_17_gram353_run0 : Option (Grid 12) := box27686_17_gram353_run0Rows.map Grid.ofRows
private theorem box27686_17_gram353_run0_eq : (box27686_17_gram351_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a27352733270b3a9b398b794a983b78397839873a37153717031)) = box27686_17_gram353_run0 := by decide +kernel

private theorem box27686_17_gram353_run : box27686_17_gram351_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a27352733270b3a9b398b794a983b78397839873a37153717031) = box27686_17_gram353_run0 :=
  box27686_17_gram353_run0_eq

def box27686_17_gram353 : Tree 12 := .close 16 0x52b6b2a3b573a27352733270b3a9b398b794a983b78397839873a37153717031
private theorem box27686_17_gram353_checked : box27686_17_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram351_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram353_run (by decide +kernel)

def box27686_17_gram351 : Tree 12 := .split 8 0xa940b3989873a04187a375a1a471a371 3 7 (-13466288122205) box27686_17_gram352 box27686_17_gram353
private theorem box27686_17_gram351_checked : box27686_17_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram350_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram351_run box27686_17_gram351_left_eq box27686_17_gram351_right_eq box27686_17_gram352_checked box27686_17_gram353_checked

private def box27686_17_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram350_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940a9b8b7a8b2a8b3759083b5738091ba81b781b398b198b794b193978398738273527381735371b39887a375a380a39873a2735371a341a04187a375a1a471a371))).map Grid.toRows)
private def box27686_17_gram354_run0 : Option (Grid 12) := box27686_17_gram354_run0Rows.map Grid.ofRows
private theorem box27686_17_gram354_run0_eq : (box27686_17_gram350_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940a9b8b7a8b2a8b3759083b5738091ba81b781b398b198b794b193978398738273527381735371b39887a375a380a39873a2735371a341a04187a375a1a471a371)) = box27686_17_gram354_run0 := by decide +kernel

private def box27686_17_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram354_run0.bind (run row27686Orientation.signs 14 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940))).map Grid.toRows)
private def box27686_17_gram354_run32 : Option (Grid 12) := box27686_17_gram354_run32Rows.map Grid.ofRows
private theorem box27686_17_gram354_run32_eq : (box27686_17_gram354_run0.bind (run row27686Orientation.signs 14 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940)) = box27686_17_gram354_run32 := by decide +kernel

private theorem box27686_17_gram354_run : box27686_17_gram350_right.bind (run row27686Orientation.signs 46 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940a9b8b7a8b2a8b3759083b5738091ba81b781b398b198b794b193978398738273527381735371b39887a375a380a39873a2735371a341a04187a375a1a471a371) = box27686_17_gram354_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940a9b8b7a8b2a8b3759083b5738091ba81b781b398b198b794b193978398738273527381735371b39887a375a380a39873a2735371a341a04187a375a1a471a371 box27686_17_gram354_run0_eq (box27686_17_gram354_run32_eq)

def box27686_17_gram354 : Tree 12 := .close 46 0xa3b9a3b8b375ba93b793b352a940b2a852b6b26590a3ba93b573a940a9b8b7a8b2a8b3759083b5738091ba81b781b398b198b794b193978398738273527381735371b39887a375a380a39873a2735371a341a04187a375a1a471a371
private theorem box27686_17_gram354_checked : box27686_17_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram350_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram354_run (by decide +kernel)

def box27686_17_gram350 : Tree 12 := .split 16 0x879398739173974087939073987140313270974087a3a0739143a37143717031 1 10 (149506922515527) box27686_17_gram351 box27686_17_gram354
private theorem box27686_17_gram350_checked : box27686_17_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram349_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram350_run box27686_17_gram350_left_eq box27686_17_gram350_right_eq box27686_17_gram351_checked box27686_17_gram354_checked

private def box27686_17_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram349_right.bind (run row27686Orientation.signs 17 0x632060529840927352738073847150314031327087a3849375a1a371537143717031))).map Grid.toRows)
private def box27686_17_gram355_run0 : Option (Grid 12) := box27686_17_gram355_run0Rows.map Grid.ofRows
private theorem box27686_17_gram355_run0_eq : (box27686_17_gram349_right.bind (run row27686Orientation.signs 17 0x632060529840927352738073847150314031327087a3849375a1a371537143717031)) = box27686_17_gram355_run0 := by decide +kernel

private theorem box27686_17_gram355_run : box27686_17_gram349_right.bind (run row27686Orientation.signs 17 0x632060529840927352738073847150314031327087a3849375a1a371537143717031) = box27686_17_gram355_run0 :=
  box27686_17_gram355_run0_eq

private def box27686_17_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram355_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram355_left : Option (Grid 12) := box27686_17_gram355_leftRows.map Grid.ofRows
private theorem box27686_17_gram355_left_eq : splitChild? row27686Orientation.signs box27686_17_gram355_run0 0 0 1 10 (149506922515527) false = box27686_17_gram355_left := by decide +kernel

private def box27686_17_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram355_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram355_right : Option (Grid 12) := box27686_17_gram355_rightRows.map Grid.ofRows
private theorem box27686_17_gram355_right_eq : splitChild? row27686Orientation.signs box27686_17_gram355_run0 0 0 1 10 (149506922515527) true = box27686_17_gram355_right := by decide +kernel

private def box27686_17_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram355_left.bind (run row27686Orientation.signs 7 0x974063206052527375a1a471a051))).map Grid.toRows)
private def box27686_17_gram356_run0 : Option (Grid 12) := box27686_17_gram356_run0Rows.map Grid.ofRows
private theorem box27686_17_gram356_run0_eq : (box27686_17_gram355_left.bind (run row27686Orientation.signs 7 0x974063206052527375a1a471a051)) = box27686_17_gram356_run0 := by decide +kernel

private theorem box27686_17_gram356_run : box27686_17_gram355_left.bind (run row27686Orientation.signs 7 0x974063206052527375a1a471a051) = box27686_17_gram356_run0 :=
  box27686_17_gram356_run0_eq

private def box27686_17_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram356_run0 0 0 3 7 (-13466288122205) false).map Grid.toRows)
private def box27686_17_gram356_left : Option (Grid 12) := box27686_17_gram356_leftRows.map Grid.ofRows
private theorem box27686_17_gram356_left_eq : splitChild? row27686Orientation.signs box27686_17_gram356_run0 0 0 3 7 (-13466288122205) false = box27686_17_gram356_left := by decide +kernel

private def box27686_17_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram356_run0 0 0 3 7 (-13466288122205) true).map Grid.toRows)
private def box27686_17_gram356_right : Option (Grid 12) := box27686_17_gram356_rightRows.map Grid.ofRows
private theorem box27686_17_gram356_right_eq : splitChild? row27686Orientation.signs box27686_17_gram356_run0 0 0 3 7 (-13466288122205) true = box27686_17_gram356_right := by decide +kernel

private def box27686_17_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram356_left.bind (run row27686Orientation.signs 32 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b78397839283908398738273527391738173217380735073a653635260525371a0418041503140313270974087a375a387938493a2735273a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram357_run0 : Option (Grid 12) := box27686_17_gram357_run0Rows.map Grid.ofRows
private theorem box27686_17_gram357_run0_eq : (box27686_17_gram356_left.bind (run row27686Orientation.signs 32 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b78397839283908398738273527391738173217380735073a653635260525371a0418041503140313270974087a375a387938493a2735273a3715371437170313270)) = box27686_17_gram357_run0 := by decide +kernel

private def box27686_17_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram357_run0.bind (run row27686Orientation.signs 29 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b783))).map Grid.toRows)
private def box27686_17_gram357_run32 : Option (Grid 12) := box27686_17_gram357_run32Rows.map Grid.ofRows
private theorem box27686_17_gram357_run32_eq : (box27686_17_gram357_run0.bind (run row27686Orientation.signs 29 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b783)) = box27686_17_gram357_run32 := by decide +kernel

private theorem box27686_17_gram357_run : box27686_17_gram356_left.bind (run row27686Orientation.signs 61 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b78397839283908398738273527391738173217380735073a653635260525371a0418041503140313270974087a375a387938493a2735273a3715371437170313270) = box27686_17_gram357_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b78397839283908398738273527391738173217380735073a653635260525371a0418041503140313270974087a375a387938493a2735273a3715371437170313270 box27686_17_gram357_run0_eq (box27686_17_gram357_run32_eq)

def box27686_17_gram357 : Tree 12 := .close 61 0x529696737632961063b996b8b39895b6b375b794b7839873b57395737653635260529731862192a0a940974091409610b39861a5b7948793b78397839283908398738273527391738173217380735073a653635260525371a0418041503140313270974087a375a387938493a2735273a3715371437170313270
private theorem box27686_17_gram357_checked : box27686_17_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram356_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram357_run (by decide +kernel)

private def box27686_17_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram356_right.bind (run row27686Orientation.signs 32 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b783978390839873a273827352739173817321738073635260525371a6213270a940974061a587a375a38793a9839283a2738273527321735073a6536352a371537170313270))).map Grid.toRows)
private def box27686_17_gram358_run0 : Option (Grid 12) := box27686_17_gram358_run0Rows.map Grid.ofRows
private theorem box27686_17_gram358_run0_eq : (box27686_17_gram356_right.bind (run row27686Orientation.signs 32 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b783978390839873a273827352739173817321738073635260525371a6213270a940974061a587a375a38793a9839283a2738273527321735073a6536352a371537170313270)) = box27686_17_gram358_run0 := by decide +kernel

private def box27686_17_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram358_run0.bind (run row27686Orientation.signs 32 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b78397839083))).map Grid.toRows)
private def box27686_17_gram358_run32 : Option (Grid 12) := box27686_17_gram358_run32Rows.map Grid.ofRows
private theorem box27686_17_gram358_run32_eq : (box27686_17_gram358_run0.bind (run row27686Orientation.signs 32 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b78397839083)) = box27686_17_gram358_run32 := by decide +kernel

private def box27686_17_gram358_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram358_run32.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_17_gram358_run64 : Option (Grid 12) := box27686_17_gram358_run64Rows.map Grid.ofRows
private theorem box27686_17_gram358_run64_eq : (box27686_17_gram358_run32.bind (run row27686Orientation.signs 1 0x5296)) = box27686_17_gram358_run64 := by decide +kernel

private theorem box27686_17_gram358_run : box27686_17_gram356_right.bind (run row27686Orientation.signs 65 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b783978390839873a273827352739173817321738073635260525371a6213270a940974061a587a375a38793a9839283a2738273527321735073a6536352a371537170313270) = box27686_17_gram358_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b783978390839873a273827352739173817321738073635260525371a6213270a940974061a587a375a38793a9839283a2738273527321735073a6536352a371537170313270 box27686_17_gram358_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b78397839083 box27686_17_gram358_run32_eq (box27686_17_gram358_run64_eq))

def box27686_17_gram358 : Tree 12 := .close 65 0x529696737692769196816371862192a0a940914086b996b895b661a59083b573957363527632a05180415031a62186219610b39861a5b79492a38493b783978390839873a273827352739173817321738073635260525371a6213270a940974061a587a375a38793a9839283a2738273527321735073a6536352a371537170313270
private theorem box27686_17_gram358_checked : box27686_17_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram358_run (by decide +kernel)

def box27686_17_gram356 : Tree 12 := .split 7 0x974063206052527375a1a471a051 3 7 (-13466288122205) box27686_17_gram357 box27686_17_gram358
private theorem box27686_17_gram356_checked : box27686_17_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram355_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram356_run box27686_17_gram356_left_eq box27686_17_gram356_right_eq box27686_17_gram357_checked box27686_17_gram358_checked

private def box27686_17_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram355_right.bind (run row27686Orientation.signs 31 0x6052503161a590a35273a6536352537132a0a940974075a390a3879391735371a051a041a9409740a67587a3a983a2735273507375a1a471a371a041a031))).map Grid.toRows)
private def box27686_17_gram359_run0 : Option (Grid 12) := box27686_17_gram359_run0Rows.map Grid.ofRows
private theorem box27686_17_gram359_run0_eq : (box27686_17_gram355_right.bind (run row27686Orientation.signs 31 0x6052503161a590a35273a6536352537132a0a940974075a390a3879391735371a051a041a9409740a67587a3a983a2735273507375a1a471a371a041a031)) = box27686_17_gram359_run0 := by decide +kernel

private theorem box27686_17_gram359_run : box27686_17_gram355_right.bind (run row27686Orientation.signs 31 0x6052503161a590a35273a6536352537132a0a940974075a390a3879391735371a051a041a9409740a67587a3a983a2735273507375a1a471a371a041a031) = box27686_17_gram359_run0 :=
  box27686_17_gram359_run0_eq

private def box27686_17_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram359_run0 0 0 3 7 (-13466288122205) false).map Grid.toRows)
private def box27686_17_gram359_left : Option (Grid 12) := box27686_17_gram359_leftRows.map Grid.ofRows
private theorem box27686_17_gram359_left_eq : splitChild? row27686Orientation.signs box27686_17_gram359_run0 0 0 3 7 (-13466288122205) false = box27686_17_gram359_left := by decide +kernel

private def box27686_17_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram359_run0 0 0 3 7 (-13466288122205) true).map Grid.toRows)
private def box27686_17_gram359_right : Option (Grid 12) := box27686_17_gram359_rightRows.map Grid.ofRows
private theorem box27686_17_gram359_right_eq : splitChild? row27686Orientation.signs box27686_17_gram359_run0 0 0 3 7 (-13466288122205) true = box27686_17_gram359_right := by decide +kernel

private def box27686_17_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram359_left.bind (run row27686Orientation.signs 32 0x76939673975376929562635276919681914086b963b996b8b39861a5a67592a397839873a2735273a621862192a032a0a9409740961086b961a587a375a390a39873a2738273917381732173a073a6536352a3715371703132709610))).map Grid.toRows)
private def box27686_17_gram360_run0 : Option (Grid 12) := box27686_17_gram360_run0Rows.map Grid.ofRows
private theorem box27686_17_gram360_run0_eq : (box27686_17_gram359_left.bind (run row27686Orientation.signs 32 0x76939673975376929562635276919681914086b963b996b8b39861a5a67592a397839873a2735273a621862192a032a0a9409740961086b961a587a375a390a39873a2738273917381732173a073a6536352a3715371703132709610)) = box27686_17_gram360_run0 := by decide +kernel

private def box27686_17_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram360_run0.bind (run row27686Orientation.signs 14 0x76939673975376929562635276919681914086b963b996b8b39861a5))).map Grid.toRows)
private def box27686_17_gram360_run32 : Option (Grid 12) := box27686_17_gram360_run32Rows.map Grid.ofRows
private theorem box27686_17_gram360_run32_eq : (box27686_17_gram360_run0.bind (run row27686Orientation.signs 14 0x76939673975376929562635276919681914086b963b996b8b39861a5)) = box27686_17_gram360_run32 := by decide +kernel

private theorem box27686_17_gram360_run : box27686_17_gram359_left.bind (run row27686Orientation.signs 46 0x76939673975376929562635276919681914086b963b996b8b39861a5a67592a397839873a2735273a621862192a032a0a9409740961086b961a587a375a390a39873a2738273917381732173a073a6536352a3715371703132709610) = box27686_17_gram360_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x76939673975376929562635276919681914086b963b996b8b39861a5a67592a397839873a2735273a621862192a032a0a9409740961086b961a587a375a390a39873a2738273917381732173a073a6536352a3715371703132709610 box27686_17_gram360_run0_eq (box27686_17_gram360_run32_eq)

def box27686_17_gram360 : Tree 12 := .close 46 0x76939673975376929562635276919681914086b963b996b8b39861a5a67592a397839873a2735273a621862192a032a0a9409740961086b961a587a375a390a39873a2738273917381732173a073a6536352a3715371703132709610
private theorem box27686_17_gram360_checked : box27686_17_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram359_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram360_run (by decide +kernel)

private def box27686_17_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram359_right.bind (run row27686Orientation.signs 32 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621862192a03270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a3715371703132709610))).map Grid.toRows)
private def box27686_17_gram361_run0 : Option (Grid 12) := box27686_17_gram361_run0Rows.map Grid.ofRows
private theorem box27686_17_gram361_run0_eq : (box27686_17_gram359_right.bind (run row27686Orientation.signs 32 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621862192a03270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a3715371703132709610)) = box27686_17_gram361_run0 := by decide +kernel

private def box27686_17_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram361_run0.bind (run row27686Orientation.signs 30 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621))).map Grid.toRows)
private def box27686_17_gram361_run32 : Option (Grid 12) := box27686_17_gram361_run32Rows.map Grid.ofRows
private theorem box27686_17_gram361_run32_eq : (box27686_17_gram361_run0.bind (run row27686Orientation.signs 30 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621)) = box27686_17_gram361_run32 := by decide +kernel

private theorem box27686_17_gram361_run : box27686_17_gram359_right.bind (run row27686Orientation.signs 62 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621862192a03270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a3715371703132709610) = box27686_17_gram361_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621862192a03270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a3715371703132709610 box27686_17_gram361_run0_eq (box27686_17_gram361_run32_eq)

def box27686_17_gram361 : Tree 12 := .close 62 0x95629652968192619621862192a0a9409140961086b996b895b661a5a67592a39873b5739573a27382735273917381732173605276325371a051a621862192a03270a9409740961086b9b39861a5b79487a375a390a38793b78397839873a27382735273917381732173a0735073a6536352a3715371703132709610
private theorem box27686_17_gram361_checked : box27686_17_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram361_run (by decide +kernel)

def box27686_17_gram359 : Tree 12 := .split 31 0x6052503161a590a35273a6536352537132a0a940974075a390a3879391735371a051a041a9409740a67587a3a983a2735273507375a1a471a371a041a031 3 7 (-13466288122205) box27686_17_gram360 box27686_17_gram361
private theorem box27686_17_gram359_checked : box27686_17_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram355_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram359_run box27686_17_gram359_left_eq box27686_17_gram359_right_eq box27686_17_gram360_checked box27686_17_gram361_checked

def box27686_17_gram355 : Tree 12 := .split 17 0x632060529840927352738073847150314031327087a3849375a1a371537143717031 1 10 (149506922515527) box27686_17_gram356 box27686_17_gram359
private theorem box27686_17_gram355_checked : box27686_17_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram355_run box27686_17_gram355_left_eq box27686_17_gram355_right_eq box27686_17_gram356_checked box27686_17_gram359_checked

def box27686_17_gram349 : Tree 12 := .split 0 0x0 1 7 (-103422215487223) box27686_17_gram350 box27686_17_gram355
private theorem box27686_17_gram349_checked : box27686_17_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram345_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram349_run box27686_17_gram349_left_eq box27686_17_gram349_right_eq box27686_17_gram350_checked box27686_17_gram355_checked

def box27686_17_gram345 : Tree 12 := .split 1 0x75a1 3 7 (-19427885268775) box27686_17_gram346 box27686_17_gram349
private theorem box27686_17_gram345_checked : box27686_17_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram345_run box27686_17_gram345_left_eq box27686_17_gram345_right_eq box27686_17_gram346_checked box27686_17_gram349_checked

def box27686_17_gram333 : Tree 12 := .split 9 0x974198319140a941954140319143a4714371 1 10 (137985745758451) box27686_17_gram334 box27686_17_gram345
theorem box27686_17_gram333_checked : box27686_17_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram333_run box27686_17_gram333_left_eq box27686_17_gram333_right_eq box27686_17_gram334_checked box27686_17_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
