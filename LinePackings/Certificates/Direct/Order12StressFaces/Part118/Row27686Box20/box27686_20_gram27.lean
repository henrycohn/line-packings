module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram27_run : box27686_20_gram26_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram26_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram26_left

private def box27686_20_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram26_left 0 0 3 7 (-29932773919409) false).map Grid.toRows)
private def box27686_20_gram27_left : Option (Grid 12) := box27686_20_gram27_leftRows.map Grid.ofRows
private theorem box27686_20_gram27_left_eq : splitChild? row27686Orientation.signs box27686_20_gram26_left 0 0 3 7 (-29932773919409) false = box27686_20_gram27_left := by decide +kernel

private def box27686_20_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram26_left 0 0 3 7 (-29932773919409) true).map Grid.toRows)
private def box27686_20_gram27_right : Option (Grid 12) := box27686_20_gram27_rightRows.map Grid.ofRows
private theorem box27686_20_gram27_right_eq : splitChild? row27686Orientation.signs box27686_20_gram26_left 0 0 3 7 (-29932773919409) true = box27686_20_gram27_right := by decide +kernel

private theorem box27686_20_gram28_run : box27686_20_gram27_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram27_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram27_left

private def box27686_20_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram27_left 0 0 1 7 (-161851649837043) false).map Grid.toRows)
private def box27686_20_gram28_left : Option (Grid 12) := box27686_20_gram28_leftRows.map Grid.ofRows
private theorem box27686_20_gram28_left_eq : splitChild? row27686Orientation.signs box27686_20_gram27_left 0 0 1 7 (-161851649837043) false = box27686_20_gram28_left := by decide +kernel

private def box27686_20_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram27_left 0 0 1 7 (-161851649837043) true).map Grid.toRows)
private def box27686_20_gram28_right : Option (Grid 12) := box27686_20_gram28_rightRows.map Grid.ofRows
private theorem box27686_20_gram28_right_eq : splitChild? row27686Orientation.signs box27686_20_gram27_left 0 0 1 7 (-161851649837043) true = box27686_20_gram28_right := by decide +kernel

private def box27686_20_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram28_left.bind (run row27686Orientation.signs 11 0x43915471217091749541703197407130547175417041))).map Grid.toRows)
private def box27686_20_gram29_run0 : Option (Grid 12) := box27686_20_gram29_run0Rows.map Grid.ofRows
private theorem box27686_20_gram29_run0_eq : (box27686_20_gram28_left.bind (run row27686Orientation.signs 11 0x43915471217091749541703197407130547175417041)) = box27686_20_gram29_run0 := by decide +kernel

private theorem box27686_20_gram29_run : box27686_20_gram28_left.bind (run row27686Orientation.signs 11 0x43915471217091749541703197407130547175417041) = box27686_20_gram29_run0 :=
  box27686_20_gram29_run0_eq

private def box27686_20_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram29_run0 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram29_left : Option (Grid 12) := box27686_20_gram29_leftRows.map Grid.ofRows
private theorem box27686_20_gram29_left_eq : splitChild? row27686Orientation.signs box27686_20_gram29_run0 0 0 1 10 (70221029188514) false = box27686_20_gram29_left := by decide +kernel

private def box27686_20_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram29_run0 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram29_right : Option (Grid 12) := box27686_20_gram29_rightRows.map Grid.ofRows
private theorem box27686_20_gram29_right_eq : splitChild? row27686Orientation.signs box27686_20_gram29_run0 0 0 1 10 (70221029188514) true = box27686_20_gram29_right := by decide +kernel

private def box27686_20_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram29_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a25173419521852143709270974082a752a721a7437571a4a15254a1a471a271a2519231703175215321321052a721a7927671a47652a152a471a271a251967052a721a771a4a1746072765275a152a1a271a451a251))).map Grid.toRows)
private def box27686_20_gram30_run0 : Option (Grid 12) := box27686_20_gram30_run0Rows.map Grid.ofRows
private theorem box27686_20_gram30_run0_eq : (box27686_20_gram29_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a25173419521852143709270974082a752a721a7437571a4a15254a1a471a271a2519231703175215321321052a721a7927671a47652a152a471a271a251967052a721a771a4a1746072765275a152a1a271a451a251)) = box27686_20_gram30_run0 := by decide +kernel

private def box27686_20_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram30_run0.bind (run row27686Orientation.signs 16 0x987387a2985282a1a271a25173419521852143709270974082a752a721a74375))).map Grid.toRows)
private def box27686_20_gram30_run32 : Option (Grid 12) := box27686_20_gram30_run32Rows.map Grid.ofRows
private theorem box27686_20_gram30_run32_eq : (box27686_20_gram30_run0.bind (run row27686Orientation.signs 16 0x987387a2985282a1a271a25173419521852143709270974082a752a721a74375)) = box27686_20_gram30_run32 := by decide +kernel

private theorem box27686_20_gram30_run : box27686_20_gram29_left.bind (run row27686Orientation.signs 48 0x987387a2985282a1a271a25173419521852143709270974082a752a721a7437571a4a15254a1a471a271a2519231703175215321321052a721a7927671a47652a152a471a271a251967052a721a771a4a1746072765275a152a1a271a451a251) = box27686_20_gram30_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x987387a2985282a1a271a25173419521852143709270974082a752a721a7437571a4a15254a1a471a271a2519231703175215321321052a721a7927671a47652a152a471a271a251967052a721a771a4a1746072765275a152a1a271a451a251 box27686_20_gram30_run0_eq (box27686_20_gram30_run32_eq)

def box27686_20_gram30 : Tree 12 := .close 48 0x987387a2985282a1a271a25173419521852143709270974082a752a721a7437571a4a15254a1a471a271a2519231703175215321321052a721a7927671a47652a152a471a271a251967052a721a771a4a1746072765275a152a1a271a451a251
private theorem box27686_20_gram30_checked : box27686_20_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram30_run (by decide +kernel)

private def box27686_20_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram29_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_20_gram31_run0 : Option (Grid 12) := box27686_20_gram31_run0Rows.map Grid.ofRows
private theorem box27686_20_gram31_run0_eq : (box27686_20_gram29_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_20_gram31_run0 := by decide +kernel

private theorem box27686_20_gram31_run : box27686_20_gram29_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_20_gram31_run0 :=
  box27686_20_gram31_run0_eq

private def box27686_20_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram31_run0 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram31_left : Option (Grid 12) := box27686_20_gram31_leftRows.map Grid.ofRows
private theorem box27686_20_gram31_left_eq : splitChild? row27686Orientation.signs box27686_20_gram31_run0 0 0 3 7 (-53692747327481) false = box27686_20_gram31_left := by decide +kernel

private def box27686_20_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram31_run0 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram31_right : Option (Grid 12) := box27686_20_gram31_rightRows.map Grid.ofRows
private theorem box27686_20_gram31_right_eq : splitChild? row27686Orientation.signs box27686_20_gram31_run0 0 0 3 7 (-53692747327481) true = box27686_20_gram31_right := by decide +kernel

private def box27686_20_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983171309173a47173414370974070317130))).map Grid.toRows)
private def box27686_20_gram32_run0 : Option (Grid 12) := box27686_20_gram32_run0Rows.map Grid.ofRows
private theorem box27686_20_gram32_run0_eq : (box27686_20_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983171309173a47173414370974070317130)) = box27686_20_gram32_run0 := by decide +kernel

private theorem box27686_20_gram32_run : box27686_20_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983171309173a47173414370974070317130) = box27686_20_gram32_run0 :=
  box27686_20_gram32_run0_eq

def box27686_20_gram32 : Tree 12 := .close 13 0x73a88793a3417341983171309173a47173414370974070317130
private theorem box27686_20_gram32_checked : box27686_20_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram32_run (by decide +kernel)

private def box27686_20_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram31_right.bind (run row27686Orientation.signs 24 0x87938091a0419831403191739073a471437197409140713070314031713090734371a071703197407130703143707130))).map Grid.toRows)
private def box27686_20_gram33_run0 : Option (Grid 12) := box27686_20_gram33_run0Rows.map Grid.ofRows
private theorem box27686_20_gram33_run0_eq : (box27686_20_gram31_right.bind (run row27686Orientation.signs 24 0x87938091a0419831403191739073a471437197409140713070314031713090734371a071703197407130703143707130)) = box27686_20_gram33_run0 := by decide +kernel

private theorem box27686_20_gram33_run : box27686_20_gram31_right.bind (run row27686Orientation.signs 24 0x87938091a0419831403191739073a471437197409140713070314031713090734371a071703197407130703143707130) = box27686_20_gram33_run0 :=
  box27686_20_gram33_run0_eq

private def box27686_20_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram33_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram33_left : Option (Grid 12) := box27686_20_gram33_leftRows.map Grid.ofRows
private theorem box27686_20_gram33_left_eq : splitChild? row27686Orientation.signs box27686_20_gram33_run0 0 0 1 10 (93128684350646) false = box27686_20_gram33_left := by decide +kernel

private def box27686_20_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram33_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram33_right : Option (Grid 12) := box27686_20_gram33_rightRows.map Grid.ofRows
private theorem box27686_20_gram33_right_eq : splitChild? row27686Orientation.signs box27686_20_gram33_run0 0 0 1 10 (93128684350646) true = box27686_20_gram33_right := by decide +kernel

private def box27686_20_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram33_left.bind (run row27686Orientation.signs 20 0xa08780a4a09487a380a387938493a983a4714371a341a0419870713073a887a380a3a083a471a341))).map Grid.toRows)
private def box27686_20_gram34_run0 : Option (Grid 12) := box27686_20_gram34_run0Rows.map Grid.ofRows
private theorem box27686_20_gram34_run0_eq : (box27686_20_gram33_left.bind (run row27686Orientation.signs 20 0xa08780a4a09487a380a387938493a983a4714371a341a0419870713073a887a380a3a083a471a341)) = box27686_20_gram34_run0 := by decide +kernel

private theorem box27686_20_gram34_run : box27686_20_gram33_left.bind (run row27686Orientation.signs 20 0xa08780a4a09487a380a387938493a983a4714371a341a0419870713073a887a380a3a083a471a341) = box27686_20_gram34_run0 :=
  box27686_20_gram34_run0_eq

def box27686_20_gram34 : Tree 12 := .close 20 0xa08780a4a09487a380a387938493a983a4714371a341a0419870713073a887a380a3a083a471a341
private theorem box27686_20_gram34_checked : box27686_20_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram34_run (by decide +kernel)

private def box27686_20_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram33_right.bind (run row27686Orientation.signs 11 0xa097a094a983a341a970987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_20_gram35_run0 : Option (Grid 12) := box27686_20_gram35_run0Rows.map Grid.ofRows
private theorem box27686_20_gram35_run0_eq : (box27686_20_gram33_right.bind (run row27686Orientation.signs 11 0xa097a094a983a341a970987087a380a3a471a341a041)) = box27686_20_gram35_run0 := by decide +kernel

private theorem box27686_20_gram35_run : box27686_20_gram33_right.bind (run row27686Orientation.signs 11 0xa097a094a983a341a970987087a380a3a471a341a041) = box27686_20_gram35_run0 :=
  box27686_20_gram35_run0_eq

def box27686_20_gram35 : Tree 12 := .close 11 0xa097a094a983a341a970987087a380a3a471a341a041
private theorem box27686_20_gram35_checked : box27686_20_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram33_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram35_run (by decide +kernel)

def box27686_20_gram33 : Tree 12 := .split 24 0x87938091a0419831403191739073a471437197409140713070314031713090734371a071703197407130703143707130 1 10 (93128684350646) box27686_20_gram34 box27686_20_gram35
private theorem box27686_20_gram33_checked : box27686_20_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram33_run box27686_20_gram33_left_eq box27686_20_gram33_right_eq box27686_20_gram34_checked box27686_20_gram35_checked

def box27686_20_gram31 : Tree 12 := .split 1 0xa974 3 7 (-53692747327481) box27686_20_gram32 box27686_20_gram33
private theorem box27686_20_gram31_checked : box27686_20_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram31_run box27686_20_gram31_left_eq box27686_20_gram31_right_eq box27686_20_gram32_checked box27686_20_gram33_checked

def box27686_20_gram29 : Tree 12 := .split 11 0x43915471217091749541703197407130547175417041 1 10 (70221029188514) box27686_20_gram30 box27686_20_gram31
private theorem box27686_20_gram29_checked : box27686_20_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram28_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram29_run box27686_20_gram29_left_eq box27686_20_gram29_right_eq box27686_20_gram30_checked box27686_20_gram31_checked

private theorem box27686_20_gram36_run : box27686_20_gram28_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram28_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram28_right

private def box27686_20_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram28_right 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram36_left : Option (Grid 12) := box27686_20_gram36_leftRows.map Grid.ofRows
private theorem box27686_20_gram36_left_eq : splitChild? row27686Orientation.signs box27686_20_gram28_right 0 0 1 10 (70221029188514) false = box27686_20_gram36_left := by decide +kernel

private def box27686_20_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram28_right 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram36_right : Option (Grid 12) := box27686_20_gram36_rightRows.map Grid.ofRows
private theorem box27686_20_gram36_right_eq : splitChild? row27686Orientation.signs box27686_20_gram28_right 0 0 1 10 (70221029188514) true = box27686_20_gram36_right := by decide +kernel

private theorem box27686_20_gram37_run : box27686_20_gram36_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram36_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram36_left

private def box27686_20_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram36_left 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram37_left : Option (Grid 12) := box27686_20_gram37_leftRows.map Grid.ofRows
private theorem box27686_20_gram37_left_eq : splitChild? row27686Orientation.signs box27686_20_gram36_left 0 0 3 7 (-53692747327481) false = box27686_20_gram37_left := by decide +kernel

private def box27686_20_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram36_left 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram37_right : Option (Grid 12) := box27686_20_gram37_rightRows.map Grid.ofRows
private theorem box27686_20_gram37_right_eq : splitChild? row27686Orientation.signs box27686_20_gram36_left 0 0 3 7 (-53692747327481) true = box27686_20_gram37_right := by decide +kernel

private theorem box27686_20_gram38_run : box27686_20_gram37_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram37_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram37_left

private def box27686_20_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram37_left 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram38_left : Option (Grid 12) := box27686_20_gram38_leftRows.map Grid.ofRows
private theorem box27686_20_gram38_left_eq : splitChild? row27686Orientation.signs box27686_20_gram37_left 0 0 1 7 (-138943994674911) false = box27686_20_gram38_left := by decide +kernel

private def box27686_20_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram37_left 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram38_right : Option (Grid 12) := box27686_20_gram38_rightRows.map Grid.ofRows
private theorem box27686_20_gram38_right_eq : splitChild? row27686Orientation.signs box27686_20_gram37_left 0 0 1 7 (-138943994674911) true = box27686_20_gram38_right := by decide +kernel

private def box27686_20_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram38_left.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_20_gram39_run0 : Option (Grid 12) := box27686_20_gram39_run0Rows.map Grid.ofRows
private theorem box27686_20_gram39_run0_eq : (box27686_20_gram38_left.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_20_gram39_run0 := by decide +kernel

private theorem box27686_20_gram39_run : box27686_20_gram38_left.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_20_gram39_run0 :=
  box27686_20_gram39_run0_eq

def box27686_20_gram39 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_20_gram39_checked : box27686_20_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram39_run (by decide +kernel)

private def box27686_20_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram38_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_20_gram40_run0 : Option (Grid 12) := box27686_20_gram40_run0Rows.map Grid.ofRows
private theorem box27686_20_gram40_run0_eq : (box27686_20_gram38_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_20_gram40_run0 := by decide +kernel

private theorem box27686_20_gram40_run : box27686_20_gram38_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_20_gram40_run0 :=
  box27686_20_gram40_run0_eq

def box27686_20_gram40 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_20_gram40_checked : box27686_20_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram38_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram40_run (by decide +kernel)

def box27686_20_gram38 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram39 box27686_20_gram40
private theorem box27686_20_gram38_checked : box27686_20_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram37_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram38_run box27686_20_gram38_left_eq box27686_20_gram38_right_eq box27686_20_gram39_checked box27686_20_gram40_checked

private theorem box27686_20_gram41_run : box27686_20_gram37_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram37_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram37_right

private def box27686_20_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram37_right 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram41_left : Option (Grid 12) := box27686_20_gram41_leftRows.map Grid.ofRows
private theorem box27686_20_gram41_left_eq : splitChild? row27686Orientation.signs box27686_20_gram37_right 0 0 1 7 (-138943994674911) false = box27686_20_gram41_left := by decide +kernel

private def box27686_20_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram37_right 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram41_right : Option (Grid 12) := box27686_20_gram41_rightRows.map Grid.ofRows
private theorem box27686_20_gram41_right_eq : splitChild? row27686Orientation.signs box27686_20_gram37_right 0 0 1 7 (-138943994674911) true = box27686_20_gram41_right := by decide +kernel

private def box27686_20_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram41_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_20_gram42_run0 : Option (Grid 12) := box27686_20_gram42_run0Rows.map Grid.ofRows
private theorem box27686_20_gram42_run0_eq : (box27686_20_gram41_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_20_gram42_run0 := by decide +kernel

private theorem box27686_20_gram42_run : box27686_20_gram41_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_20_gram42_run0 :=
  box27686_20_gram42_run0_eq

def box27686_20_gram42 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_20_gram42_checked : box27686_20_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram41_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram42_run (by decide +kernel)

private def box27686_20_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram41_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031))).map Grid.toRows)
private def box27686_20_gram43_run0 : Option (Grid 12) := box27686_20_gram43_run0Rows.map Grid.ofRows
private theorem box27686_20_gram43_run0_eq : (box27686_20_gram41_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031)) = box27686_20_gram43_run0 := by decide +kernel

private theorem box27686_20_gram43_run : box27686_20_gram41_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031) = box27686_20_gram43_run0 :=
  box27686_20_gram43_run0_eq

def box27686_20_gram43 : Tree 12 := .close 10 0x73a8879398319173974097419173a37197417031
private theorem box27686_20_gram43_checked : box27686_20_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram41_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram43_run (by decide +kernel)

def box27686_20_gram41 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram42 box27686_20_gram43
private theorem box27686_20_gram41_checked : box27686_20_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram41_run box27686_20_gram41_left_eq box27686_20_gram41_right_eq box27686_20_gram42_checked box27686_20_gram43_checked

def box27686_20_gram37 : Tree 12 := .split 0 0x0 3 7 (-53692747327481) box27686_20_gram38 box27686_20_gram41
private theorem box27686_20_gram37_checked : box27686_20_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram37_run box27686_20_gram37_left_eq box27686_20_gram37_right_eq box27686_20_gram38_checked box27686_20_gram41_checked

private theorem box27686_20_gram44_run : box27686_20_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram36_right

private def box27686_20_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram36_right 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram44_left : Option (Grid 12) := box27686_20_gram44_leftRows.map Grid.ofRows
private theorem box27686_20_gram44_left_eq : splitChild? row27686Orientation.signs box27686_20_gram36_right 0 0 3 7 (-53692747327481) false = box27686_20_gram44_left := by decide +kernel

private def box27686_20_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram36_right 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram44_right : Option (Grid 12) := box27686_20_gram44_rightRows.map Grid.ofRows
private theorem box27686_20_gram44_right_eq : splitChild? row27686Orientation.signs box27686_20_gram36_right 0 0 3 7 (-53692747327481) true = box27686_20_gram44_right := by decide +kernel

private theorem box27686_20_gram45_run : box27686_20_gram44_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram44_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram44_left

private def box27686_20_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram44_left 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram45_left : Option (Grid 12) := box27686_20_gram45_leftRows.map Grid.ofRows
private theorem box27686_20_gram45_left_eq : splitChild? row27686Orientation.signs box27686_20_gram44_left 0 0 1 7 (-138943994674911) false = box27686_20_gram45_left := by decide +kernel

private def box27686_20_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram44_left 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram45_right : Option (Grid 12) := box27686_20_gram45_rightRows.map Grid.ofRows
private theorem box27686_20_gram45_right_eq : splitChild? row27686Orientation.signs box27686_20_gram44_left 0 0 1 7 (-138943994674911) true = box27686_20_gram45_right := by decide +kernel

private def box27686_20_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram45_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_20_gram46_run0 : Option (Grid 12) := box27686_20_gram46_run0Rows.map Grid.ofRows
private theorem box27686_20_gram46_run0_eq : (box27686_20_gram45_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_20_gram46_run0 := by decide +kernel

private theorem box27686_20_gram46_run : box27686_20_gram45_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_20_gram46_run0 :=
  box27686_20_gram46_run0_eq

def box27686_20_gram46 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_20_gram46_checked : box27686_20_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram45_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram46_run (by decide +kernel)

private def box27686_20_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram45_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram47_run0 : Option (Grid 12) := box27686_20_gram47_run0Rows.map Grid.ofRows
private theorem box27686_20_gram47_run0_eq : (box27686_20_gram45_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_20_gram47_run0 := by decide +kernel

private theorem box27686_20_gram47_run : box27686_20_gram45_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_20_gram47_run0 :=
  box27686_20_gram47_run0_eq

def box27686_20_gram47 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_20_gram47_checked : box27686_20_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram45_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram47_run (by decide +kernel)

def box27686_20_gram45 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram46 box27686_20_gram47
private theorem box27686_20_gram45_checked : box27686_20_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram44_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram45_run box27686_20_gram45_left_eq box27686_20_gram45_right_eq box27686_20_gram46_checked box27686_20_gram47_checked

private theorem box27686_20_gram48_run : box27686_20_gram44_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram44_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram44_right

private def box27686_20_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram44_right 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram48_left : Option (Grid 12) := box27686_20_gram48_leftRows.map Grid.ofRows
private theorem box27686_20_gram48_left_eq : splitChild? row27686Orientation.signs box27686_20_gram44_right 0 0 1 7 (-138943994674911) false = box27686_20_gram48_left := by decide +kernel

private def box27686_20_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram44_right 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram48_right : Option (Grid 12) := box27686_20_gram48_rightRows.map Grid.ofRows
private theorem box27686_20_gram48_right_eq : splitChild? row27686Orientation.signs box27686_20_gram44_right 0 0 1 7 (-138943994674911) true = box27686_20_gram48_right := by decide +kernel

private def box27686_20_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram48_left.bind (run row27686Orientation.signs 20 0x73a88793983173a8879391739831974091409173a3417341403197404371435154a1a47197417031))).map Grid.toRows)
private def box27686_20_gram49_run0 : Option (Grid 12) := box27686_20_gram49_run0Rows.map Grid.ofRows
private theorem box27686_20_gram49_run0_eq : (box27686_20_gram48_left.bind (run row27686Orientation.signs 20 0x73a88793983173a8879391739831974091409173a3417341403197404371435154a1a47197417031)) = box27686_20_gram49_run0 := by decide +kernel

private theorem box27686_20_gram49_run : box27686_20_gram48_left.bind (run row27686Orientation.signs 20 0x73a88793983173a8879391739831974091409173a3417341403197404371435154a1a47197417031) = box27686_20_gram49_run0 :=
  box27686_20_gram49_run0_eq

def box27686_20_gram49 : Tree 12 := .close 20 0x73a88793983173a8879391739831974091409173a3417341403197404371435154a1a47197417031
private theorem box27686_20_gram49_checked : box27686_20_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram49_run (by decide +kernel)

private def box27686_20_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram48_right.bind (run row27686Orientation.signs 18 0x73a88793a3719831974091737031974091407341403143719741437575a154a1a4717031))).map Grid.toRows)
private def box27686_20_gram50_run0 : Option (Grid 12) := box27686_20_gram50_run0Rows.map Grid.ofRows
private theorem box27686_20_gram50_run0_eq : (box27686_20_gram48_right.bind (run row27686Orientation.signs 18 0x73a88793a3719831974091737031974091407341403143719741437575a154a1a4717031)) = box27686_20_gram50_run0 := by decide +kernel

private theorem box27686_20_gram50_run : box27686_20_gram48_right.bind (run row27686Orientation.signs 18 0x73a88793a3719831974091737031974091407341403143719741437575a154a1a4717031) = box27686_20_gram50_run0 :=
  box27686_20_gram50_run0_eq

def box27686_20_gram50 : Tree 12 := .close 18 0x73a88793a3719831974091737031974091407341403143719741437575a154a1a4717031
private theorem box27686_20_gram50_checked : box27686_20_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram48_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram50_run (by decide +kernel)

def box27686_20_gram48 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram49 box27686_20_gram50
private theorem box27686_20_gram48_checked : box27686_20_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram44_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram48_run box27686_20_gram48_left_eq box27686_20_gram48_right_eq box27686_20_gram49_checked box27686_20_gram50_checked

def box27686_20_gram44 : Tree 12 := .split 0 0x0 3 7 (-53692747327481) box27686_20_gram45 box27686_20_gram48
private theorem box27686_20_gram44_checked : box27686_20_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram44_run box27686_20_gram44_left_eq box27686_20_gram44_right_eq box27686_20_gram45_checked box27686_20_gram48_checked

def box27686_20_gram36 : Tree 12 := .split 0 0x0 1 10 (70221029188514) box27686_20_gram37 box27686_20_gram44
private theorem box27686_20_gram36_checked : box27686_20_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram28_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram36_run box27686_20_gram36_left_eq box27686_20_gram36_right_eq box27686_20_gram37_checked box27686_20_gram44_checked

def box27686_20_gram28 : Tree 12 := .split 0 0x0 1 7 (-161851649837043) box27686_20_gram29 box27686_20_gram36
private theorem box27686_20_gram28_checked : box27686_20_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram28_run box27686_20_gram28_left_eq box27686_20_gram28_right_eq box27686_20_gram29_checked box27686_20_gram36_checked

private theorem box27686_20_gram51_run : box27686_20_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram27_right

private def box27686_20_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram27_right 0 0 1 7 (-161851649837043) false).map Grid.toRows)
private def box27686_20_gram51_left : Option (Grid 12) := box27686_20_gram51_leftRows.map Grid.ofRows
private theorem box27686_20_gram51_left_eq : splitChild? row27686Orientation.signs box27686_20_gram27_right 0 0 1 7 (-161851649837043) false = box27686_20_gram51_left := by decide +kernel

private def box27686_20_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram27_right 0 0 1 7 (-161851649837043) true).map Grid.toRows)
private def box27686_20_gram51_right : Option (Grid 12) := box27686_20_gram51_rightRows.map Grid.ofRows
private theorem box27686_20_gram51_right_eq : splitChild? row27686Orientation.signs box27686_20_gram27_right 0 0 1 7 (-161851649837043) true = box27686_20_gram51_right := by decide +kernel

private def box27686_20_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram51_left.bind (run row27686Orientation.signs 32 0x82a7213032108793927391737031403198217321974071302130321082a79273917390734371a271703173219740713021303210732170214370713021303210907321303210974092302130321021a732717041))).map Grid.toRows)
private def box27686_20_gram52_run0 : Option (Grid 12) := box27686_20_gram52_run0Rows.map Grid.ofRows
private theorem box27686_20_gram52_run0_eq : (box27686_20_gram51_left.bind (run row27686Orientation.signs 32 0x82a7213032108793927391737031403198217321974071302130321082a79273917390734371a271703173219740713021303210732170214370713021303210907321303210974092302130321021a732717041)) = box27686_20_gram52_run0 := by decide +kernel

private def box27686_20_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram52_run0.bind (run row27686Orientation.signs 10 0x82a7213032108793927391737031403198217321))).map Grid.toRows)
private def box27686_20_gram52_run32 : Option (Grid 12) := box27686_20_gram52_run32Rows.map Grid.ofRows
private theorem box27686_20_gram52_run32_eq : (box27686_20_gram52_run0.bind (run row27686Orientation.signs 10 0x82a7213032108793927391737031403198217321)) = box27686_20_gram52_run32 := by decide +kernel

private theorem box27686_20_gram52_run : box27686_20_gram51_left.bind (run row27686Orientation.signs 42 0x82a7213032108793927391737031403198217321974071302130321082a79273917390734371a271703173219740713021303210732170214370713021303210907321303210974092302130321021a732717041) = box27686_20_gram52_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x82a7213032108793927391737031403198217321974071302130321082a79273917390734371a271703173219740713021303210732170214370713021303210907321303210974092302130321021a732717041 box27686_20_gram52_run0_eq (box27686_20_gram52_run32_eq)

private def box27686_20_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram52_run32 0 0 1 10 (71719483947457) false).map Grid.toRows)
private def box27686_20_gram52_left : Option (Grid 12) := box27686_20_gram52_leftRows.map Grid.ofRows
private theorem box27686_20_gram52_left_eq : splitChild? row27686Orientation.signs box27686_20_gram52_run32 0 0 1 10 (71719483947457) false = box27686_20_gram52_left := by decide +kernel

private def box27686_20_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram52_run32 0 0 1 10 (71719483947457) true).map Grid.toRows)
private def box27686_20_gram52_right : Option (Grid 12) := box27686_20_gram52_rightRows.map Grid.ofRows
private theorem box27686_20_gram52_right_eq : splitChild? row27686Orientation.signs box27686_20_gram52_run32 0 0 1 10 (71719483947457) true = box27686_20_gram52_right := by decide +kernel

private def box27686_20_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram52_left.bind (run row27686Orientation.signs 3 0x82a1a271a251))).map Grid.toRows)
private def box27686_20_gram53_run0 : Option (Grid 12) := box27686_20_gram53_run0Rows.map Grid.ofRows
private theorem box27686_20_gram53_run0_eq : (box27686_20_gram52_left.bind (run row27686Orientation.signs 3 0x82a1a271a251)) = box27686_20_gram53_run0 := by decide +kernel

private theorem box27686_20_gram53_run : box27686_20_gram52_left.bind (run row27686Orientation.signs 3 0x82a1a271a251) = box27686_20_gram53_run0 :=
  box27686_20_gram53_run0_eq

def box27686_20_gram53 : Tree 12 := .close 3 0x82a1a271a251
private theorem box27686_20_gram53_checked : box27686_20_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram53_run (by decide +kernel)

private def box27686_20_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram52_right.bind (run row27686Orientation.signs 32 0x73a88793a3419821732197407130213073a882a7879392739173a471a2713271703198217321713073a882a78793a3414031982182a7879392739173a4714371982197407130))).map Grid.toRows)
private def box27686_20_gram54_run0 : Option (Grid 12) := box27686_20_gram54_run0Rows.map Grid.ofRows
private theorem box27686_20_gram54_run0_eq : (box27686_20_gram52_right.bind (run row27686Orientation.signs 32 0x73a88793a3419821732197407130213073a882a7879392739173a471a2713271703198217321713073a882a78793a3414031982182a7879392739173a4714371982197407130)) = box27686_20_gram54_run0 := by decide +kernel

private def box27686_20_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram54_run0.bind (run row27686Orientation.signs 3 0x73a88793a341))).map Grid.toRows)
private def box27686_20_gram54_run32 : Option (Grid 12) := box27686_20_gram54_run32Rows.map Grid.ofRows
private theorem box27686_20_gram54_run32_eq : (box27686_20_gram54_run0.bind (run row27686Orientation.signs 3 0x73a88793a341)) = box27686_20_gram54_run32 := by decide +kernel

private theorem box27686_20_gram54_run : box27686_20_gram52_right.bind (run row27686Orientation.signs 35 0x73a88793a3419821732197407130213073a882a7879392739173a471a2713271703198217321713073a882a78793a3414031982182a7879392739173a4714371982197407130) = box27686_20_gram54_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x73a88793a3419821732197407130213073a882a7879392739173a471a2713271703198217321713073a882a78793a3414031982182a7879392739173a4714371982197407130 box27686_20_gram54_run0_eq (box27686_20_gram54_run32_eq)

def box27686_20_gram54 : Tree 12 := .close 35 0x73a88793a3419821732197407130213073a882a7879392739173a471a2713271703198217321713073a882a78793a3414031982182a7879392739173a4714371982197407130
private theorem box27686_20_gram54_checked : box27686_20_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram54_run (by decide +kernel)

def box27686_20_gram52 : Tree 12 := .split 42 0x82a7213032108793927391737031403198217321974071302130321082a79273917390734371a271703173219740713021303210732170214370713021303210907321303210974092302130321021a732717041 1 10 (71719483947457) box27686_20_gram53 box27686_20_gram54
private theorem box27686_20_gram52_checked : box27686_20_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram51_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram52_run box27686_20_gram52_left_eq box27686_20_gram52_right_eq box27686_20_gram53_checked box27686_20_gram54_checked

private theorem box27686_20_gram55_run : box27686_20_gram51_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram51_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram51_right

private def box27686_20_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram51_right 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram55_left : Option (Grid 12) := box27686_20_gram55_leftRows.map Grid.ofRows
private theorem box27686_20_gram55_left_eq : splitChild? row27686Orientation.signs box27686_20_gram51_right 0 0 1 10 (70221029188514) false = box27686_20_gram55_left := by decide +kernel

private def box27686_20_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram51_right 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram55_right : Option (Grid 12) := box27686_20_gram55_rightRows.map Grid.ofRows
private theorem box27686_20_gram55_right_eq : splitChild? row27686Orientation.signs box27686_20_gram51_right 0 0 1 10 (70221029188514) true = box27686_20_gram55_right := by decide +kernel

private theorem box27686_20_gram56_run : box27686_20_gram55_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram55_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram55_left

private def box27686_20_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram55_left 0 0 3 7 (-6172800511338) false).map Grid.toRows)
private def box27686_20_gram56_left : Option (Grid 12) := box27686_20_gram56_leftRows.map Grid.ofRows
private theorem box27686_20_gram56_left_eq : splitChild? row27686Orientation.signs box27686_20_gram55_left 0 0 3 7 (-6172800511338) false = box27686_20_gram56_left := by decide +kernel

private def box27686_20_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram55_left 0 0 3 7 (-6172800511338) true).map Grid.toRows)
private def box27686_20_gram56_right : Option (Grid 12) := box27686_20_gram56_rightRows.map Grid.ofRows
private theorem box27686_20_gram56_right_eq : splitChild? row27686Orientation.signs box27686_20_gram55_left 0 0 3 7 (-6172800511338) true = box27686_20_gram56_right := by decide +kernel

private theorem box27686_20_gram57_run : box27686_20_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram56_left

private def box27686_20_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram56_left 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram57_left : Option (Grid 12) := box27686_20_gram57_leftRows.map Grid.ofRows
private theorem box27686_20_gram57_left_eq : splitChild? row27686Orientation.signs box27686_20_gram56_left 0 0 1 7 (-138943994674911) false = box27686_20_gram57_left := by decide +kernel

private def box27686_20_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram56_left 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram57_right : Option (Grid 12) := box27686_20_gram57_rightRows.map Grid.ofRows
private theorem box27686_20_gram57_right_eq : splitChild? row27686Orientation.signs box27686_20_gram56_left 0 0 1 7 (-138943994674911) true = box27686_20_gram57_right := by decide +kernel

private def box27686_20_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram57_left.bind (run row27686Orientation.signs 11 0xa083403197404371a34143704351a471547197417031))).map Grid.toRows)
private def box27686_20_gram58_run0 : Option (Grid 12) := box27686_20_gram58_run0Rows.map Grid.ofRows
private theorem box27686_20_gram58_run0_eq : (box27686_20_gram57_left.bind (run row27686Orientation.signs 11 0xa083403197404371a34143704351a471547197417031)) = box27686_20_gram58_run0 := by decide +kernel

private theorem box27686_20_gram58_run : box27686_20_gram57_left.bind (run row27686Orientation.signs 11 0xa083403197404371a34143704351a471547197417031) = box27686_20_gram58_run0 :=
  box27686_20_gram58_run0_eq

private def box27686_20_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram58_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram58_left : Option (Grid 12) := box27686_20_gram58_leftRows.map Grid.ofRows
private theorem box27686_20_gram58_left_eq : splitChild? row27686Orientation.signs box27686_20_gram58_run0 0 0 1 10 (47313374026382) false = box27686_20_gram58_left := by decide +kernel

private def box27686_20_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram58_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram58_right : Option (Grid 12) := box27686_20_gram58_rightRows.map Grid.ofRows
private theorem box27686_20_gram58_right_eq : splitChild? row27686Orientation.signs box27686_20_gram58_run0 0 0 1 10 (47313374026382) true = box27686_20_gram58_right := by decide +kernel

private def box27686_20_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram58_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_20_gram59_run0 : Option (Grid 12) := box27686_20_gram59_run0Rows.map Grid.ofRows
private theorem box27686_20_gram59_run0_eq : (box27686_20_gram58_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_20_gram59_run0 := by decide +kernel

private theorem box27686_20_gram59_run : box27686_20_gram58_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_20_gram59_run0 :=
  box27686_20_gram59_run0_eq

def box27686_20_gram59 : Tree 12 := .close 2 0x517275a1
private theorem box27686_20_gram59_checked : box27686_20_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram59_run (by decide +kernel)

private def box27686_20_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram58_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_20_gram60_run0 : Option (Grid 12) := box27686_20_gram60_run0Rows.map Grid.ofRows
private theorem box27686_20_gram60_run0_eq : (box27686_20_gram58_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471)) = box27686_20_gram60_run0 := by decide +kernel

private theorem box27686_20_gram60_run : box27686_20_gram58_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471) = box27686_20_gram60_run0 :=
  box27686_20_gram60_run0_eq

def box27686_20_gram60 : Tree 12 := .close 8 0x987387a1987087a380a3a341a041a471
private theorem box27686_20_gram60_checked : box27686_20_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram60_run (by decide +kernel)

def box27686_20_gram58 : Tree 12 := .split 11 0xa083403197404371a34143704351a471547197417031 1 10 (47313374026382) box27686_20_gram59 box27686_20_gram60
private theorem box27686_20_gram58_checked : box27686_20_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram58_run box27686_20_gram58_left_eq box27686_20_gram58_right_eq box27686_20_gram59_checked box27686_20_gram60_checked

private def box27686_20_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram57_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_20_gram61_run0 : Option (Grid 12) := box27686_20_gram61_run0Rows.map Grid.ofRows
private theorem box27686_20_gram61_run0_eq : (box27686_20_gram57_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_20_gram61_run0 := by decide +kernel

private theorem box27686_20_gram61_run : box27686_20_gram57_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_20_gram61_run0 :=
  box27686_20_gram61_run0_eq

private def box27686_20_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram61_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram61_left : Option (Grid 12) := box27686_20_gram61_leftRows.map Grid.ofRows
private theorem box27686_20_gram61_left_eq : splitChild? row27686Orientation.signs box27686_20_gram61_run0 0 0 1 10 (47313374026382) false = box27686_20_gram61_left := by decide +kernel

private def box27686_20_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram61_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram61_right : Option (Grid 12) := box27686_20_gram61_rightRows.map Grid.ofRows
private theorem box27686_20_gram61_right_eq : splitChild? row27686Orientation.signs box27686_20_gram61_run0 0 0 1 10 (47313374026382) true = box27686_20_gram61_right := by decide +kernel

private def box27686_20_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram62_run0 : Option (Grid 12) := box27686_20_gram62_run0Rows.map Grid.ofRows
private theorem box27686_20_gram62_run0_eq : (box27686_20_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_20_gram62_run0 := by decide +kernel

private theorem box27686_20_gram62_run : box27686_20_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_20_gram62_run0 :=
  box27686_20_gram62_run0_eq

def box27686_20_gram62 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_20_gram62_checked : box27686_20_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram62_run (by decide +kernel)

private def box27686_20_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram61_right.bind (run row27686Orientation.signs 20 0x87418490981084a791738173807387a1974087a384939741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram63_run0 : Option (Grid 12) := box27686_20_gram63_run0Rows.map Grid.ofRows
private theorem box27686_20_gram63_run0_eq : (box27686_20_gram61_right.bind (run row27686Orientation.signs 20 0x87418490981084a791738173807387a1974087a384939741a341403191434371437575a154a1a471)) = box27686_20_gram63_run0 := by decide +kernel

private theorem box27686_20_gram63_run : box27686_20_gram61_right.bind (run row27686Orientation.signs 20 0x87418490981084a791738173807387a1974087a384939741a341403191434371437575a154a1a471) = box27686_20_gram63_run0 :=
  box27686_20_gram63_run0_eq

def box27686_20_gram63 : Tree 12 := .close 20 0x87418490981084a791738173807387a1974087a384939741a341403191434371437575a154a1a471
private theorem box27686_20_gram63_checked : box27686_20_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram63_run (by decide +kernel)

def box27686_20_gram61 : Tree 12 := .split 2 0x54717031 1 10 (47313374026382) box27686_20_gram62 box27686_20_gram63
private theorem box27686_20_gram61_checked : box27686_20_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram61_run box27686_20_gram61_left_eq box27686_20_gram61_right_eq box27686_20_gram62_checked box27686_20_gram63_checked

def box27686_20_gram57 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram58 box27686_20_gram61
private theorem box27686_20_gram57_checked : box27686_20_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram57_run box27686_20_gram57_left_eq box27686_20_gram57_right_eq box27686_20_gram58_checked box27686_20_gram61_checked

private def box27686_20_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram56_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_20_gram64_run0 : Option (Grid 12) := box27686_20_gram64_run0Rows.map Grid.ofRows
private theorem box27686_20_gram64_run0_eq : (box27686_20_gram56_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_20_gram64_run0 := by decide +kernel

private theorem box27686_20_gram64_run : box27686_20_gram56_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_20_gram64_run0 :=
  box27686_20_gram64_run0_eq

private def box27686_20_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram64_run0 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram64_left : Option (Grid 12) := box27686_20_gram64_leftRows.map Grid.ofRows
private theorem box27686_20_gram64_left_eq : splitChild? row27686Orientation.signs box27686_20_gram64_run0 0 0 1 7 (-138943994674911) false = box27686_20_gram64_left := by decide +kernel

private def box27686_20_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram64_run0 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram64_right : Option (Grid 12) := box27686_20_gram64_rightRows.map Grid.ofRows
private theorem box27686_20_gram64_right_eq : splitChild? row27686Orientation.signs box27686_20_gram64_run0 0 0 1 7 (-138943994674911) true = box27686_20_gram64_right := by decide +kernel

private def box27686_20_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram64_left.bind (run row27686Orientation.signs 5 0x43709740a47197417031))).map Grid.toRows)
private def box27686_20_gram65_run0 : Option (Grid 12) := box27686_20_gram65_run0Rows.map Grid.ofRows
private theorem box27686_20_gram65_run0_eq : (box27686_20_gram64_left.bind (run row27686Orientation.signs 5 0x43709740a47197417031)) = box27686_20_gram65_run0 := by decide +kernel

private theorem box27686_20_gram65_run : box27686_20_gram64_left.bind (run row27686Orientation.signs 5 0x43709740a47197417031) = box27686_20_gram65_run0 :=
  box27686_20_gram65_run0_eq

private def box27686_20_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram65_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram65_left : Option (Grid 12) := box27686_20_gram65_leftRows.map Grid.ofRows
private theorem box27686_20_gram65_left_eq : splitChild? row27686Orientation.signs box27686_20_gram65_run0 0 0 1 10 (47313374026382) false = box27686_20_gram65_left := by decide +kernel

private def box27686_20_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram65_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram65_right : Option (Grid 12) := box27686_20_gram65_rightRows.map Grid.ofRows
private theorem box27686_20_gram65_right_eq : splitChild? row27686Orientation.signs box27686_20_gram65_run0 0 0 1 10 (47313374026382) true = box27686_20_gram65_right := by decide +kernel

private def box27686_20_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram65_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_20_gram66_run0 : Option (Grid 12) := box27686_20_gram66_run0Rows.map Grid.ofRows
private theorem box27686_20_gram66_run0_eq : (box27686_20_gram65_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_20_gram66_run0 := by decide +kernel

private theorem box27686_20_gram66_run : box27686_20_gram65_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_20_gram66_run0 :=
  box27686_20_gram66_run0_eq

def box27686_20_gram66 : Tree 12 := .close 2 0x517275a1
private theorem box27686_20_gram66_checked : box27686_20_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram66_run (by decide +kernel)

private def box27686_20_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram65_right.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_20_gram67_run0 : Option (Grid 12) := box27686_20_gram67_run0Rows.map Grid.ofRows
private theorem box27686_20_gram67_run0_eq : (box27686_20_gram65_right.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341)) = box27686_20_gram67_run0 := by decide +kernel

private theorem box27686_20_gram67_run : box27686_20_gram65_right.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341) = box27686_20_gram67_run0 :=
  box27686_20_gram67_run0_eq

def box27686_20_gram67 : Tree 12 := .close 9 0x987387a1987087a38073a34187a3a471a341
private theorem box27686_20_gram67_checked : box27686_20_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram67_run (by decide +kernel)

def box27686_20_gram65 : Tree 12 := .split 5 0x43709740a47197417031 1 10 (47313374026382) box27686_20_gram66 box27686_20_gram67
private theorem box27686_20_gram65_checked : box27686_20_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram65_run box27686_20_gram65_left_eq box27686_20_gram65_right_eq box27686_20_gram66_checked box27686_20_gram67_checked

private def box27686_20_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_20_gram68_run0 : Option (Grid 12) := box27686_20_gram68_run0Rows.map Grid.ofRows
private theorem box27686_20_gram68_run0_eq : (box27686_20_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_20_gram68_run0 := by decide +kernel

private theorem box27686_20_gram68_run : box27686_20_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_20_gram68_run0 :=
  box27686_20_gram68_run0_eq

private def box27686_20_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram68_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram68_left : Option (Grid 12) := box27686_20_gram68_leftRows.map Grid.ofRows
private theorem box27686_20_gram68_left_eq : splitChild? row27686Orientation.signs box27686_20_gram68_run0 0 0 1 10 (47313374026382) false = box27686_20_gram68_left := by decide +kernel

private def box27686_20_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram68_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram68_right : Option (Grid 12) := box27686_20_gram68_rightRows.map Grid.ofRows
private theorem box27686_20_gram68_right_eq : splitChild? row27686Orientation.signs box27686_20_gram68_run0 0 0 1 10 (47313374026382) true = box27686_20_gram68_right := by decide +kernel

private def box27686_20_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram68_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_20_gram69_run0 : Option (Grid 12) := box27686_20_gram69_run0Rows.map Grid.ofRows
private theorem box27686_20_gram69_run0_eq : (box27686_20_gram68_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_20_gram69_run0 := by decide +kernel

private theorem box27686_20_gram69_run : box27686_20_gram68_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_20_gram69_run0 :=
  box27686_20_gram69_run0_eq

private def box27686_20_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram69_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram69_left : Option (Grid 12) := box27686_20_gram69_leftRows.map Grid.ofRows
private theorem box27686_20_gram69_left_eq : splitChild? row27686Orientation.signs box27686_20_gram69_run0 0 0 3 7 (5707186192698) false = box27686_20_gram69_left := by decide +kernel

private def box27686_20_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram69_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram69_right : Option (Grid 12) := box27686_20_gram69_rightRows.map Grid.ofRows
private theorem box27686_20_gram69_right_eq : splitChild? row27686Orientation.signs box27686_20_gram69_run0 0 0 3 7 (5707186192698) true = box27686_20_gram69_right := by decide +kernel

private def box27686_20_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram69_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a34140319173437197404375))).map Grid.toRows)
private def box27686_20_gram70_run0 : Option (Grid 12) := box27686_20_gram70_run0Rows.map Grid.ofRows
private theorem box27686_20_gram70_run0_eq : (box27686_20_gram69_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a34140319173437197404375)) = box27686_20_gram70_run0 := by decide +kernel

private theorem box27686_20_gram70_run : box27686_20_gram69_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a34140319173437197404375) = box27686_20_gram70_run0 :=
  box27686_20_gram70_run0_eq

def box27686_20_gram70 : Tree 12 := .close 11 0x987387a19871974087a3a34140319173437197404375
private theorem box27686_20_gram70_checked : box27686_20_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram70_run (by decide +kernel)

private def box27686_20_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031))).map Grid.toRows)
private def box27686_20_gram71_run0 : Option (Grid 12) := box27686_20_gram71_run0Rows.map Grid.ofRows
private theorem box27686_20_gram71_run0_eq : (box27686_20_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031)) = box27686_20_gram71_run0 := by decide +kernel

private theorem box27686_20_gram71_run : box27686_20_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341437143707031) = box27686_20_gram71_run0 :=
  box27686_20_gram71_run0_eq

def box27686_20_gram71 : Tree 12 := .close 9 0x987387a19871974087a3a341437143707031
private theorem box27686_20_gram71_checked : box27686_20_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram71_run (by decide +kernel)

def box27686_20_gram69 : Tree 12 := .split 3 0x75a154a1a471 3 7 (5707186192698) box27686_20_gram70 box27686_20_gram71
private theorem box27686_20_gram69_checked : box27686_20_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram69_run box27686_20_gram69_left_eq box27686_20_gram69_right_eq box27686_20_gram70_checked box27686_20_gram71_checked

private def box27686_20_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram68_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_20_gram72_run0 : Option (Grid 12) := box27686_20_gram72_run0Rows.map Grid.ofRows
private theorem box27686_20_gram72_run0_eq : (box27686_20_gram68_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_20_gram72_run0 := by decide +kernel

private theorem box27686_20_gram72_run : box27686_20_gram68_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_20_gram72_run0 :=
  box27686_20_gram72_run0_eq

private def box27686_20_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram72_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram72_left : Option (Grid 12) := box27686_20_gram72_leftRows.map Grid.ofRows
private theorem box27686_20_gram72_left_eq : splitChild? row27686Orientation.signs box27686_20_gram72_run0 0 0 3 7 (5707186192698) false = box27686_20_gram72_left := by decide +kernel

private def box27686_20_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram72_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram72_right : Option (Grid 12) := box27686_20_gram72_rightRows.map Grid.ofRows
private theorem box27686_20_gram72_right_eq : splitChild? row27686Orientation.signs box27686_20_gram72_run0 0 0 3 7 (5707186192698) true = box27686_20_gram72_right := by decide +kernel

private def box27686_20_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram72_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371))).map Grid.toRows)
private def box27686_20_gram73_run0 : Option (Grid 12) := box27686_20_gram73_run0Rows.map Grid.ofRows
private theorem box27686_20_gram73_run0_eq : (box27686_20_gram72_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371)) = box27686_20_gram73_run0 := by decide +kernel

private theorem box27686_20_gram73_run : box27686_20_gram72_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371) = box27686_20_gram73_run0 :=
  box27686_20_gram73_run0_eq

def box27686_20_gram73 : Tree 12 := .close 8 0x987387a19871974087a3a34191434371
private theorem box27686_20_gram73_checked : box27686_20_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram73_run (by decide +kernel)

private def box27686_20_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram72_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370))).map Grid.toRows)
private def box27686_20_gram74_run0 : Option (Grid 12) := box27686_20_gram74_run0Rows.map Grid.ofRows
private theorem box27686_20_gram74_run0_eq : (box27686_20_gram72_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370)) = box27686_20_gram74_run0 := by decide +kernel

private theorem box27686_20_gram74_run : box27686_20_gram72_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370) = box27686_20_gram74_run0 :=
  box27686_20_gram74_run0_eq

def box27686_20_gram74 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3414370
private theorem box27686_20_gram74_checked : box27686_20_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram74_run (by decide +kernel)

def box27686_20_gram72 : Tree 12 := .split 3 0x435154a1a471 3 7 (5707186192698) box27686_20_gram73 box27686_20_gram74
private theorem box27686_20_gram72_checked : box27686_20_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram72_run box27686_20_gram72_left_eq box27686_20_gram72_right_eq box27686_20_gram73_checked box27686_20_gram74_checked

def box27686_20_gram68 : Tree 12 := .split 3 0x547197417031 1 10 (47313374026382) box27686_20_gram69 box27686_20_gram72
private theorem box27686_20_gram68_checked : box27686_20_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram68_run box27686_20_gram68_left_eq box27686_20_gram68_right_eq box27686_20_gram69_checked box27686_20_gram72_checked

def box27686_20_gram64 : Tree 12 := .split 1 0x9173 1 7 (-138943994674911) box27686_20_gram65 box27686_20_gram68
private theorem box27686_20_gram64_checked : box27686_20_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram64_run box27686_20_gram64_left_eq box27686_20_gram64_right_eq box27686_20_gram65_checked box27686_20_gram68_checked

def box27686_20_gram56 : Tree 12 := .split 0 0x0 3 7 (-6172800511338) box27686_20_gram57 box27686_20_gram64
private theorem box27686_20_gram56_checked : box27686_20_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram56_run box27686_20_gram56_left_eq box27686_20_gram56_right_eq box27686_20_gram57_checked box27686_20_gram64_checked

private theorem box27686_20_gram75_run : box27686_20_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram55_right

private def box27686_20_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram55_right 0 0 3 7 (-6172800511338) false).map Grid.toRows)
private def box27686_20_gram75_left : Option (Grid 12) := box27686_20_gram75_leftRows.map Grid.ofRows
private theorem box27686_20_gram75_left_eq : splitChild? row27686Orientation.signs box27686_20_gram55_right 0 0 3 7 (-6172800511338) false = box27686_20_gram75_left := by decide +kernel

private def box27686_20_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram55_right 0 0 3 7 (-6172800511338) true).map Grid.toRows)
private def box27686_20_gram75_right : Option (Grid 12) := box27686_20_gram75_rightRows.map Grid.ofRows
private theorem box27686_20_gram75_right_eq : splitChild? row27686Orientation.signs box27686_20_gram55_right 0 0 3 7 (-6172800511338) true = box27686_20_gram75_right := by decide +kernel

private theorem box27686_20_gram76_run : box27686_20_gram75_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram75_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram75_left

private def box27686_20_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram75_left 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram76_left : Option (Grid 12) := box27686_20_gram76_leftRows.map Grid.ofRows
private theorem box27686_20_gram76_left_eq : splitChild? row27686Orientation.signs box27686_20_gram75_left 0 0 1 7 (-138943994674911) false = box27686_20_gram76_left := by decide +kernel

private def box27686_20_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram75_left 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram76_right : Option (Grid 12) := box27686_20_gram76_rightRows.map Grid.ofRows
private theorem box27686_20_gram76_right_eq : splitChild? row27686Orientation.signs box27686_20_gram75_left 0 0 1 7 (-138943994674911) true = box27686_20_gram76_right := by decide +kernel

private def box27686_20_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram76_left.bind (run row27686Orientation.signs 8 0x403197404371435154a1a47197417031))).map Grid.toRows)
private def box27686_20_gram77_run0 : Option (Grid 12) := box27686_20_gram77_run0Rows.map Grid.ofRows
private theorem box27686_20_gram77_run0_eq : (box27686_20_gram76_left.bind (run row27686Orientation.signs 8 0x403197404371435154a1a47197417031)) = box27686_20_gram77_run0 := by decide +kernel

private theorem box27686_20_gram77_run : box27686_20_gram76_left.bind (run row27686Orientation.signs 8 0x403197404371435154a1a47197417031) = box27686_20_gram77_run0 :=
  box27686_20_gram77_run0_eq

private def box27686_20_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram77_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram77_left : Option (Grid 12) := box27686_20_gram77_leftRows.map Grid.ofRows
private theorem box27686_20_gram77_left_eq : splitChild? row27686Orientation.signs box27686_20_gram77_run0 0 0 1 10 (93128684350646) false = box27686_20_gram77_left := by decide +kernel

private def box27686_20_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram77_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram77_right : Option (Grid 12) := box27686_20_gram77_rightRows.map Grid.ofRows
private theorem box27686_20_gram77_right_eq : splitChild? row27686Orientation.signs box27686_20_gram77_run0 0 0 1 10 (93128684350646) true = box27686_20_gram77_right := by decide +kernel

private def box27686_20_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram77_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_20_gram78_run0 : Option (Grid 12) := box27686_20_gram78_run0Rows.map Grid.ofRows
private theorem box27686_20_gram78_run0_eq : (box27686_20_gram77_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341)) = box27686_20_gram78_run0 := by decide +kernel

private theorem box27686_20_gram78_run : box27686_20_gram77_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341) = box27686_20_gram78_run0 :=
  box27686_20_gram78_run0_eq

def box27686_20_gram78 : Tree 12 := .close 9 0x987387a1987087a38073a34187a3a471a341
private theorem box27686_20_gram78_checked : box27686_20_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram78_run (by decide +kernel)

private def box27686_20_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram77_right.bind (run row27686Orientation.signs 5 0x87a380a3a341a041a471))).map Grid.toRows)
private def box27686_20_gram79_run0 : Option (Grid 12) := box27686_20_gram79_run0Rows.map Grid.ofRows
private theorem box27686_20_gram79_run0_eq : (box27686_20_gram77_right.bind (run row27686Orientation.signs 5 0x87a380a3a341a041a471)) = box27686_20_gram79_run0 := by decide +kernel

private theorem box27686_20_gram79_run : box27686_20_gram77_right.bind (run row27686Orientation.signs 5 0x87a380a3a341a041a471) = box27686_20_gram79_run0 :=
  box27686_20_gram79_run0_eq

private def box27686_20_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram79_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram79_left : Option (Grid 12) := box27686_20_gram79_leftRows.map Grid.ofRows
private theorem box27686_20_gram79_left_eq : splitChild? row27686Orientation.signs box27686_20_gram79_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram79_left := by decide +kernel

private def box27686_20_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram79_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram79_right : Option (Grid 12) := box27686_20_gram79_rightRows.map Grid.ofRows
private theorem box27686_20_gram79_right_eq : splitChild? row27686Orientation.signs box27686_20_gram79_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram79_right := by decide +kernel

private def box27686_20_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram79_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031))).map Grid.toRows)
private def box27686_20_gram80_run0 : Option (Grid 12) := box27686_20_gram80_run0Rows.map Grid.ofRows
private theorem box27686_20_gram80_run0_eq : (box27686_20_gram79_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031)) = box27686_20_gram80_run0 := by decide +kernel

private theorem box27686_20_gram80_run : box27686_20_gram79_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031) = box27686_20_gram80_run0 :=
  box27686_20_gram80_run0_eq

def box27686_20_gram80 : Tree 12 := .close 7 0x73a887939870974087a390737031
private theorem box27686_20_gram80_checked : box27686_20_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram80_run (by decide +kernel)

private def box27686_20_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram79_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a3907380737031))).map Grid.toRows)
private def box27686_20_gram81_run0 : Option (Grid 12) := box27686_20_gram81_run0Rows.map Grid.ofRows
private theorem box27686_20_gram81_run0_eq : (box27686_20_gram79_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a3907380737031)) = box27686_20_gram81_run0 := by decide +kernel

private theorem box27686_20_gram81_run : box27686_20_gram79_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a3907380737031) = box27686_20_gram81_run0 :=
  box27686_20_gram81_run0_eq

def box27686_20_gram81 : Tree 12 := .close 8 0x73a887939870974087a3907380737031
private theorem box27686_20_gram81_checked : box27686_20_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram81_run (by decide +kernel)

def box27686_20_gram79 : Tree 12 := .split 5 0x87a380a3a341a041a471 3 7 (-18052787215374) box27686_20_gram80 box27686_20_gram81
private theorem box27686_20_gram79_checked : box27686_20_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram77_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram79_run box27686_20_gram79_left_eq box27686_20_gram79_right_eq box27686_20_gram80_checked box27686_20_gram81_checked

def box27686_20_gram77 : Tree 12 := .split 8 0x403197404371435154a1a47197417031 1 10 (93128684350646) box27686_20_gram78 box27686_20_gram79
private theorem box27686_20_gram77_checked : box27686_20_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram76_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram77_run box27686_20_gram77_left_eq box27686_20_gram77_right_eq box27686_20_gram78_checked box27686_20_gram79_checked

private def box27686_20_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram76_right.bind (run row27686Orientation.signs 14 0x8091917397409140974140319143437143515471a94175a1a4717031))).map Grid.toRows)
private def box27686_20_gram82_run0 : Option (Grid 12) := box27686_20_gram82_run0Rows.map Grid.ofRows
private theorem box27686_20_gram82_run0_eq : (box27686_20_gram76_right.bind (run row27686Orientation.signs 14 0x8091917397409140974140319143437143515471a94175a1a4717031)) = box27686_20_gram82_run0 := by decide +kernel

private theorem box27686_20_gram82_run : box27686_20_gram76_right.bind (run row27686Orientation.signs 14 0x8091917397409140974140319143437143515471a94175a1a4717031) = box27686_20_gram82_run0 :=
  box27686_20_gram82_run0_eq

private def box27686_20_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram82_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram82_left : Option (Grid 12) := box27686_20_gram82_leftRows.map Grid.ofRows
private theorem box27686_20_gram82_left_eq : splitChild? row27686Orientation.signs box27686_20_gram82_run0 0 0 1 10 (93128684350646) false = box27686_20_gram82_left := by decide +kernel

private def box27686_20_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram82_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram82_right : Option (Grid 12) := box27686_20_gram82_rightRows.map Grid.ofRows
private theorem box27686_20_gram82_right_eq : splitChild? row27686Orientation.signs box27686_20_gram82_run0 0 0 1 10 (93128684350646) true = box27686_20_gram82_right := by decide +kernel

private def box27686_20_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram82_left.bind (run row27686Orientation.signs 16 0x87a18741849081908470981084a7917484939783807387a1987187a3a341a471))).map Grid.toRows)
private def box27686_20_gram83_run0 : Option (Grid 12) := box27686_20_gram83_run0Rows.map Grid.ofRows
private theorem box27686_20_gram83_run0_eq : (box27686_20_gram82_left.bind (run row27686Orientation.signs 16 0x87a18741849081908470981084a7917484939783807387a1987187a3a341a471)) = box27686_20_gram83_run0 := by decide +kernel

private theorem box27686_20_gram83_run : box27686_20_gram82_left.bind (run row27686Orientation.signs 16 0x87a18741849081908470981084a7917484939783807387a1987187a3a341a471) = box27686_20_gram83_run0 :=
  box27686_20_gram83_run0_eq

def box27686_20_gram83 : Tree 12 := .close 16 0x87a18741849081908470981084a7917484939783807387a1987187a3a341a471
private theorem box27686_20_gram83_checked : box27686_20_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram83_run (by decide +kernel)

private def box27686_20_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram82_right.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_20_gram84_run0 : Option (Grid 12) := box27686_20_gram84_run0Rows.map Grid.ofRows
private theorem box27686_20_gram84_run0_eq : (box27686_20_gram82_right.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_20_gram84_run0 := by decide +kernel

private theorem box27686_20_gram84_run : box27686_20_gram82_right.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_20_gram84_run0 :=
  box27686_20_gram84_run0_eq

private def box27686_20_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram84_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram84_left : Option (Grid 12) := box27686_20_gram84_leftRows.map Grid.ofRows
private theorem box27686_20_gram84_left_eq : splitChild? row27686Orientation.signs box27686_20_gram84_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram84_left := by decide +kernel

private def box27686_20_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram84_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram84_right : Option (Grid 12) := box27686_20_gram84_rightRows.map Grid.ofRows
private theorem box27686_20_gram84_right_eq : splitChild? row27686Orientation.signs box27686_20_gram84_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram84_right := by decide +kernel

private def box27686_20_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram84_left.bind (run row27686Orientation.signs 29 0x73a88793984080a38471a341a49084a787a387938493a983a3419831a490a940a983a08391739073809198319740917340319740a37143717031))).map Grid.toRows)
private def box27686_20_gram85_run0 : Option (Grid 12) := box27686_20_gram85_run0Rows.map Grid.ofRows
private theorem box27686_20_gram85_run0_eq : (box27686_20_gram84_left.bind (run row27686Orientation.signs 29 0x73a88793984080a38471a341a49084a787a387938493a983a3419831a490a940a983a08391739073809198319740917340319740a37143717031)) = box27686_20_gram85_run0 := by decide +kernel

private theorem box27686_20_gram85_run : box27686_20_gram84_left.bind (run row27686Orientation.signs 29 0x73a88793984080a38471a341a49084a787a387938493a983a3419831a490a940a983a08391739073809198319740917340319740a37143717031) = box27686_20_gram85_run0 :=
  box27686_20_gram85_run0_eq

def box27686_20_gram85 : Tree 12 := .close 29 0x73a88793984080a38471a341a49084a787a387938493a983a3419831a490a940a983a08391739073809198319740917340319740a37143717031
private theorem box27686_20_gram85_checked : box27686_20_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram85_run (by decide +kernel)

private def box27686_20_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram84_right.bind (run row27686Orientation.signs 8 0x9740914091739073974087a3a3717031))).map Grid.toRows)
private def box27686_20_gram86_run0 : Option (Grid 12) := box27686_20_gram86_run0Rows.map Grid.ofRows
private theorem box27686_20_gram86_run0_eq : (box27686_20_gram84_right.bind (run row27686Orientation.signs 8 0x9740914091739073974087a3a3717031)) = box27686_20_gram86_run0 := by decide +kernel

private theorem box27686_20_gram86_run : box27686_20_gram84_right.bind (run row27686Orientation.signs 8 0x9740914091739073974087a3a3717031) = box27686_20_gram86_run0 :=
  box27686_20_gram86_run0_eq

private def box27686_20_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram86_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram86_left : Option (Grid 12) := box27686_20_gram86_leftRows.map Grid.ofRows
private theorem box27686_20_gram86_left_eq : splitChild? row27686Orientation.signs box27686_20_gram86_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram86_left := by decide +kernel

private def box27686_20_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram86_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram86_right : Option (Grid 12) := box27686_20_gram86_rightRows.map Grid.ofRows
private theorem box27686_20_gram86_right_eq : splitChild? row27686Orientation.signs box27686_20_gram86_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram86_right := by decide +kernel

private def box27686_20_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram86_left.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031))).map Grid.toRows)
private def box27686_20_gram87_run0 : Option (Grid 12) := box27686_20_gram87_run0Rows.map Grid.ofRows
private theorem box27686_20_gram87_run0_eq : (box27686_20_gram86_left.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031)) = box27686_20_gram87_run0 := by decide +kernel

private theorem box27686_20_gram87_run : box27686_20_gram86_left.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031) = box27686_20_gram87_run0 :=
  box27686_20_gram87_run0_eq

def box27686_20_gram87 : Tree 12 := .close 15 0xa983a34198a0a490a940a094a983a073907380739871a471a37143717031
private theorem box27686_20_gram87_checked : box27686_20_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram87_run (by decide +kernel)

private def box27686_20_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram86_right.bind (run row27686Orientation.signs 12 0xa98398a0a370a940a094a983a07380739871a471a3717031))).map Grid.toRows)
private def box27686_20_gram88_run0 : Option (Grid 12) := box27686_20_gram88_run0Rows.map Grid.ofRows
private theorem box27686_20_gram88_run0_eq : (box27686_20_gram86_right.bind (run row27686Orientation.signs 12 0xa98398a0a370a940a094a983a07380739871a471a3717031)) = box27686_20_gram88_run0 := by decide +kernel

private theorem box27686_20_gram88_run : box27686_20_gram86_right.bind (run row27686Orientation.signs 12 0xa98398a0a370a940a094a983a07380739871a471a3717031) = box27686_20_gram88_run0 :=
  box27686_20_gram88_run0_eq

def box27686_20_gram88 : Tree 12 := .close 12 0xa98398a0a370a940a094a983a07380739871a471a3717031
private theorem box27686_20_gram88_checked : box27686_20_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram88_run (by decide +kernel)

def box27686_20_gram86 : Tree 12 := .split 8 0x9740914091739073974087a3a3717031 1 7 (-127490167093845) box27686_20_gram87 box27686_20_gram88
private theorem box27686_20_gram86_checked : box27686_20_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram86_run box27686_20_gram86_left_eq box27686_20_gram86_right_eq box27686_20_gram87_checked box27686_20_gram88_checked

def box27686_20_gram84 : Tree 12 := .split 3 0xa341a041a471 3 7 (-18052787215374) box27686_20_gram85 box27686_20_gram86
private theorem box27686_20_gram84_checked : box27686_20_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram84_run box27686_20_gram84_left_eq box27686_20_gram84_right_eq box27686_20_gram85_checked box27686_20_gram86_checked

def box27686_20_gram82 : Tree 12 := .split 14 0x8091917397409140974140319143437143515471a94175a1a4717031 1 10 (93128684350646) box27686_20_gram83 box27686_20_gram84
private theorem box27686_20_gram82_checked : box27686_20_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram82_run box27686_20_gram82_left_eq box27686_20_gram82_right_eq box27686_20_gram83_checked box27686_20_gram84_checked

def box27686_20_gram76 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram77 box27686_20_gram82
private theorem box27686_20_gram76_checked : box27686_20_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram75_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram76_run box27686_20_gram76_left_eq box27686_20_gram76_right_eq box27686_20_gram77_checked box27686_20_gram82_checked

private theorem box27686_20_gram89_run : box27686_20_gram75_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram75_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram75_right

private def box27686_20_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram75_right 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram89_left : Option (Grid 12) := box27686_20_gram89_leftRows.map Grid.ofRows
private theorem box27686_20_gram89_left_eq : splitChild? row27686Orientation.signs box27686_20_gram75_right 0 0 1 7 (-138943994674911) false = box27686_20_gram89_left := by decide +kernel

private def box27686_20_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram75_right 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram89_right : Option (Grid 12) := box27686_20_gram89_rightRows.map Grid.ofRows
private theorem box27686_20_gram89_right_eq : splitChild? row27686Orientation.signs box27686_20_gram75_right 0 0 1 7 (-138943994674911) true = box27686_20_gram89_right := by decide +kernel

private def box27686_20_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram89_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031))).map Grid.toRows)
private def box27686_20_gram90_run0 : Option (Grid 12) := box27686_20_gram90_run0Rows.map Grid.ofRows
private theorem box27686_20_gram90_run0_eq : (box27686_20_gram89_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031)) = box27686_20_gram90_run0 := by decide +kernel

private theorem box27686_20_gram90_run : box27686_20_gram89_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031) = box27686_20_gram90_run0 :=
  box27686_20_gram90_run0_eq

private def box27686_20_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram90_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram90_left : Option (Grid 12) := box27686_20_gram90_leftRows.map Grid.ofRows
private theorem box27686_20_gram90_left_eq : splitChild? row27686Orientation.signs box27686_20_gram90_run0 0 0 1 10 (93128684350646) false = box27686_20_gram90_left := by decide +kernel

private def box27686_20_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram90_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram90_right : Option (Grid 12) := box27686_20_gram90_rightRows.map Grid.ofRows
private theorem box27686_20_gram90_right_eq : splitChild? row27686Orientation.signs box27686_20_gram90_run0 0 0 1 10 (93128684350646) true = box27686_20_gram90_right := by decide +kernel

private def box27686_20_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram90_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_20_gram91_run0 : Option (Grid 12) := box27686_20_gram91_run0Rows.map Grid.ofRows
private theorem box27686_20_gram91_run0_eq : (box27686_20_gram90_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341)) = box27686_20_gram91_run0 := by decide +kernel

private theorem box27686_20_gram91_run : box27686_20_gram90_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341) = box27686_20_gram91_run0 :=
  box27686_20_gram91_run0_eq

def box27686_20_gram91 : Tree 12 := .close 9 0x987387a1987087a38073a34187a3a471a341
private theorem box27686_20_gram91_checked : box27686_20_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram91_run (by decide +kernel)

private def box27686_20_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram90_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341))).map Grid.toRows)
private def box27686_20_gram92_run0 : Option (Grid 12) := box27686_20_gram92_run0Rows.map Grid.ofRows
private theorem box27686_20_gram92_run0_eq : (box27686_20_gram90_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341)) = box27686_20_gram92_run0 := by decide +kernel

private theorem box27686_20_gram92_run : box27686_20_gram90_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341) = box27686_20_gram92_run0 :=
  box27686_20_gram92_run0_eq

private def box27686_20_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram92_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram92_left : Option (Grid 12) := box27686_20_gram92_leftRows.map Grid.ofRows
private theorem box27686_20_gram92_left_eq : splitChild? row27686Orientation.signs box27686_20_gram92_run0 0 0 3 7 (5707186192698) false = box27686_20_gram92_left := by decide +kernel

private def box27686_20_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram92_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram92_right : Option (Grid 12) := box27686_20_gram92_rightRows.map Grid.ofRows
private theorem box27686_20_gram92_right_eq : splitChild? row27686Orientation.signs box27686_20_gram92_run0 0 0 3 7 (5707186192698) true = box27686_20_gram92_right := by decide +kernel

private def box27686_20_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram92_left.bind (run row27686Orientation.signs 19 0x70a880a7a097a0948793a98380739870a940974087a390738073a341403187a3a07343717031))).map Grid.toRows)
private def box27686_20_gram93_run0 : Option (Grid 12) := box27686_20_gram93_run0Rows.map Grid.ofRows
private theorem box27686_20_gram93_run0_eq : (box27686_20_gram92_left.bind (run row27686Orientation.signs 19 0x70a880a7a097a0948793a98380739870a940974087a390738073a341403187a3a07343717031)) = box27686_20_gram93_run0 := by decide +kernel

private theorem box27686_20_gram93_run : box27686_20_gram92_left.bind (run row27686Orientation.signs 19 0x70a880a7a097a0948793a98380739870a940974087a390738073a341403187a3a07343717031) = box27686_20_gram93_run0 :=
  box27686_20_gram93_run0_eq

def box27686_20_gram93 : Tree 12 := .close 19 0x70a880a7a097a0948793a98380739870a940974087a390738073a341403187a3a07343717031
private theorem box27686_20_gram93_checked : box27686_20_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram93_run (by decide +kernel)

private def box27686_20_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram92_right.bind (run row27686Orientation.signs 14 0xa097a094a983a0739073a34140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_20_gram94_run0 : Option (Grid 12) := box27686_20_gram94_run0Rows.map Grid.ofRows
private theorem box27686_20_gram94_run0_eq : (box27686_20_gram92_right.bind (run row27686Orientation.signs 14 0xa097a094a983a0739073a34140319870974087a39073807343717031)) = box27686_20_gram94_run0 := by decide +kernel

private theorem box27686_20_gram94_run : box27686_20_gram92_right.bind (run row27686Orientation.signs 14 0xa097a094a983a0739073a34140319870974087a39073807343717031) = box27686_20_gram94_run0 :=
  box27686_20_gram94_run0_eq

def box27686_20_gram94 : Tree 12 := .close 14 0xa097a094a983a0739073a34140319870974087a39073807343717031
private theorem box27686_20_gram94_checked : box27686_20_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram94_run (by decide +kernel)

def box27686_20_gram92 : Tree 12 := .split 6 0xa05187a3507375a1a471a341 3 7 (5707186192698) box27686_20_gram93 box27686_20_gram94
private theorem box27686_20_gram92_checked : box27686_20_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram92_run box27686_20_gram92_left_eq box27686_20_gram92_right_eq box27686_20_gram93_checked box27686_20_gram94_checked

def box27686_20_gram90 : Tree 12 := .split 7 0x4371a94143709740a47197417031 1 10 (93128684350646) box27686_20_gram91 box27686_20_gram92
private theorem box27686_20_gram90_checked : box27686_20_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram89_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram90_run box27686_20_gram90_left_eq box27686_20_gram90_right_eq box27686_20_gram91_checked box27686_20_gram92_checked

private def box27686_20_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram89_right.bind (run row27686Orientation.signs 7 0x40314371435154a1a47197417031))).map Grid.toRows)
private def box27686_20_gram95_run0 : Option (Grid 12) := box27686_20_gram95_run0Rows.map Grid.ofRows
private theorem box27686_20_gram95_run0_eq : (box27686_20_gram89_right.bind (run row27686Orientation.signs 7 0x40314371435154a1a47197417031)) = box27686_20_gram95_run0 := by decide +kernel

private theorem box27686_20_gram95_run : box27686_20_gram89_right.bind (run row27686Orientation.signs 7 0x40314371435154a1a47197417031) = box27686_20_gram95_run0 :=
  box27686_20_gram95_run0_eq

private def box27686_20_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram95_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram95_left : Option (Grid 12) := box27686_20_gram95_leftRows.map Grid.ofRows
private theorem box27686_20_gram95_left_eq : splitChild? row27686Orientation.signs box27686_20_gram95_run0 0 0 1 10 (93128684350646) false = box27686_20_gram95_left := by decide +kernel

private def box27686_20_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram95_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram95_right : Option (Grid 12) := box27686_20_gram95_rightRows.map Grid.ofRows
private theorem box27686_20_gram95_right_eq : splitChild? row27686Orientation.signs box27686_20_gram95_run0 0 0 1 10 (93128684350646) true = box27686_20_gram95_right := by decide +kernel

private def box27686_20_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram95_left.bind (run row27686Orientation.signs 12 0x9074978340818490984084a78493807387a187a3a341a471))).map Grid.toRows)
private def box27686_20_gram96_run0 : Option (Grid 12) := box27686_20_gram96_run0Rows.map Grid.ofRows
private theorem box27686_20_gram96_run0_eq : (box27686_20_gram95_left.bind (run row27686Orientation.signs 12 0x9074978340818490984084a78493807387a187a3a341a471)) = box27686_20_gram96_run0 := by decide +kernel

private theorem box27686_20_gram96_run : box27686_20_gram95_left.bind (run row27686Orientation.signs 12 0x9074978340818490984084a78493807387a187a3a341a471) = box27686_20_gram96_run0 :=
  box27686_20_gram96_run0_eq

def box27686_20_gram96 : Tree 12 := .close 12 0x9074978340818490984084a78493807387a187a3a341a471
private theorem box27686_20_gram96_checked : box27686_20_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram96_run (by decide +kernel)

private def box27686_20_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram95_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram97_run0 : Option (Grid 12) := box27686_20_gram97_run0Rows.map Grid.ofRows
private theorem box27686_20_gram97_run0_eq : (box27686_20_gram95_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram97_run0 := by decide +kernel

private theorem box27686_20_gram97_run : box27686_20_gram95_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram97_run0 :=
  box27686_20_gram97_run0_eq

private def box27686_20_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram97_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram97_left : Option (Grid 12) := box27686_20_gram97_leftRows.map Grid.ofRows
private theorem box27686_20_gram97_left_eq : splitChild? row27686Orientation.signs box27686_20_gram97_run0 0 0 3 7 (5707186192698) false = box27686_20_gram97_left := by decide +kernel

private def box27686_20_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram97_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram97_right : Option (Grid 12) := box27686_20_gram97_rightRows.map Grid.ofRows
private theorem box27686_20_gram97_right_eq : splitChild? row27686Orientation.signs box27686_20_gram97_run0 0 0 3 7 (5707186192698) true = box27686_20_gram97_right := by decide +kernel

private def box27686_20_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram97_left.bind (run row27686Orientation.signs 10 0x917397409073974087a3a3414031a37143717031))).map Grid.toRows)
private def box27686_20_gram98_run0 : Option (Grid 12) := box27686_20_gram98_run0Rows.map Grid.ofRows
private theorem box27686_20_gram98_run0_eq : (box27686_20_gram97_left.bind (run row27686Orientation.signs 10 0x917397409073974087a3a3414031a37143717031)) = box27686_20_gram98_run0 := by decide +kernel

private theorem box27686_20_gram98_run : box27686_20_gram97_left.bind (run row27686Orientation.signs 10 0x917397409073974087a3a3414031a37143717031) = box27686_20_gram98_run0 :=
  box27686_20_gram98_run0_eq

private def box27686_20_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram98_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram98_left : Option (Grid 12) := box27686_20_gram98_leftRows.map Grid.ofRows
private theorem box27686_20_gram98_left_eq : splitChild? row27686Orientation.signs box27686_20_gram98_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram98_left := by decide +kernel

private def box27686_20_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram98_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram98_right : Option (Grid 12) := box27686_20_gram98_rightRows.map Grid.ofRows
private theorem box27686_20_gram98_right_eq : splitChild? row27686Orientation.signs box27686_20_gram98_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram98_right := by decide +kernel

private def box27686_20_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram98_left.bind (run row27686Orientation.signs 9 0x90749783987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_20_gram99_run0 : Option (Grid 12) := box27686_20_gram99_run0Rows.map Grid.ofRows
private theorem box27686_20_gram99_run0_eq : (box27686_20_gram98_left.bind (run row27686Orientation.signs 9 0x90749783987387a19870974087a3a3717031)) = box27686_20_gram99_run0 := by decide +kernel

private theorem box27686_20_gram99_run : box27686_20_gram98_left.bind (run row27686Orientation.signs 9 0x90749783987387a19870974087a3a3717031) = box27686_20_gram99_run0 :=
  box27686_20_gram99_run0_eq

def box27686_20_gram99 : Tree 12 := .close 9 0x90749783987387a19870974087a3a3717031
private theorem box27686_20_gram99_checked : box27686_20_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram99_run (by decide +kernel)

private def box27686_20_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram98_right.bind (run row27686Orientation.signs 19 0xa08484939873807387a180919871a041a09487a3a9839173a07390739871a471a37143717031))).map Grid.toRows)
private def box27686_20_gram100_run0 : Option (Grid 12) := box27686_20_gram100_run0Rows.map Grid.ofRows
private theorem box27686_20_gram100_run0_eq : (box27686_20_gram98_right.bind (run row27686Orientation.signs 19 0xa08484939873807387a180919871a041a09487a3a9839173a07390739871a471a37143717031)) = box27686_20_gram100_run0 := by decide +kernel

private theorem box27686_20_gram100_run : box27686_20_gram98_right.bind (run row27686Orientation.signs 19 0xa08484939873807387a180919871a041a09487a3a9839173a07390739871a471a37143717031) = box27686_20_gram100_run0 :=
  box27686_20_gram100_run0_eq

def box27686_20_gram100 : Tree 12 := .close 19 0xa08484939873807387a180919871a041a09487a3a9839173a07390739871a471a37143717031
private theorem box27686_20_gram100_checked : box27686_20_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram100_run (by decide +kernel)

def box27686_20_gram98 : Tree 12 := .split 10 0x917397409073974087a3a3414031a37143717031 1 7 (-127490167093845) box27686_20_gram99 box27686_20_gram100
private theorem box27686_20_gram98_checked : box27686_20_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram98_run box27686_20_gram98_left_eq box27686_20_gram98_right_eq box27686_20_gram99_checked box27686_20_gram100_checked

private def box27686_20_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram97_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_20_gram101_run0 : Option (Grid 12) := box27686_20_gram101_run0Rows.map Grid.ofRows
private theorem box27686_20_gram101_run0_eq : (box27686_20_gram97_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_20_gram101_run0 := by decide +kernel

private theorem box27686_20_gram101_run : box27686_20_gram97_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_20_gram101_run0 :=
  box27686_20_gram101_run0_eq

private def box27686_20_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram101_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram101_left : Option (Grid 12) := box27686_20_gram101_leftRows.map Grid.ofRows
private theorem box27686_20_gram101_left_eq : splitChild? row27686Orientation.signs box27686_20_gram101_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram101_left := by decide +kernel

private def box27686_20_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram101_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram101_right : Option (Grid 12) := box27686_20_gram101_rightRows.map Grid.ofRows
private theorem box27686_20_gram101_right_eq : splitChild? row27686Orientation.signs box27686_20_gram101_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram101_right := by decide +kernel

private def box27686_20_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram101_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_20_gram102_run0 : Option (Grid 12) := box27686_20_gram102_run0Rows.map Grid.ofRows
private theorem box27686_20_gram102_run0_eq : (box27686_20_gram101_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_20_gram102_run0 := by decide +kernel

private theorem box27686_20_gram102_run : box27686_20_gram101_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_20_gram102_run0 :=
  box27686_20_gram102_run0_eq

def box27686_20_gram102 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_20_gram102_checked : box27686_20_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram102_run (by decide +kernel)

private def box27686_20_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram101_right.bind (run row27686Orientation.signs 11 0x90749783987387a198714031974087a3a37143717031))).map Grid.toRows)
private def box27686_20_gram103_run0 : Option (Grid 12) := box27686_20_gram103_run0Rows.map Grid.ofRows
private theorem box27686_20_gram103_run0_eq : (box27686_20_gram101_right.bind (run row27686Orientation.signs 11 0x90749783987387a198714031974087a3a37143717031)) = box27686_20_gram103_run0 := by decide +kernel

private theorem box27686_20_gram103_run : box27686_20_gram101_right.bind (run row27686Orientation.signs 11 0x90749783987387a198714031974087a3a37143717031) = box27686_20_gram103_run0 :=
  box27686_20_gram103_run0_eq

def box27686_20_gram103 : Tree 12 := .close 11 0x90749783987387a198714031974087a3a37143717031
private theorem box27686_20_gram103_checked : box27686_20_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram103_run (by decide +kernel)

def box27686_20_gram101 : Tree 12 := .split 2 0x40314371 1 7 (-127490167093845) box27686_20_gram102 box27686_20_gram103
private theorem box27686_20_gram101_checked : box27686_20_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram101_run box27686_20_gram101_left_eq box27686_20_gram101_right_eq box27686_20_gram102_checked box27686_20_gram103_checked

def box27686_20_gram97 : Tree 12 := .split 1 0xa471 3 7 (5707186192698) box27686_20_gram98 box27686_20_gram101
private theorem box27686_20_gram97_checked : box27686_20_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram97_run box27686_20_gram97_left_eq box27686_20_gram97_right_eq box27686_20_gram98_checked box27686_20_gram101_checked

def box27686_20_gram95 : Tree 12 := .split 7 0x40314371435154a1a47197417031 1 10 (93128684350646) box27686_20_gram96 box27686_20_gram97
private theorem box27686_20_gram95_checked : box27686_20_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram95_run box27686_20_gram95_left_eq box27686_20_gram95_right_eq box27686_20_gram96_checked box27686_20_gram97_checked

def box27686_20_gram89 : Tree 12 := .split 0 0x0 1 7 (-138943994674911) box27686_20_gram90 box27686_20_gram95
private theorem box27686_20_gram89_checked : box27686_20_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram75_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram89_run box27686_20_gram89_left_eq box27686_20_gram89_right_eq box27686_20_gram90_checked box27686_20_gram95_checked

def box27686_20_gram75 : Tree 12 := .split 0 0x0 3 7 (-6172800511338) box27686_20_gram76 box27686_20_gram89
private theorem box27686_20_gram75_checked : box27686_20_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram75_run box27686_20_gram75_left_eq box27686_20_gram75_right_eq box27686_20_gram76_checked box27686_20_gram89_checked

def box27686_20_gram55 : Tree 12 := .split 0 0x0 1 10 (70221029188514) box27686_20_gram56 box27686_20_gram75
private theorem box27686_20_gram55_checked : box27686_20_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram51_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram55_run box27686_20_gram55_left_eq box27686_20_gram55_right_eq box27686_20_gram56_checked box27686_20_gram75_checked

def box27686_20_gram51 : Tree 12 := .split 0 0x0 1 7 (-161851649837043) box27686_20_gram52 box27686_20_gram55
private theorem box27686_20_gram51_checked : box27686_20_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram51_run box27686_20_gram51_left_eq box27686_20_gram51_right_eq box27686_20_gram52_checked box27686_20_gram55_checked

def box27686_20_gram27 : Tree 12 := .split 0 0x0 3 7 (-29932773919409) box27686_20_gram28 box27686_20_gram51
theorem box27686_20_gram27_checked : box27686_20_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram26_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram27_run box27686_20_gram27_left_eq box27686_20_gram27_right_eq box27686_20_gram28_checked box27686_20_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
