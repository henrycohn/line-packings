module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram31_run : box27686_21_gram30_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram30_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram30_left

private def box27686_21_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram30_left 0 0 3 7 (-29457327971302) false).map Grid.toRows)
private def box27686_21_gram31_left : Option (Grid 12) := box27686_21_gram31_leftRows.map Grid.ofRows
private theorem box27686_21_gram31_left_eq : splitChild? row27686Orientation.signs box27686_21_gram30_left 0 0 3 7 (-29457327971302) false = box27686_21_gram31_left := by decide +kernel

private def box27686_21_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram30_left 0 0 3 7 (-29457327971302) true).map Grid.toRows)
private def box27686_21_gram31_right : Option (Grid 12) := box27686_21_gram31_rightRows.map Grid.ofRows
private theorem box27686_21_gram31_right_eq : splitChild? row27686Orientation.signs box27686_21_gram30_left 0 0 3 7 (-29457327971302) true = box27686_21_gram31_right := by decide +kernel

private theorem box27686_21_gram32_run : box27686_21_gram31_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram31_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram31_left

private def box27686_21_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram31_left 0 0 1 7 (-162126409134171) false).map Grid.toRows)
private def box27686_21_gram32_left : Option (Grid 12) := box27686_21_gram32_leftRows.map Grid.ofRows
private theorem box27686_21_gram32_left_eq : splitChild? row27686Orientation.signs box27686_21_gram31_left 0 0 1 7 (-162126409134171) false = box27686_21_gram32_left := by decide +kernel

private def box27686_21_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram31_left 0 0 1 7 (-162126409134171) true).map Grid.toRows)
private def box27686_21_gram32_right : Option (Grid 12) := box27686_21_gram32_rightRows.map Grid.ofRows
private theorem box27686_21_gram32_right_eq : splitChild? row27686Orientation.signs box27686_21_gram31_left 0 0 1 7 (-162126409134171) true = box27686_21_gram32_right := by decide +kernel

private def box27686_21_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram32_left.bind (run row27686Orientation.signs 12 0x439154712170713091749541974091745471974175417041))).map Grid.toRows)
private def box27686_21_gram33_run0 : Option (Grid 12) := box27686_21_gram33_run0Rows.map Grid.ofRows
private theorem box27686_21_gram33_run0_eq : (box27686_21_gram32_left.bind (run row27686Orientation.signs 12 0x439154712170713091749541974091745471974175417041)) = box27686_21_gram33_run0 := by decide +kernel

private theorem box27686_21_gram33_run : box27686_21_gram32_left.bind (run row27686Orientation.signs 12 0x439154712170713091749541974091745471974175417041) = box27686_21_gram33_run0 :=
  box27686_21_gram33_run0_eq

private def box27686_21_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram33_run0 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram33_left : Option (Grid 12) := box27686_21_gram33_leftRows.map Grid.ofRows
private theorem box27686_21_gram33_left_eq : splitChild? row27686Orientation.signs box27686_21_gram33_run0 0 0 1 10 (70675871172963) false = box27686_21_gram33_left := by decide +kernel

private def box27686_21_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram33_run0 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram33_right : Option (Grid 12) := box27686_21_gram33_rightRows.map Grid.ofRows
private theorem box27686_21_gram33_right_eq : splitChild? row27686Orientation.signs box27686_21_gram33_run0 0 0 1 10 (70675871172963) true = box27686_21_gram33_right := by decide +kernel

private def box27686_21_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram33_left.bind (run row27686Orientation.signs 32 0xa187879387a271829852a15282a1a271a251952185219270974021a792759573a152a2718271a251703175215321321052a721a771a4a17475a1a271a451a251))).map Grid.toRows)
private def box27686_21_gram34_run0 : Option (Grid 12) := box27686_21_gram34_run0Rows.map Grid.ofRows
private theorem box27686_21_gram34_run0_eq : (box27686_21_gram33_left.bind (run row27686Orientation.signs 32 0xa187879387a271829852a15282a1a271a251952185219270974021a792759573a152a2718271a251703175215321321052a721a771a4a17475a1a271a451a251)) = box27686_21_gram34_run0 := by decide +kernel

private theorem box27686_21_gram34_run : box27686_21_gram33_left.bind (run row27686Orientation.signs 32 0xa187879387a271829852a15282a1a271a251952185219270974021a792759573a152a2718271a251703175215321321052a721a771a4a17475a1a271a451a251) = box27686_21_gram34_run0 :=
  box27686_21_gram34_run0_eq

def box27686_21_gram34 : Tree 12 := .close 32 0xa187879387a271829852a15282a1a271a251952185219270974021a792759573a152a2718271a251703175215321321052a721a771a4a17475a1a271a451a251
private theorem box27686_21_gram34_checked : box27686_21_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram34_run (by decide +kernel)

private def box27686_21_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram33_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_21_gram35_run0 : Option (Grid 12) := box27686_21_gram35_run0Rows.map Grid.ofRows
private theorem box27686_21_gram35_run0_eq : (box27686_21_gram33_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_21_gram35_run0 := by decide +kernel

private theorem box27686_21_gram35_run : box27686_21_gram33_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_21_gram35_run0 :=
  box27686_21_gram35_run0_eq

private def box27686_21_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram35_run0 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram35_left : Option (Grid 12) := box27686_21_gram35_leftRows.map Grid.ofRows
private theorem box27686_21_gram35_left_eq : splitChild? row27686Orientation.signs box27686_21_gram35_run0 0 0 3 7 (-53188228579910) false = box27686_21_gram35_left := by decide +kernel

private def box27686_21_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram35_run0 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram35_right : Option (Grid 12) := box27686_21_gram35_rightRows.map Grid.ofRows
private theorem box27686_21_gram35_right_eq : splitChild? row27686Orientation.signs box27686_21_gram35_run0 0 0 3 7 (-53188228579910) true = box27686_21_gram35_right := by decide +kernel

private def box27686_21_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram35_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983171309173a47173414370974070317130))).map Grid.toRows)
private def box27686_21_gram36_run0 : Option (Grid 12) := box27686_21_gram36_run0Rows.map Grid.ofRows
private theorem box27686_21_gram36_run0_eq : (box27686_21_gram35_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983171309173a47173414370974070317130)) = box27686_21_gram36_run0 := by decide +kernel

private theorem box27686_21_gram36_run : box27686_21_gram35_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983171309173a47173414370974070317130) = box27686_21_gram36_run0 :=
  box27686_21_gram36_run0_eq

def box27686_21_gram36 : Tree 12 := .close 13 0x73a88793a3417341983171309173a47173414370974070317130
private theorem box27686_21_gram36_checked : box27686_21_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram36_run (by decide +kernel)

private def box27686_21_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram35_right.bind (run row27686Orientation.signs 20 0x87938091a04198319740914091739073a47197407130403190734371a07170317130703143707130))).map Grid.toRows)
private def box27686_21_gram37_run0 : Option (Grid 12) := box27686_21_gram37_run0Rows.map Grid.ofRows
private theorem box27686_21_gram37_run0_eq : (box27686_21_gram35_right.bind (run row27686Orientation.signs 20 0x87938091a04198319740914091739073a47197407130403190734371a07170317130703143707130)) = box27686_21_gram37_run0 := by decide +kernel

private theorem box27686_21_gram37_run : box27686_21_gram35_right.bind (run row27686Orientation.signs 20 0x87938091a04198319740914091739073a47197407130403190734371a07170317130703143707130) = box27686_21_gram37_run0 :=
  box27686_21_gram37_run0_eq

private def box27686_21_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram37_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram37_left : Option (Grid 12) := box27686_21_gram37_leftRows.map Grid.ofRows
private theorem box27686_21_gram37_left_eq : splitChild? row27686Orientation.signs box27686_21_gram37_run0 0 0 1 10 (93538505663265) false = box27686_21_gram37_left := by decide +kernel

private def box27686_21_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram37_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram37_right : Option (Grid 12) := box27686_21_gram37_rightRows.map Grid.ofRows
private theorem box27686_21_gram37_right_eq : splitChild? row27686Orientation.signs box27686_21_gram37_run0 0 0 1 10 (93538505663265) true = box27686_21_gram37_right := by decide +kernel

private def box27686_21_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram37_left.bind (run row27686Orientation.signs 13 0xa094a983a471a341a0419870713073a887a380a3a083a471a341))).map Grid.toRows)
private def box27686_21_gram38_run0 : Option (Grid 12) := box27686_21_gram38_run0Rows.map Grid.ofRows
private theorem box27686_21_gram38_run0_eq : (box27686_21_gram37_left.bind (run row27686Orientation.signs 13 0xa094a983a471a341a0419870713073a887a380a3a083a471a341)) = box27686_21_gram38_run0 := by decide +kernel

private theorem box27686_21_gram38_run : box27686_21_gram37_left.bind (run row27686Orientation.signs 13 0xa094a983a471a341a0419870713073a887a380a3a083a471a341) = box27686_21_gram38_run0 :=
  box27686_21_gram38_run0_eq

def box27686_21_gram38 : Tree 12 := .close 13 0xa094a983a471a341a0419870713073a887a380a3a083a471a341
private theorem box27686_21_gram38_checked : box27686_21_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram38_run (by decide +kernel)

private def box27686_21_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram37_right.bind (run row27686Orientation.signs 11 0xa097a094a983a341a970987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_21_gram39_run0 : Option (Grid 12) := box27686_21_gram39_run0Rows.map Grid.ofRows
private theorem box27686_21_gram39_run0_eq : (box27686_21_gram37_right.bind (run row27686Orientation.signs 11 0xa097a094a983a341a970987087a380a3a471a341a041)) = box27686_21_gram39_run0 := by decide +kernel

private theorem box27686_21_gram39_run : box27686_21_gram37_right.bind (run row27686Orientation.signs 11 0xa097a094a983a341a970987087a380a3a471a341a041) = box27686_21_gram39_run0 :=
  box27686_21_gram39_run0_eq

def box27686_21_gram39 : Tree 12 := .close 11 0xa097a094a983a341a970987087a380a3a471a341a041
private theorem box27686_21_gram39_checked : box27686_21_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram39_run (by decide +kernel)

def box27686_21_gram37 : Tree 12 := .split 20 0x87938091a04198319740914091739073a47197407130403190734371a07170317130703143707130 1 10 (93538505663265) box27686_21_gram38 box27686_21_gram39
private theorem box27686_21_gram37_checked : box27686_21_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram37_run box27686_21_gram37_left_eq box27686_21_gram37_right_eq box27686_21_gram38_checked box27686_21_gram39_checked

def box27686_21_gram35 : Tree 12 := .split 1 0xa974 3 7 (-53188228579910) box27686_21_gram36 box27686_21_gram37
private theorem box27686_21_gram35_checked : box27686_21_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram35_run box27686_21_gram35_left_eq box27686_21_gram35_right_eq box27686_21_gram36_checked box27686_21_gram37_checked

def box27686_21_gram33 : Tree 12 := .split 12 0x439154712170713091749541974091745471974175417041 1 10 (70675871172963) box27686_21_gram34 box27686_21_gram35
private theorem box27686_21_gram33_checked : box27686_21_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram33_run box27686_21_gram33_left_eq box27686_21_gram33_right_eq box27686_21_gram34_checked box27686_21_gram35_checked

private theorem box27686_21_gram40_run : box27686_21_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram32_right

private def box27686_21_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram32_right 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram40_left : Option (Grid 12) := box27686_21_gram40_leftRows.map Grid.ofRows
private theorem box27686_21_gram40_left_eq : splitChild? row27686Orientation.signs box27686_21_gram32_right 0 0 1 10 (70675871172963) false = box27686_21_gram40_left := by decide +kernel

private def box27686_21_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram32_right 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram40_right : Option (Grid 12) := box27686_21_gram40_rightRows.map Grid.ofRows
private theorem box27686_21_gram40_right_eq : splitChild? row27686Orientation.signs box27686_21_gram32_right 0 0 1 10 (70675871172963) true = box27686_21_gram40_right := by decide +kernel

private theorem box27686_21_gram41_run : box27686_21_gram40_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram40_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram40_left

private def box27686_21_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram40_left 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram41_left : Option (Grid 12) := box27686_21_gram41_leftRows.map Grid.ofRows
private theorem box27686_21_gram41_left_eq : splitChild? row27686Orientation.signs box27686_21_gram40_left 0 0 3 7 (-53188228579910) false = box27686_21_gram41_left := by decide +kernel

private def box27686_21_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram40_left 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram41_right : Option (Grid 12) := box27686_21_gram41_rightRows.map Grid.ofRows
private theorem box27686_21_gram41_right_eq : splitChild? row27686Orientation.signs box27686_21_gram40_left 0 0 3 7 (-53188228579910) true = box27686_21_gram41_right := by decide +kernel

private theorem box27686_21_gram42_run : box27686_21_gram41_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram41_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram41_left

private def box27686_21_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram41_left 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram42_left : Option (Grid 12) := box27686_21_gram42_leftRows.map Grid.ofRows
private theorem box27686_21_gram42_left_eq : splitChild? row27686Orientation.signs box27686_21_gram41_left 0 0 1 7 (-139263774643869) false = box27686_21_gram42_left := by decide +kernel

private def box27686_21_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram41_left 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram42_right : Option (Grid 12) := box27686_21_gram42_rightRows.map Grid.ofRows
private theorem box27686_21_gram42_right_eq : splitChild? row27686Orientation.signs box27686_21_gram41_left 0 0 1 7 (-139263774643869) true = box27686_21_gram42_right := by decide +kernel

private def box27686_21_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram42_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_21_gram43_run0 : Option (Grid 12) := box27686_21_gram43_run0Rows.map Grid.ofRows
private theorem box27686_21_gram43_run0_eq : (box27686_21_gram42_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_21_gram43_run0 := by decide +kernel

private theorem box27686_21_gram43_run : box27686_21_gram42_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_21_gram43_run0 :=
  box27686_21_gram43_run0_eq

def box27686_21_gram43 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_21_gram43_checked : box27686_21_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram43_run (by decide +kernel)

private def box27686_21_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram42_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_21_gram44_run0 : Option (Grid 12) := box27686_21_gram44_run0Rows.map Grid.ofRows
private theorem box27686_21_gram44_run0_eq : (box27686_21_gram42_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_21_gram44_run0 := by decide +kernel

private theorem box27686_21_gram44_run : box27686_21_gram42_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_21_gram44_run0 :=
  box27686_21_gram44_run0_eq

def box27686_21_gram44 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_21_gram44_checked : box27686_21_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram44_run (by decide +kernel)

def box27686_21_gram42 : Tree 12 := .split 0 0x0 1 7 (-139263774643869) box27686_21_gram43 box27686_21_gram44
private theorem box27686_21_gram42_checked : box27686_21_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram42_run box27686_21_gram42_left_eq box27686_21_gram42_right_eq box27686_21_gram43_checked box27686_21_gram44_checked

private theorem box27686_21_gram45_run : box27686_21_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram41_right

private def box27686_21_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram41_right 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram45_left : Option (Grid 12) := box27686_21_gram45_leftRows.map Grid.ofRows
private theorem box27686_21_gram45_left_eq : splitChild? row27686Orientation.signs box27686_21_gram41_right 0 0 1 7 (-139263774643869) false = box27686_21_gram45_left := by decide +kernel

private def box27686_21_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram41_right 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram45_right : Option (Grid 12) := box27686_21_gram45_rightRows.map Grid.ofRows
private theorem box27686_21_gram45_right_eq : splitChild? row27686Orientation.signs box27686_21_gram41_right 0 0 1 7 (-139263774643869) true = box27686_21_gram45_right := by decide +kernel

private def box27686_21_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram45_left.bind (run row27686Orientation.signs 10 0x73a88793a3719831917397409073974097417031))).map Grid.toRows)
private def box27686_21_gram46_run0 : Option (Grid 12) := box27686_21_gram46_run0Rows.map Grid.ofRows
private theorem box27686_21_gram46_run0_eq : (box27686_21_gram45_left.bind (run row27686Orientation.signs 10 0x73a88793a3719831917397409073974097417031)) = box27686_21_gram46_run0 := by decide +kernel

private theorem box27686_21_gram46_run : box27686_21_gram45_left.bind (run row27686Orientation.signs 10 0x73a88793a3719831917397409073974097417031) = box27686_21_gram46_run0 :=
  box27686_21_gram46_run0_eq

def box27686_21_gram46 : Tree 12 := .close 10 0x73a88793a3719831917397409073974097417031
private theorem box27686_21_gram46_checked : box27686_21_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram45_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram46_run (by decide +kernel)

private def box27686_21_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram45_right.bind (run row27686Orientation.signs 12 0x73a88793a341439198319173974097419173a47197417031))).map Grid.toRows)
private def box27686_21_gram47_run0 : Option (Grid 12) := box27686_21_gram47_run0Rows.map Grid.ofRows
private theorem box27686_21_gram47_run0_eq : (box27686_21_gram45_right.bind (run row27686Orientation.signs 12 0x73a88793a341439198319173974097419173a47197417031)) = box27686_21_gram47_run0 := by decide +kernel

private theorem box27686_21_gram47_run : box27686_21_gram45_right.bind (run row27686Orientation.signs 12 0x73a88793a341439198319173974097419173a47197417031) = box27686_21_gram47_run0 :=
  box27686_21_gram47_run0_eq

def box27686_21_gram47 : Tree 12 := .close 12 0x73a88793a341439198319173974097419173a47197417031
private theorem box27686_21_gram47_checked : box27686_21_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram45_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram47_run (by decide +kernel)

def box27686_21_gram45 : Tree 12 := .split 0 0x0 1 7 (-139263774643869) box27686_21_gram46 box27686_21_gram47
private theorem box27686_21_gram45_checked : box27686_21_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram45_run box27686_21_gram45_left_eq box27686_21_gram45_right_eq box27686_21_gram46_checked box27686_21_gram47_checked

def box27686_21_gram41 : Tree 12 := .split 0 0x0 3 7 (-53188228579910) box27686_21_gram42 box27686_21_gram45
private theorem box27686_21_gram41_checked : box27686_21_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram41_run box27686_21_gram41_left_eq box27686_21_gram41_right_eq box27686_21_gram42_checked box27686_21_gram45_checked

private theorem box27686_21_gram48_run : box27686_21_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram40_right

private def box27686_21_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram40_right 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram48_left : Option (Grid 12) := box27686_21_gram48_leftRows.map Grid.ofRows
private theorem box27686_21_gram48_left_eq : splitChild? row27686Orientation.signs box27686_21_gram40_right 0 0 3 7 (-53188228579910) false = box27686_21_gram48_left := by decide +kernel

private def box27686_21_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram40_right 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram48_right : Option (Grid 12) := box27686_21_gram48_rightRows.map Grid.ofRows
private theorem box27686_21_gram48_right_eq : splitChild? row27686Orientation.signs box27686_21_gram40_right 0 0 3 7 (-53188228579910) true = box27686_21_gram48_right := by decide +kernel

private theorem box27686_21_gram49_run : box27686_21_gram48_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram48_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram48_left

private def box27686_21_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram48_left 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram49_left : Option (Grid 12) := box27686_21_gram49_leftRows.map Grid.ofRows
private theorem box27686_21_gram49_left_eq : splitChild? row27686Orientation.signs box27686_21_gram48_left 0 0 1 7 (-139263774643869) false = box27686_21_gram49_left := by decide +kernel

private def box27686_21_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram48_left 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram49_right : Option (Grid 12) := box27686_21_gram49_rightRows.map Grid.ofRows
private theorem box27686_21_gram49_right_eq : splitChild? row27686Orientation.signs box27686_21_gram48_left 0 0 1 7 (-139263774643869) true = box27686_21_gram49_right := by decide +kernel

private def box27686_21_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram49_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471))).map Grid.toRows)
private def box27686_21_gram50_run0 : Option (Grid 12) := box27686_21_gram50_run0Rows.map Grid.ofRows
private theorem box27686_21_gram50_run0_eq : (box27686_21_gram49_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471)) = box27686_21_gram50_run0 := by decide +kernel

private theorem box27686_21_gram50_run : box27686_21_gram49_left.bind (run row27686Orientation.signs 4 0x4173437143a7a471) = box27686_21_gram50_run0 :=
  box27686_21_gram50_run0_eq

def box27686_21_gram50 : Tree 12 := .close 4 0x4173437143a7a471
private theorem box27686_21_gram50_checked : box27686_21_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram50_run (by decide +kernel)

private def box27686_21_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram49_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram51_run0 : Option (Grid 12) := box27686_21_gram51_run0Rows.map Grid.ofRows
private theorem box27686_21_gram51_run0_eq : (box27686_21_gram49_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_21_gram51_run0 := by decide +kernel

private theorem box27686_21_gram51_run : box27686_21_gram49_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_21_gram51_run0 :=
  box27686_21_gram51_run0_eq

def box27686_21_gram51 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_21_gram51_checked : box27686_21_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram51_run (by decide +kernel)

def box27686_21_gram49 : Tree 12 := .split 0 0x0 1 7 (-139263774643869) box27686_21_gram50 box27686_21_gram51
private theorem box27686_21_gram49_checked : box27686_21_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram48_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram49_run box27686_21_gram49_left_eq box27686_21_gram49_right_eq box27686_21_gram50_checked box27686_21_gram51_checked

private theorem box27686_21_gram52_run : box27686_21_gram48_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram48_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram48_right

private def box27686_21_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram48_right 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram52_left : Option (Grid 12) := box27686_21_gram52_leftRows.map Grid.ofRows
private theorem box27686_21_gram52_left_eq : splitChild? row27686Orientation.signs box27686_21_gram48_right 0 0 1 7 (-139263774643869) false = box27686_21_gram52_left := by decide +kernel

private def box27686_21_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram48_right 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram52_right : Option (Grid 12) := box27686_21_gram52_rightRows.map Grid.ofRows
private theorem box27686_21_gram52_right_eq : splitChild? row27686Orientation.signs box27686_21_gram48_right 0 0 1 7 (-139263774643869) true = box27686_21_gram52_right := by decide +kernel

private def box27686_21_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram52_left.bind (run row27686Orientation.signs 23 0x73a88793a371983173a88793917373a88793983197409140917390739740a341734140314371435154a1a4717031))).map Grid.toRows)
private def box27686_21_gram53_run0 : Option (Grid 12) := box27686_21_gram53_run0Rows.map Grid.ofRows
private theorem box27686_21_gram53_run0_eq : (box27686_21_gram52_left.bind (run row27686Orientation.signs 23 0x73a88793a371983173a88793917373a88793983197409140917390739740a341734140314371435154a1a4717031)) = box27686_21_gram53_run0 := by decide +kernel

private theorem box27686_21_gram53_run : box27686_21_gram52_left.bind (run row27686Orientation.signs 23 0x73a88793a371983173a88793917373a88793983197409140917390739740a341734140314371435154a1a4717031) = box27686_21_gram53_run0 :=
  box27686_21_gram53_run0_eq

def box27686_21_gram53 : Tree 12 := .close 23 0x73a88793a371983173a88793917373a88793983197409140917390739740a341734140314371435154a1a4717031
private theorem box27686_21_gram53_checked : box27686_21_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram53_run (by decide +kernel)

private def box27686_21_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram52_right.bind (run row27686Orientation.signs 23 0x73a88793a371983173a887939173983197409173703197409140a3717341403143719741437575a154a1a4717031))).map Grid.toRows)
private def box27686_21_gram54_run0 : Option (Grid 12) := box27686_21_gram54_run0Rows.map Grid.ofRows
private theorem box27686_21_gram54_run0_eq : (box27686_21_gram52_right.bind (run row27686Orientation.signs 23 0x73a88793a371983173a887939173983197409173703197409140a3717341403143719741437575a154a1a4717031)) = box27686_21_gram54_run0 := by decide +kernel

private theorem box27686_21_gram54_run : box27686_21_gram52_right.bind (run row27686Orientation.signs 23 0x73a88793a371983173a887939173983197409173703197409140a3717341403143719741437575a154a1a4717031) = box27686_21_gram54_run0 :=
  box27686_21_gram54_run0_eq

def box27686_21_gram54 : Tree 12 := .close 23 0x73a88793a371983173a887939173983197409173703197409140a3717341403143719741437575a154a1a4717031
private theorem box27686_21_gram54_checked : box27686_21_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram54_run (by decide +kernel)

def box27686_21_gram52 : Tree 12 := .split 0 0x0 1 7 (-139263774643869) box27686_21_gram53 box27686_21_gram54
private theorem box27686_21_gram52_checked : box27686_21_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram52_run box27686_21_gram52_left_eq box27686_21_gram52_right_eq box27686_21_gram53_checked box27686_21_gram54_checked

def box27686_21_gram48 : Tree 12 := .split 0 0x0 3 7 (-53188228579910) box27686_21_gram49 box27686_21_gram52
private theorem box27686_21_gram48_checked : box27686_21_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram48_run box27686_21_gram48_left_eq box27686_21_gram48_right_eq box27686_21_gram49_checked box27686_21_gram52_checked

def box27686_21_gram40 : Tree 12 := .split 0 0x0 1 10 (70675871172963) box27686_21_gram41 box27686_21_gram48
private theorem box27686_21_gram40_checked : box27686_21_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram40_run box27686_21_gram40_left_eq box27686_21_gram40_right_eq box27686_21_gram41_checked box27686_21_gram48_checked

def box27686_21_gram32 : Tree 12 := .split 0 0x0 1 7 (-162126409134171) box27686_21_gram33 box27686_21_gram40
private theorem box27686_21_gram32_checked : box27686_21_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram31_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram32_run box27686_21_gram32_left_eq box27686_21_gram32_right_eq box27686_21_gram33_checked box27686_21_gram40_checked

private theorem box27686_21_gram55_run : box27686_21_gram31_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram31_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram31_right

private def box27686_21_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram31_right 0 0 1 7 (-162126409134171) false).map Grid.toRows)
private def box27686_21_gram55_left : Option (Grid 12) := box27686_21_gram55_leftRows.map Grid.ofRows
private theorem box27686_21_gram55_left_eq : splitChild? row27686Orientation.signs box27686_21_gram31_right 0 0 1 7 (-162126409134171) false = box27686_21_gram55_left := by decide +kernel

private def box27686_21_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram31_right 0 0 1 7 (-162126409134171) true).map Grid.toRows)
private def box27686_21_gram55_right : Option (Grid 12) := box27686_21_gram55_rightRows.map Grid.ofRows
private theorem box27686_21_gram55_right_eq : splitChild? row27686Orientation.signs box27686_21_gram31_right 0 0 1 7 (-162126409134171) true = box27686_21_gram55_right := by decide +kernel

private def box27686_21_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram55_left.bind (run row27686Orientation.signs 32 0x73a88793a372a271982173219740713021303210927391739073732170219740713021303210732170217130213032109073974092302130321021a7827132717041))).map Grid.toRows)
private def box27686_21_gram56_run0 : Option (Grid 12) := box27686_21_gram56_run0Rows.map Grid.ofRows
private theorem box27686_21_gram56_run0_eq : (box27686_21_gram55_left.bind (run row27686Orientation.signs 32 0x73a88793a372a271982173219740713021303210927391739073732170219740713021303210732170217130213032109073974092302130321021a7827132717041)) = box27686_21_gram56_run0 := by decide +kernel

private def box27686_21_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram56_run0.bind (run row27686Orientation.signs 1 0x73a8))).map Grid.toRows)
private def box27686_21_gram56_run32 : Option (Grid 12) := box27686_21_gram56_run32Rows.map Grid.ofRows
private theorem box27686_21_gram56_run32_eq : (box27686_21_gram56_run0.bind (run row27686Orientation.signs 1 0x73a8)) = box27686_21_gram56_run32 := by decide +kernel

private theorem box27686_21_gram56_run : box27686_21_gram55_left.bind (run row27686Orientation.signs 33 0x73a88793a372a271982173219740713021303210927391739073732170219740713021303210732170217130213032109073974092302130321021a7827132717041) = box27686_21_gram56_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x73a88793a372a271982173219740713021303210927391739073732170219740713021303210732170217130213032109073974092302130321021a7827132717041 box27686_21_gram56_run0_eq (box27686_21_gram56_run32_eq)

def box27686_21_gram56 : Tree 12 := .close 33 0x73a88793a372a271982173219740713021303210927391739073732170219740713021303210732170217130213032109073974092302130321021a7827132717041
private theorem box27686_21_gram56_checked : box27686_21_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram56_run (by decide +kernel)

private theorem box27686_21_gram57_run : box27686_21_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram55_right

private def box27686_21_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram55_right 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram57_left : Option (Grid 12) := box27686_21_gram57_leftRows.map Grid.ofRows
private theorem box27686_21_gram57_left_eq : splitChild? row27686Orientation.signs box27686_21_gram55_right 0 0 1 10 (70675871172963) false = box27686_21_gram57_left := by decide +kernel

private def box27686_21_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram55_right 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram57_right : Option (Grid 12) := box27686_21_gram57_rightRows.map Grid.ofRows
private theorem box27686_21_gram57_right_eq : splitChild? row27686Orientation.signs box27686_21_gram55_right 0 0 1 10 (70675871172963) true = box27686_21_gram57_right := by decide +kernel

private theorem box27686_21_gram58_run : box27686_21_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram57_left

private def box27686_21_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram57_left 0 0 3 7 (-5726427362695) false).map Grid.toRows)
private def box27686_21_gram58_left : Option (Grid 12) := box27686_21_gram58_leftRows.map Grid.ofRows
private theorem box27686_21_gram58_left_eq : splitChild? row27686Orientation.signs box27686_21_gram57_left 0 0 3 7 (-5726427362695) false = box27686_21_gram58_left := by decide +kernel

private def box27686_21_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram57_left 0 0 3 7 (-5726427362695) true).map Grid.toRows)
private def box27686_21_gram58_right : Option (Grid 12) := box27686_21_gram58_rightRows.map Grid.ofRows
private theorem box27686_21_gram58_right_eq : splitChild? row27686Orientation.signs box27686_21_gram57_left 0 0 3 7 (-5726427362695) true = box27686_21_gram58_right := by decide +kernel

private theorem box27686_21_gram59_run : box27686_21_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram58_left

private def box27686_21_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram58_left 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram59_left : Option (Grid 12) := box27686_21_gram59_leftRows.map Grid.ofRows
private theorem box27686_21_gram59_left_eq : splitChild? row27686Orientation.signs box27686_21_gram58_left 0 0 1 7 (-139263774643869) false = box27686_21_gram59_left := by decide +kernel

private def box27686_21_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram58_left 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram59_right : Option (Grid 12) := box27686_21_gram59_rightRows.map Grid.ofRows
private theorem box27686_21_gram59_right_eq : splitChild? row27686Orientation.signs box27686_21_gram58_left 0 0 1 7 (-139263774643869) true = box27686_21_gram59_right := by decide +kernel

private def box27686_21_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram59_left.bind (run row27686Orientation.signs 9 0x403197404371437043515471a07197417031))).map Grid.toRows)
private def box27686_21_gram60_run0 : Option (Grid 12) := box27686_21_gram60_run0Rows.map Grid.ofRows
private theorem box27686_21_gram60_run0_eq : (box27686_21_gram59_left.bind (run row27686Orientation.signs 9 0x403197404371437043515471a07197417031)) = box27686_21_gram60_run0 := by decide +kernel

private theorem box27686_21_gram60_run : box27686_21_gram59_left.bind (run row27686Orientation.signs 9 0x403197404371437043515471a07197417031) = box27686_21_gram60_run0 :=
  box27686_21_gram60_run0_eq

private def box27686_21_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram60_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram60_left : Option (Grid 12) := box27686_21_gram60_leftRows.map Grid.ofRows
private theorem box27686_21_gram60_left_eq : splitChild? row27686Orientation.signs box27686_21_gram60_run0 0 0 1 10 (47813236682661) false = box27686_21_gram60_left := by decide +kernel

private def box27686_21_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram60_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram60_right : Option (Grid 12) := box27686_21_gram60_rightRows.map Grid.ofRows
private theorem box27686_21_gram60_right_eq : splitChild? row27686Orientation.signs box27686_21_gram60_run0 0 0 1 10 (47813236682661) true = box27686_21_gram60_right := by decide +kernel

private def box27686_21_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram60_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_21_gram61_run0 : Option (Grid 12) := box27686_21_gram61_run0Rows.map Grid.ofRows
private theorem box27686_21_gram61_run0_eq : (box27686_21_gram60_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_21_gram61_run0 := by decide +kernel

private theorem box27686_21_gram61_run : box27686_21_gram60_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_21_gram61_run0 :=
  box27686_21_gram61_run0_eq

def box27686_21_gram61 : Tree 12 := .close 2 0x517275a1
private theorem box27686_21_gram61_checked : box27686_21_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram61_run (by decide +kernel)

private def box27686_21_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram60_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_21_gram62_run0 : Option (Grid 12) := box27686_21_gram62_run0Rows.map Grid.ofRows
private theorem box27686_21_gram62_run0_eq : (box27686_21_gram60_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471)) = box27686_21_gram62_run0 := by decide +kernel

private theorem box27686_21_gram62_run : box27686_21_gram60_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471) = box27686_21_gram62_run0 :=
  box27686_21_gram62_run0_eq

def box27686_21_gram62 : Tree 12 := .close 8 0x987387a1987087a380a3a341a041a471
private theorem box27686_21_gram62_checked : box27686_21_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram60_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram62_run (by decide +kernel)

def box27686_21_gram60 : Tree 12 := .split 9 0x403197404371437043515471a07197417031 1 10 (47813236682661) box27686_21_gram61 box27686_21_gram62
private theorem box27686_21_gram60_checked : box27686_21_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram59_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram60_run box27686_21_gram60_left_eq box27686_21_gram60_right_eq box27686_21_gram61_checked box27686_21_gram62_checked

private def box27686_21_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram59_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_21_gram63_run0 : Option (Grid 12) := box27686_21_gram63_run0Rows.map Grid.ofRows
private theorem box27686_21_gram63_run0_eq : (box27686_21_gram59_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_21_gram63_run0 := by decide +kernel

private theorem box27686_21_gram63_run : box27686_21_gram59_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_21_gram63_run0 :=
  box27686_21_gram63_run0_eq

private def box27686_21_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram63_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram63_left : Option (Grid 12) := box27686_21_gram63_leftRows.map Grid.ofRows
private theorem box27686_21_gram63_left_eq : splitChild? row27686Orientation.signs box27686_21_gram63_run0 0 0 1 10 (47813236682661) false = box27686_21_gram63_left := by decide +kernel

private def box27686_21_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram63_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram63_right : Option (Grid 12) := box27686_21_gram63_rightRows.map Grid.ofRows
private theorem box27686_21_gram63_right_eq : splitChild? row27686Orientation.signs box27686_21_gram63_run0 0 0 1 10 (47813236682661) true = box27686_21_gram63_right := by decide +kernel

private def box27686_21_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram63_left.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram64_run0 : Option (Grid 12) := box27686_21_gram64_run0Rows.map Grid.ofRows
private theorem box27686_21_gram64_run0_eq : (box27686_21_gram63_left.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471)) = box27686_21_gram64_run0 := by decide +kernel

private theorem box27686_21_gram64_run : box27686_21_gram63_left.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471) = box27686_21_gram64_run0 :=
  box27686_21_gram64_run0_eq

def box27686_21_gram64 : Tree 12 := .close 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471
private theorem box27686_21_gram64_checked : box27686_21_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram63_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram64_run (by decide +kernel)

private def box27686_21_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram63_right.bind (run row27686Orientation.signs 22 0x874184908190981084a7917484939783807387a19871974087a39741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram65_run0 : Option (Grid 12) := box27686_21_gram65_run0Rows.map Grid.ofRows
private theorem box27686_21_gram65_run0_eq : (box27686_21_gram63_right.bind (run row27686Orientation.signs 22 0x874184908190981084a7917484939783807387a19871974087a39741a341403191434371437575a154a1a471)) = box27686_21_gram65_run0 := by decide +kernel

private theorem box27686_21_gram65_run : box27686_21_gram63_right.bind (run row27686Orientation.signs 22 0x874184908190981084a7917484939783807387a19871974087a39741a341403191434371437575a154a1a471) = box27686_21_gram65_run0 :=
  box27686_21_gram65_run0_eq

def box27686_21_gram65 : Tree 12 := .close 22 0x874184908190981084a7917484939783807387a19871974087a39741a341403191434371437575a154a1a471
private theorem box27686_21_gram65_checked : box27686_21_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram63_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram65_run (by decide +kernel)

def box27686_21_gram63 : Tree 12 := .split 2 0x54717031 1 10 (47813236682661) box27686_21_gram64 box27686_21_gram65
private theorem box27686_21_gram63_checked : box27686_21_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram63_run box27686_21_gram63_left_eq box27686_21_gram63_right_eq box27686_21_gram64_checked box27686_21_gram65_checked

def box27686_21_gram59 : Tree 12 := .split 0 0x0 1 7 (-139263774643869) box27686_21_gram60 box27686_21_gram63
private theorem box27686_21_gram59_checked : box27686_21_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram59_run box27686_21_gram59_left_eq box27686_21_gram59_right_eq box27686_21_gram60_checked box27686_21_gram63_checked

private def box27686_21_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram58_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_21_gram66_run0 : Option (Grid 12) := box27686_21_gram66_run0Rows.map Grid.ofRows
private theorem box27686_21_gram66_run0_eq : (box27686_21_gram58_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_21_gram66_run0 := by decide +kernel

private theorem box27686_21_gram66_run : box27686_21_gram58_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_21_gram66_run0 :=
  box27686_21_gram66_run0_eq

private def box27686_21_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram66_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram66_left : Option (Grid 12) := box27686_21_gram66_leftRows.map Grid.ofRows
private theorem box27686_21_gram66_left_eq : splitChild? row27686Orientation.signs box27686_21_gram66_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram66_left := by decide +kernel

private def box27686_21_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram66_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram66_right : Option (Grid 12) := box27686_21_gram66_rightRows.map Grid.ofRows
private theorem box27686_21_gram66_right_eq : splitChild? row27686Orientation.signs box27686_21_gram66_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram66_right := by decide +kernel

private def box27686_21_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram66_left.bind (run row27686Orientation.signs 5 0x43709740a47197417031))).map Grid.toRows)
private def box27686_21_gram67_run0 : Option (Grid 12) := box27686_21_gram67_run0Rows.map Grid.ofRows
private theorem box27686_21_gram67_run0_eq : (box27686_21_gram66_left.bind (run row27686Orientation.signs 5 0x43709740a47197417031)) = box27686_21_gram67_run0 := by decide +kernel

private theorem box27686_21_gram67_run : box27686_21_gram66_left.bind (run row27686Orientation.signs 5 0x43709740a47197417031) = box27686_21_gram67_run0 :=
  box27686_21_gram67_run0_eq

private def box27686_21_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram67_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram67_left : Option (Grid 12) := box27686_21_gram67_leftRows.map Grid.ofRows
private theorem box27686_21_gram67_left_eq : splitChild? row27686Orientation.signs box27686_21_gram67_run0 0 0 1 10 (47813236682661) false = box27686_21_gram67_left := by decide +kernel

private def box27686_21_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram67_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram67_right : Option (Grid 12) := box27686_21_gram67_rightRows.map Grid.ofRows
private theorem box27686_21_gram67_right_eq : splitChild? row27686Orientation.signs box27686_21_gram67_run0 0 0 1 10 (47813236682661) true = box27686_21_gram67_right := by decide +kernel

private def box27686_21_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram67_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_21_gram68_run0 : Option (Grid 12) := box27686_21_gram68_run0Rows.map Grid.ofRows
private theorem box27686_21_gram68_run0_eq : (box27686_21_gram67_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_21_gram68_run0 := by decide +kernel

private theorem box27686_21_gram68_run : box27686_21_gram67_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_21_gram68_run0 :=
  box27686_21_gram68_run0_eq

def box27686_21_gram68 : Tree 12 := .close 2 0x517275a1
private theorem box27686_21_gram68_checked : box27686_21_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram67_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram68_run (by decide +kernel)

private def box27686_21_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram67_right.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_21_gram69_run0 : Option (Grid 12) := box27686_21_gram69_run0Rows.map Grid.ofRows
private theorem box27686_21_gram69_run0_eq : (box27686_21_gram67_right.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341)) = box27686_21_gram69_run0 := by decide +kernel

private theorem box27686_21_gram69_run : box27686_21_gram67_right.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341) = box27686_21_gram69_run0 :=
  box27686_21_gram69_run0_eq

def box27686_21_gram69 : Tree 12 := .close 9 0x987387a1987087a38073a34187a3a471a341
private theorem box27686_21_gram69_checked : box27686_21_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram67_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram69_run (by decide +kernel)

def box27686_21_gram67 : Tree 12 := .split 5 0x43709740a47197417031 1 10 (47813236682661) box27686_21_gram68 box27686_21_gram69
private theorem box27686_21_gram67_checked : box27686_21_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram66_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram67_run box27686_21_gram67_left_eq box27686_21_gram67_right_eq box27686_21_gram68_checked box27686_21_gram69_checked

private def box27686_21_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram66_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_21_gram70_run0 : Option (Grid 12) := box27686_21_gram70_run0Rows.map Grid.ofRows
private theorem box27686_21_gram70_run0_eq : (box27686_21_gram66_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_21_gram70_run0 := by decide +kernel

private theorem box27686_21_gram70_run : box27686_21_gram66_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_21_gram70_run0 :=
  box27686_21_gram70_run0_eq

private def box27686_21_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram70_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram70_left : Option (Grid 12) := box27686_21_gram70_leftRows.map Grid.ofRows
private theorem box27686_21_gram70_left_eq : splitChild? row27686Orientation.signs box27686_21_gram70_run0 0 0 1 10 (47813236682661) false = box27686_21_gram70_left := by decide +kernel

private def box27686_21_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram70_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram70_right : Option (Grid 12) := box27686_21_gram70_rightRows.map Grid.ofRows
private theorem box27686_21_gram70_right_eq : splitChild? row27686Orientation.signs box27686_21_gram70_run0 0 0 1 10 (47813236682661) true = box27686_21_gram70_right := by decide +kernel

private def box27686_21_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram70_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_21_gram71_run0 : Option (Grid 12) := box27686_21_gram71_run0Rows.map Grid.ofRows
private theorem box27686_21_gram71_run0_eq : (box27686_21_gram70_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_21_gram71_run0 := by decide +kernel

private theorem box27686_21_gram71_run : box27686_21_gram70_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_21_gram71_run0 :=
  box27686_21_gram71_run0_eq

private def box27686_21_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram71_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram71_left : Option (Grid 12) := box27686_21_gram71_leftRows.map Grid.ofRows
private theorem box27686_21_gram71_left_eq : splitChild? row27686Orientation.signs box27686_21_gram71_run0 0 0 3 7 (6139022941609) false = box27686_21_gram71_left := by decide +kernel

private def box27686_21_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram71_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram71_right : Option (Grid 12) := box27686_21_gram71_rightRows.map Grid.ofRows
private theorem box27686_21_gram71_right_eq : splitChild? row27686Orientation.signs box27686_21_gram71_run0 0 0 3 7 (6139022941609) true = box27686_21_gram71_right := by decide +kernel

private def box27686_21_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram71_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a39173a3414031974043714375))).map Grid.toRows)
private def box27686_21_gram72_run0 : Option (Grid 12) := box27686_21_gram72_run0Rows.map Grid.ofRows
private theorem box27686_21_gram72_run0_eq : (box27686_21_gram71_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a39173a3414031974043714375)) = box27686_21_gram72_run0 := by decide +kernel

private theorem box27686_21_gram72_run : box27686_21_gram71_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a39173a3414031974043714375) = box27686_21_gram72_run0 :=
  box27686_21_gram72_run0_eq

def box27686_21_gram72 : Tree 12 := .close 11 0x987387a19871974087a39173a3414031974043714375
private theorem box27686_21_gram72_checked : box27686_21_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram71_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram72_run (by decide +kernel)

private def box27686_21_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram71_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031))).map Grid.toRows)
private def box27686_21_gram73_run0 : Option (Grid 12) := box27686_21_gram73_run0Rows.map Grid.ofRows
private theorem box27686_21_gram73_run0_eq : (box27686_21_gram71_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031)) = box27686_21_gram73_run0 := by decide +kernel

private theorem box27686_21_gram73_run : box27686_21_gram71_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a39173a341437143707031) = box27686_21_gram73_run0 :=
  box27686_21_gram73_run0_eq

def box27686_21_gram73 : Tree 12 := .close 10 0x987387a19871974087a39173a341437143707031
private theorem box27686_21_gram73_checked : box27686_21_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram71_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram73_run (by decide +kernel)

def box27686_21_gram71 : Tree 12 := .split 3 0x75a154a1a471 3 7 (6139022941609) box27686_21_gram72 box27686_21_gram73
private theorem box27686_21_gram71_checked : box27686_21_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram70_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram71_run box27686_21_gram71_left_eq box27686_21_gram71_right_eq box27686_21_gram72_checked box27686_21_gram73_checked

private def box27686_21_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram70_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_21_gram74_run0 : Option (Grid 12) := box27686_21_gram74_run0Rows.map Grid.ofRows
private theorem box27686_21_gram74_run0_eq : (box27686_21_gram70_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_21_gram74_run0 := by decide +kernel

private theorem box27686_21_gram74_run : box27686_21_gram70_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_21_gram74_run0 :=
  box27686_21_gram74_run0_eq

private def box27686_21_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram74_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram74_left : Option (Grid 12) := box27686_21_gram74_leftRows.map Grid.ofRows
private theorem box27686_21_gram74_left_eq : splitChild? row27686Orientation.signs box27686_21_gram74_run0 0 0 3 7 (6139022941609) false = box27686_21_gram74_left := by decide +kernel

private def box27686_21_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram74_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram74_right : Option (Grid 12) := box27686_21_gram74_rightRows.map Grid.ofRows
private theorem box27686_21_gram74_right_eq : splitChild? row27686Orientation.signs box27686_21_gram74_run0 0 0 3 7 (6139022941609) true = box27686_21_gram74_right := by decide +kernel

private def box27686_21_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram74_left.bind (run row27686Orientation.signs 8 0x987387a1987187a39173a34197404371))).map Grid.toRows)
private def box27686_21_gram75_run0 : Option (Grid 12) := box27686_21_gram75_run0Rows.map Grid.ofRows
private theorem box27686_21_gram75_run0_eq : (box27686_21_gram74_left.bind (run row27686Orientation.signs 8 0x987387a1987187a39173a34197404371)) = box27686_21_gram75_run0 := by decide +kernel

private theorem box27686_21_gram75_run : box27686_21_gram74_left.bind (run row27686Orientation.signs 8 0x987387a1987187a39173a34197404371) = box27686_21_gram75_run0 :=
  box27686_21_gram75_run0_eq

def box27686_21_gram75 : Tree 12 := .close 8 0x987387a1987187a39173a34197404371
private theorem box27686_21_gram75_checked : box27686_21_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram75_run (by decide +kernel)

private def box27686_21_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram74_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370))).map Grid.toRows)
private def box27686_21_gram76_run0 : Option (Grid 12) := box27686_21_gram76_run0Rows.map Grid.ofRows
private theorem box27686_21_gram76_run0_eq : (box27686_21_gram74_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370)) = box27686_21_gram76_run0 := by decide +kernel

private theorem box27686_21_gram76_run : box27686_21_gram74_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a371a34170314370) = box27686_21_gram76_run0 :=
  box27686_21_gram76_run0_eq

def box27686_21_gram76 : Tree 12 := .close 10 0x90839873807387a1974087a3a371a34170314370
private theorem box27686_21_gram76_checked : box27686_21_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram76_run (by decide +kernel)

def box27686_21_gram74 : Tree 12 := .split 3 0x435154a1a471 3 7 (6139022941609) box27686_21_gram75 box27686_21_gram76
private theorem box27686_21_gram74_checked : box27686_21_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram74_run box27686_21_gram74_left_eq box27686_21_gram74_right_eq box27686_21_gram75_checked box27686_21_gram76_checked

def box27686_21_gram70 : Tree 12 := .split 3 0x547197417031 1 10 (47813236682661) box27686_21_gram71 box27686_21_gram74
private theorem box27686_21_gram70_checked : box27686_21_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram66_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram70_run box27686_21_gram70_left_eq box27686_21_gram70_right_eq box27686_21_gram71_checked box27686_21_gram74_checked

def box27686_21_gram66 : Tree 12 := .split 1 0x9173 1 7 (-139263774643869) box27686_21_gram67 box27686_21_gram70
private theorem box27686_21_gram66_checked : box27686_21_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram66_run box27686_21_gram66_left_eq box27686_21_gram66_right_eq box27686_21_gram67_checked box27686_21_gram70_checked

def box27686_21_gram58 : Tree 12 := .split 0 0x0 3 7 (-5726427362695) box27686_21_gram59 box27686_21_gram66
private theorem box27686_21_gram58_checked : box27686_21_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram58_run box27686_21_gram58_left_eq box27686_21_gram58_right_eq box27686_21_gram59_checked box27686_21_gram66_checked

private def box27686_21_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram57_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_21_gram77_run0 : Option (Grid 12) := box27686_21_gram77_run0Rows.map Grid.ofRows
private theorem box27686_21_gram77_run0_eq : (box27686_21_gram57_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_21_gram77_run0 := by decide +kernel

private theorem box27686_21_gram77_run : box27686_21_gram57_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_21_gram77_run0 :=
  box27686_21_gram77_run0_eq

private def box27686_21_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram77_run0 0 0 3 7 (-5726427362695) false).map Grid.toRows)
private def box27686_21_gram77_left : Option (Grid 12) := box27686_21_gram77_leftRows.map Grid.ofRows
private theorem box27686_21_gram77_left_eq : splitChild? row27686Orientation.signs box27686_21_gram77_run0 0 0 3 7 (-5726427362695) false = box27686_21_gram77_left := by decide +kernel

private def box27686_21_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram77_run0 0 0 3 7 (-5726427362695) true).map Grid.toRows)
private def box27686_21_gram77_right : Option (Grid 12) := box27686_21_gram77_rightRows.map Grid.ofRows
private theorem box27686_21_gram77_right_eq : splitChild? row27686Orientation.signs box27686_21_gram77_run0 0 0 3 7 (-5726427362695) true = box27686_21_gram77_right := by decide +kernel

private theorem box27686_21_gram78_run : box27686_21_gram77_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram77_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram77_left

private def box27686_21_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram77_left 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram78_left : Option (Grid 12) := box27686_21_gram78_leftRows.map Grid.ofRows
private theorem box27686_21_gram78_left_eq : splitChild? row27686Orientation.signs box27686_21_gram77_left 0 0 1 7 (-139263774643869) false = box27686_21_gram78_left := by decide +kernel

private def box27686_21_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram77_left 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram78_right : Option (Grid 12) := box27686_21_gram78_rightRows.map Grid.ofRows
private theorem box27686_21_gram78_right_eq : splitChild? row27686Orientation.signs box27686_21_gram77_left 0 0 1 7 (-139263774643869) true = box27686_21_gram78_right := by decide +kernel

private def box27686_21_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram78_left.bind (run row27686Orientation.signs 8 0x403197404371a9414370917497417031))).map Grid.toRows)
private def box27686_21_gram79_run0 : Option (Grid 12) := box27686_21_gram79_run0Rows.map Grid.ofRows
private theorem box27686_21_gram79_run0_eq : (box27686_21_gram78_left.bind (run row27686Orientation.signs 8 0x403197404371a9414370917497417031)) = box27686_21_gram79_run0 := by decide +kernel

private theorem box27686_21_gram79_run : box27686_21_gram78_left.bind (run row27686Orientation.signs 8 0x403197404371a9414370917497417031) = box27686_21_gram79_run0 :=
  box27686_21_gram79_run0_eq

private def box27686_21_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram79_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram79_left : Option (Grid 12) := box27686_21_gram79_leftRows.map Grid.ofRows
private theorem box27686_21_gram79_left_eq : splitChild? row27686Orientation.signs box27686_21_gram79_run0 0 0 1 10 (93538505663265) false = box27686_21_gram79_left := by decide +kernel

private def box27686_21_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram79_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram79_right : Option (Grid 12) := box27686_21_gram79_rightRows.map Grid.ofRows
private theorem box27686_21_gram79_right_eq : splitChild? row27686Orientation.signs box27686_21_gram79_run0 0 0 1 10 (93538505663265) true = box27686_21_gram79_right := by decide +kernel

private def box27686_21_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram79_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a073a341a041a471))).map Grid.toRows)
private def box27686_21_gram80_run0 : Option (Grid 12) := box27686_21_gram80_run0Rows.map Grid.ofRows
private theorem box27686_21_gram80_run0_eq : (box27686_21_gram79_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a073a341a041a471)) = box27686_21_gram80_run0 := by decide +kernel

private theorem box27686_21_gram80_run : box27686_21_gram79_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a073a341a041a471) = box27686_21_gram80_run0 :=
  box27686_21_gram80_run0_eq

def box27686_21_gram80 : Tree 12 := .close 11 0xa19791a4a9839870a94087a380a3a073a341a041a471
private theorem box27686_21_gram80_checked : box27686_21_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram80_run (by decide +kernel)

private def box27686_21_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram79_right.bind (run row27686Orientation.signs 5 0x87a380a3a341a041a471))).map Grid.toRows)
private def box27686_21_gram81_run0 : Option (Grid 12) := box27686_21_gram81_run0Rows.map Grid.ofRows
private theorem box27686_21_gram81_run0_eq : (box27686_21_gram79_right.bind (run row27686Orientation.signs 5 0x87a380a3a341a041a471)) = box27686_21_gram81_run0 := by decide +kernel

private theorem box27686_21_gram81_run : box27686_21_gram79_right.bind (run row27686Orientation.signs 5 0x87a380a3a341a041a471) = box27686_21_gram81_run0 :=
  box27686_21_gram81_run0_eq

private def box27686_21_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram81_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram81_left : Option (Grid 12) := box27686_21_gram81_leftRows.map Grid.ofRows
private theorem box27686_21_gram81_left_eq : splitChild? row27686Orientation.signs box27686_21_gram81_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram81_left := by decide +kernel

private def box27686_21_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram81_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram81_right : Option (Grid 12) := box27686_21_gram81_rightRows.map Grid.ofRows
private theorem box27686_21_gram81_right_eq : splitChild? row27686Orientation.signs box27686_21_gram81_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram81_right := by decide +kernel

private def box27686_21_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram81_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031))).map Grid.toRows)
private def box27686_21_gram82_run0 : Option (Grid 12) := box27686_21_gram82_run0Rows.map Grid.ofRows
private theorem box27686_21_gram82_run0_eq : (box27686_21_gram81_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031)) = box27686_21_gram82_run0 := by decide +kernel

private theorem box27686_21_gram82_run : box27686_21_gram81_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031) = box27686_21_gram82_run0 :=
  box27686_21_gram82_run0_eq

def box27686_21_gram82 : Tree 12 := .close 7 0x73a887939870974087a390737031
private theorem box27686_21_gram82_checked : box27686_21_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram81_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram82_run (by decide +kernel)

private def box27686_21_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram81_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a3907380737031))).map Grid.toRows)
private def box27686_21_gram83_run0 : Option (Grid 12) := box27686_21_gram83_run0Rows.map Grid.ofRows
private theorem box27686_21_gram83_run0_eq : (box27686_21_gram81_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a3907380737031)) = box27686_21_gram83_run0 := by decide +kernel

private theorem box27686_21_gram83_run : box27686_21_gram81_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a3907380737031) = box27686_21_gram83_run0 :=
  box27686_21_gram83_run0_eq

def box27686_21_gram83 : Tree 12 := .close 8 0x73a887939870974087a3907380737031
private theorem box27686_21_gram83_checked : box27686_21_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram81_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram83_run (by decide +kernel)

def box27686_21_gram81 : Tree 12 := .split 5 0x87a380a3a341a041a471 3 7 (-17591877666999) box27686_21_gram82 box27686_21_gram83
private theorem box27686_21_gram81_checked : box27686_21_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram81_run box27686_21_gram81_left_eq box27686_21_gram81_right_eq box27686_21_gram82_checked box27686_21_gram83_checked

def box27686_21_gram79 : Tree 12 := .split 8 0x403197404371a9414370917497417031 1 10 (93538505663265) box27686_21_gram80 box27686_21_gram81
private theorem box27686_21_gram79_checked : box27686_21_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram79_run box27686_21_gram79_left_eq box27686_21_gram79_right_eq box27686_21_gram80_checked box27686_21_gram81_checked

private def box27686_21_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram78_right.bind (run row27686Orientation.signs 9 0x40319143437143515471a94175a197417031))).map Grid.toRows)
private def box27686_21_gram84_run0 : Option (Grid 12) := box27686_21_gram84_run0Rows.map Grid.ofRows
private theorem box27686_21_gram84_run0_eq : (box27686_21_gram78_right.bind (run row27686Orientation.signs 9 0x40319143437143515471a94175a197417031)) = box27686_21_gram84_run0 := by decide +kernel

private theorem box27686_21_gram84_run : box27686_21_gram78_right.bind (run row27686Orientation.signs 9 0x40319143437143515471a94175a197417031) = box27686_21_gram84_run0 :=
  box27686_21_gram84_run0_eq

private def box27686_21_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram84_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram84_left : Option (Grid 12) := box27686_21_gram84_leftRows.map Grid.ofRows
private theorem box27686_21_gram84_left_eq : splitChild? row27686Orientation.signs box27686_21_gram84_run0 0 0 1 10 (93538505663265) false = box27686_21_gram84_left := by decide +kernel

private def box27686_21_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram84_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram84_right : Option (Grid 12) := box27686_21_gram84_rightRows.map Grid.ofRows
private theorem box27686_21_gram84_right_eq : splitChild? row27686Orientation.signs box27686_21_gram84_run0 0 0 1 10 (93538505663265) true = box27686_21_gram84_right := by decide +kernel

private def box27686_21_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram84_left.bind (run row27686Orientation.signs 8 0x817484939810807387a187a3a341a471))).map Grid.toRows)
private def box27686_21_gram85_run0 : Option (Grid 12) := box27686_21_gram85_run0Rows.map Grid.ofRows
private theorem box27686_21_gram85_run0_eq : (box27686_21_gram84_left.bind (run row27686Orientation.signs 8 0x817484939810807387a187a3a341a471)) = box27686_21_gram85_run0 := by decide +kernel

private theorem box27686_21_gram85_run : box27686_21_gram84_left.bind (run row27686Orientation.signs 8 0x817484939810807387a187a3a341a471) = box27686_21_gram85_run0 :=
  box27686_21_gram85_run0_eq

def box27686_21_gram85 : Tree 12 := .close 8 0x817484939810807387a187a3a341a471
private theorem box27686_21_gram85_checked : box27686_21_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram85_run (by decide +kernel)

private def box27686_21_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram84_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_21_gram86_run0 : Option (Grid 12) := box27686_21_gram86_run0Rows.map Grid.ofRows
private theorem box27686_21_gram86_run0_eq : (box27686_21_gram84_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram86_run0 := by decide +kernel

private theorem box27686_21_gram86_run : box27686_21_gram84_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram86_run0 :=
  box27686_21_gram86_run0_eq

private def box27686_21_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram86_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram86_left : Option (Grid 12) := box27686_21_gram86_leftRows.map Grid.ofRows
private theorem box27686_21_gram86_left_eq : splitChild? row27686Orientation.signs box27686_21_gram86_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram86_left := by decide +kernel

private def box27686_21_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram86_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram86_right : Option (Grid 12) := box27686_21_gram86_rightRows.map Grid.ofRows
private theorem box27686_21_gram86_right_eq : splitChild? row27686Orientation.signs box27686_21_gram86_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram86_right := by decide +kernel

private def box27686_21_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram86_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940a983a0838091a3419831a490a983a08391738091a3419831a490a94097409140a983a08391739073809198319740914091739073a341a0414031974043717031))).map Grid.toRows)
private def box27686_21_gram87_run0 : Option (Grid 12) := box27686_21_gram87_run0Rows.map Grid.ofRows
private theorem box27686_21_gram87_run0_eq : (box27686_21_gram86_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940a983a0838091a3419831a490a983a08391738091a3419831a490a94097409140a983a08391739073809198319740914091739073a341a0414031974043717031)) = box27686_21_gram87_run0 := by decide +kernel

private def box27686_21_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram87_run0.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940))).map Grid.toRows)
private def box27686_21_gram87_run32 : Option (Grid 12) := box27686_21_gram87_run32Rows.map Grid.ofRows
private theorem box27686_21_gram87_run32_eq : (box27686_21_gram87_run0.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940)) = box27686_21_gram87_run32 := by decide +kernel

private theorem box27686_21_gram87_run : box27686_21_gram86_left.bind (run row27686Orientation.signs 64 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940a983a0838091a3419831a490a983a08391738091a3419831a490a94097409140a983a08391739073809198319740914091739073a341a0414031974043717031) = box27686_21_gram87_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940a983a0838091a3419831a490a983a08391738091a3419831a490a94097409140a983a08391739073809198319740914091739073a341a0414031974043717031 box27686_21_gram87_run0_eq (box27686_21_gram87_run32_eq)

def box27686_21_gram87 : Tree 12 := .close 64 0x73a88793a341a490984073a887938493a983a08380918471984087a380a38471a341a490a94084a787a387938493a983a083a341a490a983a083a341a490a940a983a0838091a3419831a490a983a08391738091a3419831a490a94097409140a983a08391739073809198319740914091739073a341a0414031974043717031
private theorem box27686_21_gram87_checked : box27686_21_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram87_run (by decide +kernel)

private def box27686_21_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram86_right.bind (run row27686Orientation.signs 8 0x8091983191739740914087a3a3717031))).map Grid.toRows)
private def box27686_21_gram88_run0 : Option (Grid 12) := box27686_21_gram88_run0Rows.map Grid.ofRows
private theorem box27686_21_gram88_run0_eq : (box27686_21_gram86_right.bind (run row27686Orientation.signs 8 0x8091983191739740914087a3a3717031)) = box27686_21_gram88_run0 := by decide +kernel

private theorem box27686_21_gram88_run : box27686_21_gram86_right.bind (run row27686Orientation.signs 8 0x8091983191739740914087a3a3717031) = box27686_21_gram88_run0 :=
  box27686_21_gram88_run0_eq

private def box27686_21_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram88_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram88_left : Option (Grid 12) := box27686_21_gram88_leftRows.map Grid.ofRows
private theorem box27686_21_gram88_left_eq : splitChild? row27686Orientation.signs box27686_21_gram88_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram88_left := by decide +kernel

private def box27686_21_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram88_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram88_right : Option (Grid 12) := box27686_21_gram88_rightRows.map Grid.ofRows
private theorem box27686_21_gram88_right_eq : splitChild? row27686Orientation.signs box27686_21_gram88_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram88_right := by decide +kernel

private def box27686_21_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram88_left.bind (run row27686Orientation.signs 17 0xa08484939873807387a19810a09487a380a3a983a083a0739073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram89_run0 : Option (Grid 12) := box27686_21_gram89_run0Rows.map Grid.ofRows
private theorem box27686_21_gram89_run0_eq : (box27686_21_gram88_left.bind (run row27686Orientation.signs 17 0xa08484939873807387a19810a09487a380a3a983a083a0739073a471a37143717031)) = box27686_21_gram89_run0 := by decide +kernel

private theorem box27686_21_gram89_run : box27686_21_gram88_left.bind (run row27686Orientation.signs 17 0xa08484939873807387a19810a09487a380a3a983a083a0739073a471a37143717031) = box27686_21_gram89_run0 :=
  box27686_21_gram89_run0_eq

def box27686_21_gram89 : Tree 12 := .close 17 0xa08484939873807387a19810a09487a380a3a983a083a0739073a471a37143717031
private theorem box27686_21_gram89_checked : box27686_21_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram89_run (by decide +kernel)

private def box27686_21_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram88_right.bind (run row27686Orientation.signs 21 0xa08484939873807387a180918471a04140319870a09487a38493a9839173a0739871a471a37143717031))).map Grid.toRows)
private def box27686_21_gram90_run0 : Option (Grid 12) := box27686_21_gram90_run0Rows.map Grid.ofRows
private theorem box27686_21_gram90_run0_eq : (box27686_21_gram88_right.bind (run row27686Orientation.signs 21 0xa08484939873807387a180918471a04140319870a09487a38493a9839173a0739871a471a37143717031)) = box27686_21_gram90_run0 := by decide +kernel

private theorem box27686_21_gram90_run : box27686_21_gram88_right.bind (run row27686Orientation.signs 21 0xa08484939873807387a180918471a04140319870a09487a38493a9839173a0739871a471a37143717031) = box27686_21_gram90_run0 :=
  box27686_21_gram90_run0_eq

def box27686_21_gram90 : Tree 12 := .close 21 0xa08484939873807387a180918471a04140319870a09487a38493a9839173a0739871a471a37143717031
private theorem box27686_21_gram90_checked : box27686_21_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram90_run (by decide +kernel)

def box27686_21_gram88 : Tree 12 := .split 8 0x8091983191739740914087a3a3717031 1 7 (-127832457398718) box27686_21_gram89 box27686_21_gram90
private theorem box27686_21_gram88_checked : box27686_21_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram88_run box27686_21_gram88_left_eq box27686_21_gram88_right_eq box27686_21_gram89_checked box27686_21_gram90_checked

def box27686_21_gram86 : Tree 12 := .split 1 0xa471 3 7 (-17591877666999) box27686_21_gram87 box27686_21_gram88
private theorem box27686_21_gram86_checked : box27686_21_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram86_run box27686_21_gram86_left_eq box27686_21_gram86_right_eq box27686_21_gram87_checked box27686_21_gram88_checked

def box27686_21_gram84 : Tree 12 := .split 9 0x40319143437143515471a94175a197417031 1 10 (93538505663265) box27686_21_gram85 box27686_21_gram86
private theorem box27686_21_gram84_checked : box27686_21_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram84_run box27686_21_gram84_left_eq box27686_21_gram84_right_eq box27686_21_gram85_checked box27686_21_gram86_checked

def box27686_21_gram78 : Tree 12 := .split 0 0x0 1 7 (-139263774643869) box27686_21_gram79 box27686_21_gram84
private theorem box27686_21_gram78_checked : box27686_21_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram77_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram78_run box27686_21_gram78_left_eq box27686_21_gram78_right_eq box27686_21_gram79_checked box27686_21_gram84_checked

private def box27686_21_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram77_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_21_gram91_run0 : Option (Grid 12) := box27686_21_gram91_run0Rows.map Grid.ofRows
private theorem box27686_21_gram91_run0_eq : (box27686_21_gram77_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_21_gram91_run0 := by decide +kernel

private theorem box27686_21_gram91_run : box27686_21_gram77_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_21_gram91_run0 :=
  box27686_21_gram91_run0_eq

private def box27686_21_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram91_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram91_left : Option (Grid 12) := box27686_21_gram91_leftRows.map Grid.ofRows
private theorem box27686_21_gram91_left_eq : splitChild? row27686Orientation.signs box27686_21_gram91_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram91_left := by decide +kernel

private def box27686_21_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram91_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram91_right : Option (Grid 12) := box27686_21_gram91_rightRows.map Grid.ofRows
private theorem box27686_21_gram91_right_eq : splitChild? row27686Orientation.signs box27686_21_gram91_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram91_right := by decide +kernel

private def box27686_21_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram91_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031))).map Grid.toRows)
private def box27686_21_gram92_run0 : Option (Grid 12) := box27686_21_gram92_run0Rows.map Grid.ofRows
private theorem box27686_21_gram92_run0_eq : (box27686_21_gram91_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031)) = box27686_21_gram92_run0 := by decide +kernel

private theorem box27686_21_gram92_run : box27686_21_gram91_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031) = box27686_21_gram92_run0 :=
  box27686_21_gram92_run0_eq

private def box27686_21_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram92_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram92_left : Option (Grid 12) := box27686_21_gram92_leftRows.map Grid.ofRows
private theorem box27686_21_gram92_left_eq : splitChild? row27686Orientation.signs box27686_21_gram92_run0 0 0 1 10 (93538505663265) false = box27686_21_gram92_left := by decide +kernel

private def box27686_21_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram92_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram92_right : Option (Grid 12) := box27686_21_gram92_rightRows.map Grid.ofRows
private theorem box27686_21_gram92_right_eq : splitChild? row27686Orientation.signs box27686_21_gram92_run0 0 0 1 10 (93538505663265) true = box27686_21_gram92_right := by decide +kernel

private def box27686_21_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram92_left.bind (run row27686Orientation.signs 10 0xa094a983a073987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_21_gram93_run0 : Option (Grid 12) := box27686_21_gram93_run0Rows.map Grid.ofRows
private theorem box27686_21_gram93_run0_eq : (box27686_21_gram92_left.bind (run row27686Orientation.signs 10 0xa094a983a073987087a38073a34187a3a471a341)) = box27686_21_gram93_run0 := by decide +kernel

private theorem box27686_21_gram93_run : box27686_21_gram92_left.bind (run row27686Orientation.signs 10 0xa094a983a073987087a38073a34187a3a471a341) = box27686_21_gram93_run0 :=
  box27686_21_gram93_run0_eq

def box27686_21_gram93 : Tree 12 := .close 10 0xa094a983a073987087a38073a34187a3a471a341
private theorem box27686_21_gram93_checked : box27686_21_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram93_run (by decide +kernel)

private def box27686_21_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram92_right.bind (run row27686Orientation.signs 3 0x87a3a471a341))).map Grid.toRows)
private def box27686_21_gram94_run0 : Option (Grid 12) := box27686_21_gram94_run0Rows.map Grid.ofRows
private theorem box27686_21_gram94_run0_eq : (box27686_21_gram92_right.bind (run row27686Orientation.signs 3 0x87a3a471a341)) = box27686_21_gram94_run0 := by decide +kernel

private theorem box27686_21_gram94_run : box27686_21_gram92_right.bind (run row27686Orientation.signs 3 0x87a3a471a341) = box27686_21_gram94_run0 :=
  box27686_21_gram94_run0_eq

private def box27686_21_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram94_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram94_left : Option (Grid 12) := box27686_21_gram94_leftRows.map Grid.ofRows
private theorem box27686_21_gram94_left_eq : splitChild? row27686Orientation.signs box27686_21_gram94_run0 0 0 3 7 (6139022941609) false = box27686_21_gram94_left := by decide +kernel

private def box27686_21_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram94_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram94_right : Option (Grid 12) := box27686_21_gram94_rightRows.map Grid.ofRows
private theorem box27686_21_gram94_right_eq : splitChild? row27686Orientation.signs box27686_21_gram94_run0 0 0 3 7 (6139022941609) true = box27686_21_gram94_right := by decide +kernel

private def box27686_21_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram94_left.bind (run row27686Orientation.signs 11 0x73a887939870974087a390738073a34187a343717031))).map Grid.toRows)
private def box27686_21_gram95_run0 : Option (Grid 12) := box27686_21_gram95_run0Rows.map Grid.ofRows
private theorem box27686_21_gram95_run0_eq : (box27686_21_gram94_left.bind (run row27686Orientation.signs 11 0x73a887939870974087a390738073a34187a343717031)) = box27686_21_gram95_run0 := by decide +kernel

private theorem box27686_21_gram95_run : box27686_21_gram94_left.bind (run row27686Orientation.signs 11 0x73a887939870974087a390738073a34187a343717031) = box27686_21_gram95_run0 :=
  box27686_21_gram95_run0_eq

def box27686_21_gram95 : Tree 12 := .close 11 0x73a887939870974087a390738073a34187a343717031
private theorem box27686_21_gram95_checked : box27686_21_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram94_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram95_run (by decide +kernel)

private def box27686_21_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram94_right.bind (run row27686Orientation.signs 19 0xa983a341a4909870a940a09787a3a983a0739073a34140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_21_gram96_run0 : Option (Grid 12) := box27686_21_gram96_run0Rows.map Grid.ofRows
private theorem box27686_21_gram96_run0_eq : (box27686_21_gram94_right.bind (run row27686Orientation.signs 19 0xa983a341a4909870a940a09787a3a983a0739073a34140319870974087a39073807343717031)) = box27686_21_gram96_run0 := by decide +kernel

private theorem box27686_21_gram96_run : box27686_21_gram94_right.bind (run row27686Orientation.signs 19 0xa983a341a4909870a940a09787a3a983a0739073a34140319870974087a39073807343717031) = box27686_21_gram96_run0 :=
  box27686_21_gram96_run0_eq

def box27686_21_gram96 : Tree 12 := .close 19 0xa983a341a4909870a940a09787a3a983a0739073a34140319870974087a39073807343717031
private theorem box27686_21_gram96_checked : box27686_21_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram94_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram96_run (by decide +kernel)

def box27686_21_gram94 : Tree 12 := .split 3 0x87a3a471a341 3 7 (6139022941609) box27686_21_gram95 box27686_21_gram96
private theorem box27686_21_gram94_checked : box27686_21_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram92_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram94_run box27686_21_gram94_left_eq box27686_21_gram94_right_eq box27686_21_gram95_checked box27686_21_gram96_checked

def box27686_21_gram92 : Tree 12 := .split 7 0x4371a94143709740a47197417031 1 10 (93538505663265) box27686_21_gram93 box27686_21_gram94
private theorem box27686_21_gram92_checked : box27686_21_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram92_run box27686_21_gram92_left_eq box27686_21_gram92_right_eq box27686_21_gram93_checked box27686_21_gram94_checked

private def box27686_21_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram91_right.bind (run row27686Orientation.signs 7 0x43714351974054a1a47197417031))).map Grid.toRows)
private def box27686_21_gram97_run0 : Option (Grid 12) := box27686_21_gram97_run0Rows.map Grid.ofRows
private theorem box27686_21_gram97_run0_eq : (box27686_21_gram91_right.bind (run row27686Orientation.signs 7 0x43714351974054a1a47197417031)) = box27686_21_gram97_run0 := by decide +kernel

private theorem box27686_21_gram97_run : box27686_21_gram91_right.bind (run row27686Orientation.signs 7 0x43714351974054a1a47197417031) = box27686_21_gram97_run0 :=
  box27686_21_gram97_run0_eq

private def box27686_21_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram97_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram97_left : Option (Grid 12) := box27686_21_gram97_leftRows.map Grid.ofRows
private theorem box27686_21_gram97_left_eq : splitChild? row27686Orientation.signs box27686_21_gram97_run0 0 0 1 10 (93538505663265) false = box27686_21_gram97_left := by decide +kernel

private def box27686_21_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram97_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram97_right : Option (Grid 12) := box27686_21_gram97_rightRows.map Grid.ofRows
private theorem box27686_21_gram97_right_eq : splitChild? row27686Orientation.signs box27686_21_gram97_run0 0 0 1 10 (93538505663265) true = box27686_21_gram97_right := by decide +kernel

private def box27686_21_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram97_left.bind (run row27686Orientation.signs 14 0x90749783408184718741849098708493807387a184a787a3a341a471))).map Grid.toRows)
private def box27686_21_gram98_run0 : Option (Grid 12) := box27686_21_gram98_run0Rows.map Grid.ofRows
private theorem box27686_21_gram98_run0_eq : (box27686_21_gram97_left.bind (run row27686Orientation.signs 14 0x90749783408184718741849098708493807387a184a787a3a341a471)) = box27686_21_gram98_run0 := by decide +kernel

private theorem box27686_21_gram98_run : box27686_21_gram97_left.bind (run row27686Orientation.signs 14 0x90749783408184718741849098708493807387a184a787a3a341a471) = box27686_21_gram98_run0 :=
  box27686_21_gram98_run0_eq

def box27686_21_gram98 : Tree 12 := .close 14 0x90749783408184718741849098708493807387a184a787a3a341a471
private theorem box27686_21_gram98_checked : box27686_21_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram97_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram98_run (by decide +kernel)

private theorem box27686_21_gram99_run : box27686_21_gram97_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram97_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram97_right

private def box27686_21_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram97_right 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram99_left : Option (Grid 12) := box27686_21_gram99_leftRows.map Grid.ofRows
private theorem box27686_21_gram99_left_eq : splitChild? row27686Orientation.signs box27686_21_gram97_right 0 0 3 7 (6139022941609) false = box27686_21_gram99_left := by decide +kernel

private def box27686_21_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram97_right 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram99_right : Option (Grid 12) := box27686_21_gram99_rightRows.map Grid.ofRows
private theorem box27686_21_gram99_right_eq : splitChild? row27686Orientation.signs box27686_21_gram97_right 0 0 3 7 (6139022941609) true = box27686_21_gram99_right := by decide +kernel

private theorem box27686_21_gram100_run : box27686_21_gram99_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram99_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram99_left

private def box27686_21_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram99_left 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram100_left : Option (Grid 12) := box27686_21_gram100_leftRows.map Grid.ofRows
private theorem box27686_21_gram100_left_eq : splitChild? row27686Orientation.signs box27686_21_gram99_left 0 0 1 7 (-127832457398718) false = box27686_21_gram100_left := by decide +kernel

private def box27686_21_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram99_left 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram100_right : Option (Grid 12) := box27686_21_gram100_rightRows.map Grid.ofRows
private theorem box27686_21_gram100_right_eq : splitChild? row27686Orientation.signs box27686_21_gram99_left 0 0 1 7 (-127832457398718) true = box27686_21_gram100_right := by decide +kernel

private def box27686_21_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram100_left.bind (run row27686Orientation.signs 9 0x90749783987387a1987187a39173a3717031))).map Grid.toRows)
private def box27686_21_gram101_run0 : Option (Grid 12) := box27686_21_gram101_run0Rows.map Grid.ofRows
private theorem box27686_21_gram101_run0_eq : (box27686_21_gram100_left.bind (run row27686Orientation.signs 9 0x90749783987387a1987187a39173a3717031)) = box27686_21_gram101_run0 := by decide +kernel

private theorem box27686_21_gram101_run : box27686_21_gram100_left.bind (run row27686Orientation.signs 9 0x90749783987387a1987187a39173a3717031) = box27686_21_gram101_run0 :=
  box27686_21_gram101_run0_eq

def box27686_21_gram101 : Tree 12 := .close 9 0x90749783987387a1987187a39173a3717031
private theorem box27686_21_gram101_checked : box27686_21_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram100_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram101_run (by decide +kernel)

private def box27686_21_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram100_right.bind (run row27686Orientation.signs 15 0xa0949074a983978398739740981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram102_run0 : Option (Grid 12) := box27686_21_gram102_run0Rows.map Grid.ofRows
private theorem box27686_21_gram102_run0_eq : (box27686_21_gram100_right.bind (run row27686Orientation.signs 15 0xa0949074a983978398739740981087a380a3a0739143a471a37143717031)) = box27686_21_gram102_run0 := by decide +kernel

private theorem box27686_21_gram102_run : box27686_21_gram100_right.bind (run row27686Orientation.signs 15 0xa0949074a983978398739740981087a380a3a0739143a471a37143717031) = box27686_21_gram102_run0 :=
  box27686_21_gram102_run0_eq

def box27686_21_gram102 : Tree 12 := .close 15 0xa0949074a983978398739740981087a380a3a0739143a471a37143717031
private theorem box27686_21_gram102_checked : box27686_21_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram100_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram102_run (by decide +kernel)

def box27686_21_gram100 : Tree 12 := .split 0 0x0 1 7 (-127832457398718) box27686_21_gram101 box27686_21_gram102
private theorem box27686_21_gram100_checked : box27686_21_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram99_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram100_run box27686_21_gram100_left_eq box27686_21_gram100_right_eq box27686_21_gram101_checked box27686_21_gram102_checked

private def box27686_21_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram99_right.bind (run row27686Orientation.signs 4 0x9740403143717031))).map Grid.toRows)
private def box27686_21_gram103_run0 : Option (Grid 12) := box27686_21_gram103_run0Rows.map Grid.ofRows
private theorem box27686_21_gram103_run0_eq : (box27686_21_gram99_right.bind (run row27686Orientation.signs 4 0x9740403143717031)) = box27686_21_gram103_run0 := by decide +kernel

private theorem box27686_21_gram103_run : box27686_21_gram99_right.bind (run row27686Orientation.signs 4 0x9740403143717031) = box27686_21_gram103_run0 :=
  box27686_21_gram103_run0_eq

private def box27686_21_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram103_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram103_left : Option (Grid 12) := box27686_21_gram103_leftRows.map Grid.ofRows
private theorem box27686_21_gram103_left_eq : splitChild? row27686Orientation.signs box27686_21_gram103_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram103_left := by decide +kernel

private def box27686_21_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram103_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram103_right : Option (Grid 12) := box27686_21_gram103_rightRows.map Grid.ofRows
private theorem box27686_21_gram103_right_eq : splitChild? row27686Orientation.signs box27686_21_gram103_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram103_right := by decide +kernel

private def box27686_21_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram103_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a39073a3717031))).map Grid.toRows)
private def box27686_21_gram104_run0 : Option (Grid 12) := box27686_21_gram104_run0Rows.map Grid.ofRows
private theorem box27686_21_gram104_run0_eq : (box27686_21_gram103_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a39073a3717031)) = box27686_21_gram104_run0 := by decide +kernel

private theorem box27686_21_gram104_run : box27686_21_gram103_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a39073a3717031) = box27686_21_gram104_run0 :=
  box27686_21_gram104_run0_eq

def box27686_21_gram104 : Tree 12 := .close 8 0x987387a19870974087a39073a3717031
private theorem box27686_21_gram104_checked : box27686_21_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram104_run (by decide +kernel)

private def box27686_21_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram103_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871403187a3a37143717031))).map Grid.toRows)
private def box27686_21_gram105_run0 : Option (Grid 12) := box27686_21_gram105_run0Rows.map Grid.ofRows
private theorem box27686_21_gram105_run0_eq : (box27686_21_gram103_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871403187a3a37143717031)) = box27686_21_gram105_run0 := by decide +kernel

private theorem box27686_21_gram105_run : box27686_21_gram103_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871403187a3a37143717031) = box27686_21_gram105_run0 :=
  box27686_21_gram105_run0_eq

def box27686_21_gram105 : Tree 12 := .close 10 0x90749783987387a19871403187a3a37143717031
private theorem box27686_21_gram105_checked : box27686_21_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram103_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram105_run (by decide +kernel)

def box27686_21_gram103 : Tree 12 := .split 4 0x9740403143717031 1 7 (-127832457398718) box27686_21_gram104 box27686_21_gram105
private theorem box27686_21_gram103_checked : box27686_21_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram99_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram103_run box27686_21_gram103_left_eq box27686_21_gram103_right_eq box27686_21_gram104_checked box27686_21_gram105_checked

def box27686_21_gram99 : Tree 12 := .split 0 0x0 3 7 (6139022941609) box27686_21_gram100 box27686_21_gram103
private theorem box27686_21_gram99_checked : box27686_21_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram99_run box27686_21_gram99_left_eq box27686_21_gram99_right_eq box27686_21_gram100_checked box27686_21_gram103_checked

def box27686_21_gram97 : Tree 12 := .split 7 0x43714351974054a1a47197417031 1 10 (93538505663265) box27686_21_gram98 box27686_21_gram99
private theorem box27686_21_gram97_checked : box27686_21_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram97_run box27686_21_gram97_left_eq box27686_21_gram97_right_eq box27686_21_gram98_checked box27686_21_gram99_checked

def box27686_21_gram91 : Tree 12 := .split 1 0x9173 1 7 (-139263774643869) box27686_21_gram92 box27686_21_gram97
private theorem box27686_21_gram91_checked : box27686_21_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram77_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram91_run box27686_21_gram91_left_eq box27686_21_gram91_right_eq box27686_21_gram92_checked box27686_21_gram97_checked

def box27686_21_gram77 : Tree 12 := .split 3 0x435154a1a471 3 7 (-5726427362695) box27686_21_gram78 box27686_21_gram91
private theorem box27686_21_gram77_checked : box27686_21_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram77_run box27686_21_gram77_left_eq box27686_21_gram77_right_eq box27686_21_gram78_checked box27686_21_gram91_checked

def box27686_21_gram57 : Tree 12 := .split 0 0x0 1 10 (70675871172963) box27686_21_gram58 box27686_21_gram77
private theorem box27686_21_gram57_checked : box27686_21_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram57_run box27686_21_gram57_left_eq box27686_21_gram57_right_eq box27686_21_gram58_checked box27686_21_gram77_checked

def box27686_21_gram55 : Tree 12 := .split 0 0x0 1 7 (-162126409134171) box27686_21_gram56 box27686_21_gram57
private theorem box27686_21_gram55_checked : box27686_21_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram55_run box27686_21_gram55_left_eq box27686_21_gram55_right_eq box27686_21_gram56_checked box27686_21_gram57_checked

def box27686_21_gram31 : Tree 12 := .split 0 0x0 3 7 (-29457327971302) box27686_21_gram32 box27686_21_gram55
theorem box27686_21_gram31_checked : box27686_21_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram30_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram31_run box27686_21_gram31_left_eq box27686_21_gram31_right_eq box27686_21_gram32_checked box27686_21_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
