module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds

/-! # Gram checks for row 5498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_14_gram2_run : box5498_14_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram1_left

private def box5498_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram1_left 0 0 2 8 (-164191656871557) false).map Grid.toRows)
private def box5498_14_gram2_left : Option (Grid 12) := box5498_14_gram2_leftRows.map Grid.ofRows
private theorem box5498_14_gram2_left_eq : splitChild? row5498Orientation.signs box5498_14_gram1_left 0 0 2 8 (-164191656871557) false = box5498_14_gram2_left := by decide +kernel

private def box5498_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram1_left 0 0 2 8 (-164191656871557) true).map Grid.toRows)
private def box5498_14_gram2_right : Option (Grid 12) := box5498_14_gram2_rightRows.map Grid.ofRows
private theorem box5498_14_gram2_right_eq : splitChild? row5498Orientation.signs box5498_14_gram1_left 0 0 2 8 (-164191656871557) true = box5498_14_gram2_right := by decide +kernel

private def box5498_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram2_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_14_gram3_run0 : Option (Grid 12) := box5498_14_gram3_run0Rows.map Grid.ofRows
private theorem box5498_14_gram3_run0_eq : (box5498_14_gram2_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_14_gram3_run0 := by decide +kernel

private theorem box5498_14_gram3_run : box5498_14_gram2_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_14_gram3_run0 :=
  box5498_14_gram3_run0_eq

private def box5498_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram3_run0 0 0 3 8 (72029283308753) false).map Grid.toRows)
private def box5498_14_gram3_left : Option (Grid 12) := box5498_14_gram3_leftRows.map Grid.ofRows
private theorem box5498_14_gram3_left_eq : splitChild? row5498Orientation.signs box5498_14_gram3_run0 0 0 3 8 (72029283308753) false = box5498_14_gram3_left := by decide +kernel

private def box5498_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram3_run0 0 0 3 8 (72029283308753) true).map Grid.toRows)
private def box5498_14_gram3_right : Option (Grid 12) := box5498_14_gram3_rightRows.map Grid.ofRows
private theorem box5498_14_gram3_right_eq : splitChild? row5498Orientation.signs box5498_14_gram3_run0 0 0 3 8 (72029283308753) true = box5498_14_gram3_right := by decide +kernel

private def box5498_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_14_gram4_run0 : Option (Grid 12) := box5498_14_gram4_run0Rows.map Grid.ofRows
private theorem box5498_14_gram4_run0_eq : (box5498_14_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_14_gram4_run0 := by decide +kernel

private theorem box5498_14_gram4_run : box5498_14_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_14_gram4_run0 :=
  box5498_14_gram4_run0_eq

private def box5498_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram4_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram4_left : Option (Grid 12) := box5498_14_gram4_leftRows.map Grid.ofRows
private theorem box5498_14_gram4_left_eq : splitChild? row5498Orientation.signs box5498_14_gram4_run0 0 0 2 3 (87413832829098) false = box5498_14_gram4_left := by decide +kernel

private def box5498_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram4_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram4_right : Option (Grid 12) := box5498_14_gram4_rightRows.map Grid.ofRows
private theorem box5498_14_gram4_right_eq : splitChild? row5498Orientation.signs box5498_14_gram4_run0 0 0 2 3 (87413832829098) true = box5498_14_gram4_right := by decide +kernel

private def box5498_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram4_left.bind (run row5498Orientation.signs 4 0x3261613060322130))).map Grid.toRows)
private def box5498_14_gram5_run0 : Option (Grid 12) := box5498_14_gram5_run0Rows.map Grid.ofRows
private theorem box5498_14_gram5_run0_eq : (box5498_14_gram4_left.bind (run row5498Orientation.signs 4 0x3261613060322130)) = box5498_14_gram5_run0 := by decide +kernel

private theorem box5498_14_gram5_run : box5498_14_gram4_left.bind (run row5498Orientation.signs 4 0x3261613060322130) = box5498_14_gram5_run0 :=
  box5498_14_gram5_run0_eq

private def box5498_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram5_run0 0 0 2 8 (-186760539307032) false).map Grid.toRows)
private def box5498_14_gram5_left : Option (Grid 12) := box5498_14_gram5_leftRows.map Grid.ofRows
private theorem box5498_14_gram5_left_eq : splitChild? row5498Orientation.signs box5498_14_gram5_run0 0 0 2 8 (-186760539307032) false = box5498_14_gram5_left := by decide +kernel

private def box5498_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram5_run0 0 0 2 8 (-186760539307032) true).map Grid.toRows)
private def box5498_14_gram5_right : Option (Grid 12) := box5498_14_gram5_rightRows.map Grid.ofRows
private theorem box5498_14_gram5_right_eq : splitChild? row5498Orientation.signs box5498_14_gram5_run0 0 0 2 8 (-186760539307032) true = box5498_14_gram5_right := by decide +kernel

private def box5498_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram5_left.bind (run row5498Orientation.signs 8 0xb285b582b285b582b285536265828652))).map Grid.toRows)
private def box5498_14_gram6_run0 : Option (Grid 12) := box5498_14_gram6_run0Rows.map Grid.ofRows
private theorem box5498_14_gram6_run0_eq : (box5498_14_gram5_left.bind (run row5498Orientation.signs 8 0xb285b582b285b582b285536265828652)) = box5498_14_gram6_run0 := by decide +kernel

private theorem box5498_14_gram6_run : box5498_14_gram5_left.bind (run row5498Orientation.signs 8 0xb285b582b285b582b285536265828652) = box5498_14_gram6_run0 :=
  box5498_14_gram6_run0_eq

private def box5498_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram6_run0 0 0 3 8 (50403822783731) false).map Grid.toRows)
private def box5498_14_gram6_left : Option (Grid 12) := box5498_14_gram6_leftRows.map Grid.ofRows
private theorem box5498_14_gram6_left_eq : splitChild? row5498Orientation.signs box5498_14_gram6_run0 0 0 3 8 (50403822783731) false = box5498_14_gram6_left := by decide +kernel

private def box5498_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram6_run0 0 0 3 8 (50403822783731) true).map Grid.toRows)
private def box5498_14_gram6_right : Option (Grid 12) := box5498_14_gram6_rightRows.map Grid.ofRows
private theorem box5498_14_gram6_right_eq : splitChild? row5498Orientation.signs box5498_14_gram6_run0 0 0 3 8 (50403822783731) true = box5498_14_gram6_right := by decide +kernel

private def box5498_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram6_left.bind (run row5498Orientation.signs 8 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8b4973285748343815387817353828132))).map Grid.toRows)
private def box5498_14_gram7_run0 : Option (Grid 12) := box5498_14_gram7_run0Rows.map Grid.ofRows
private theorem box5498_14_gram7_run0_eq : (box5498_14_gram6_left.bind (run row5498Orientation.signs 8 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8b4973285748343815387817353828132)) = box5498_14_gram7_run0 := by decide +kernel

private def box5498_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram7_run0.bind (run row5498Orientation.signs 8 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8))).map Grid.toRows)
private def box5498_14_gram7_run8 : Option (Grid 12) := box5498_14_gram7_run8Rows.map Grid.ofRows
private theorem box5498_14_gram7_run8_eq : (box5498_14_gram7_run0.bind (run row5498Orientation.signs 8 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8)) = box5498_14_gram7_run8 := by decide +kernel

private def box5498_14_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram7_run8.bind (run row5498Orientation.signs 8 0x317271322130728532857582534272312130728532857583428371835342))).map Grid.toRows)
private def box5498_14_gram7_run16 : Option (Grid 12) := box5498_14_gram7_run16Rows.map Grid.ofRows
private theorem box5498_14_gram7_run16_eq : (box5498_14_gram7_run8.bind (run row5498Orientation.signs 8 0x317271322130728532857582534272312130728532857583428371835342)) = box5498_14_gram7_run16 := by decide +kernel

private def box5498_14_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram7_run16.bind (run row5498Orientation.signs 7 0x3172713221307285328575825342))).map Grid.toRows)
private def box5498_14_gram7_run24 : Option (Grid 12) := box5498_14_gram7_run24Rows.map Grid.ofRows
private theorem box5498_14_gram7_run24_eq : (box5498_14_gram7_run16.bind (run row5498Orientation.signs 7 0x3172713221307285328575825342)) = box5498_14_gram7_run24 := by decide +kernel

private theorem box5498_14_gram7_run : box5498_14_gram6_left.bind (run row5498Orientation.signs 31 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8b4973285748343815387817353828132) = box5498_14_gram7_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8b4973285748343815387817353828132 box5498_14_gram7_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8 box5498_14_gram7_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x317271322130728532857582534272312130728532857583428371835342 box5498_14_gram7_run16_eq (box5498_14_gram7_run24_eq)))

def box5498_14_gram7 : Tree 12 := .close 31 0x317271322130728532857582534272312130728532857583428371835342432142834321428343818132213042b8b4973285748343815387817353828132
private theorem box5498_14_gram7_checked : box5498_14_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram7_run (by decide +kernel)

private def box5498_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_14_gram8_run0 : Option (Grid 12) := box5498_14_gram8_run0Rows.map Grid.ofRows
private theorem box5498_14_gram8_run0_eq : (box5498_14_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_14_gram8_run0 := by decide +kernel

private theorem box5498_14_gram8_run : box5498_14_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_14_gram8_run0 :=
  box5498_14_gram8_run0_eq

def box5498_14_gram8 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_14_gram8_checked : box5498_14_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram8_run (by decide +kernel)

def box5498_14_gram6 : Tree 12 := .split 8 0xb285b582b285b582b285536265828652 3 8 (50403822783731) box5498_14_gram7 box5498_14_gram8
private theorem box5498_14_gram6_checked : box5498_14_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram6_run box5498_14_gram6_left_eq box5498_14_gram6_right_eq box5498_14_gram7_checked box5498_14_gram8_checked

private def box5498_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram5_right.bind (run row5498Orientation.signs 2 0x53626582))).map Grid.toRows)
private def box5498_14_gram9_run0 : Option (Grid 12) := box5498_14_gram9_run0Rows.map Grid.ofRows
private theorem box5498_14_gram9_run0_eq : (box5498_14_gram5_right.bind (run row5498Orientation.signs 2 0x53626582)) = box5498_14_gram9_run0 := by decide +kernel

private theorem box5498_14_gram9_run : box5498_14_gram5_right.bind (run row5498Orientation.signs 2 0x53626582) = box5498_14_gram9_run0 :=
  box5498_14_gram9_run0_eq

private def box5498_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram9_run0 0 0 3 8 (50403822783731) false).map Grid.toRows)
private def box5498_14_gram9_left : Option (Grid 12) := box5498_14_gram9_leftRows.map Grid.ofRows
private theorem box5498_14_gram9_left_eq : splitChild? row5498Orientation.signs box5498_14_gram9_run0 0 0 3 8 (50403822783731) false = box5498_14_gram9_left := by decide +kernel

private def box5498_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram9_run0 0 0 3 8 (50403822783731) true).map Grid.toRows)
private def box5498_14_gram9_right : Option (Grid 12) := box5498_14_gram9_rightRows.map Grid.ofRows
private theorem box5498_14_gram9_right_eq : splitChild? row5498Orientation.signs box5498_14_gram9_run0 0 0 3 8 (50403822783731) true = box5498_14_gram9_right := by decide +kernel

private def box5498_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram9_left.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132))).map Grid.toRows)
private def box5498_14_gram10_run0 : Option (Grid 12) := box5498_14_gram10_run0Rows.map Grid.ofRows
private theorem box5498_14_gram10_run0_eq : (box5498_14_gram9_left.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132)) = box5498_14_gram10_run0 := by decide +kernel

private def box5498_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram10_run0.bind (run row5498Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5498_14_gram10_run8 : Option (Grid 12) := box5498_14_gram10_run8Rows.map Grid.ofRows
private theorem box5498_14_gram10_run8_eq : (box5498_14_gram10_run0.bind (run row5498Orientation.signs 1 0x7132)) = box5498_14_gram10_run8 := by decide +kernel

private theorem box5498_14_gram10_run : box5498_14_gram9_left.bind (run row5498Orientation.signs 9 0x713272312130728532857583718353828132) = box5498_14_gram10_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x713272312130728532857583718353828132 box5498_14_gram10_run0_eq (box5498_14_gram10_run8_eq)

def box5498_14_gram10 : Tree 12 := .close 9 0x713272312130728532857583718353828132
private theorem box5498_14_gram10_checked : box5498_14_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram10_run (by decide +kernel)

private def box5498_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram9_right.bind (run row5498Orientation.signs 4 0x8532538732855382))).map Grid.toRows)
private def box5498_14_gram11_run0 : Option (Grid 12) := box5498_14_gram11_run0Rows.map Grid.ofRows
private theorem box5498_14_gram11_run0_eq : (box5498_14_gram9_right.bind (run row5498Orientation.signs 4 0x8532538732855382)) = box5498_14_gram11_run0 := by decide +kernel

private theorem box5498_14_gram11_run : box5498_14_gram9_right.bind (run row5498Orientation.signs 4 0x8532538732855382) = box5498_14_gram11_run0 :=
  box5498_14_gram11_run0_eq

def box5498_14_gram11 : Tree 12 := .close 4 0x8532538732855382
private theorem box5498_14_gram11_checked : box5498_14_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram11_run (by decide +kernel)

def box5498_14_gram9 : Tree 12 := .split 2 0x53626582 3 8 (50403822783731) box5498_14_gram10 box5498_14_gram11
private theorem box5498_14_gram9_checked : box5498_14_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram9_run box5498_14_gram9_left_eq box5498_14_gram9_right_eq box5498_14_gram10_checked box5498_14_gram11_checked

def box5498_14_gram5 : Tree 12 := .split 4 0x3261613060322130 2 8 (-186760539307032) box5498_14_gram6 box5498_14_gram9
private theorem box5498_14_gram5_checked : box5498_14_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram5_run box5498_14_gram5_left_eq box5498_14_gram5_right_eq box5498_14_gram6_checked box5498_14_gram9_checked

private def box5498_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram4_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210213032102130))).map Grid.toRows)
private def box5498_14_gram12_run0 : Option (Grid 12) := box5498_14_gram12_run0Rows.map Grid.ofRows
private theorem box5498_14_gram12_run0_eq : (box5498_14_gram4_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210213032102130)) = box5498_14_gram12_run0 := by decide +kernel

private def box5498_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram12_run0.bind (run row5498Orientation.signs 3 0x321060322130))).map Grid.toRows)
private def box5498_14_gram12_run8 : Option (Grid 12) := box5498_14_gram12_run8Rows.map Grid.ofRows
private theorem box5498_14_gram12_run8_eq : (box5498_14_gram12_run0.bind (run row5498Orientation.signs 3 0x321060322130)) = box5498_14_gram12_run8 := by decide +kernel

private theorem box5498_14_gram12_run : box5498_14_gram4_right.bind (run row5498Orientation.signs 11 0x32106032213032102130321021303210213032102130) = box5498_14_gram12_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x32106032213032102130321021303210213032102130 box5498_14_gram12_run0_eq (box5498_14_gram12_run8_eq)

private def box5498_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram12_run8 0 0 2 8 (-186760539307032) false).map Grid.toRows)
private def box5498_14_gram12_left : Option (Grid 12) := box5498_14_gram12_leftRows.map Grid.ofRows
private theorem box5498_14_gram12_left_eq : splitChild? row5498Orientation.signs box5498_14_gram12_run8 0 0 2 8 (-186760539307032) false = box5498_14_gram12_left := by decide +kernel

private def box5498_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram12_run8 0 0 2 8 (-186760539307032) true).map Grid.toRows)
private def box5498_14_gram12_right : Option (Grid 12) := box5498_14_gram12_rightRows.map Grid.ofRows
private theorem box5498_14_gram12_right_eq : splitChild? row5498Orientation.signs box5498_14_gram12_run8 0 0 2 8 (-186760539307032) true = box5498_14_gram12_right := by decide +kernel

private def box5498_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram12_left.bind (run row5498Orientation.signs 8 0xb162b285b582b285b582b28553626582816280628652))).map Grid.toRows)
private def box5498_14_gram13_run0 : Option (Grid 12) := box5498_14_gram13_run0Rows.map Grid.ofRows
private theorem box5498_14_gram13_run0_eq : (box5498_14_gram12_left.bind (run row5498Orientation.signs 8 0xb162b285b582b285b582b28553626582816280628652)) = box5498_14_gram13_run0 := by decide +kernel

private def box5498_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram13_run0.bind (run row5498Orientation.signs 3 0xb162b285b582))).map Grid.toRows)
private def box5498_14_gram13_run8 : Option (Grid 12) := box5498_14_gram13_run8Rows.map Grid.ofRows
private theorem box5498_14_gram13_run8_eq : (box5498_14_gram13_run0.bind (run row5498Orientation.signs 3 0xb162b285b582)) = box5498_14_gram13_run8 := by decide +kernel

private theorem box5498_14_gram13_run : box5498_14_gram12_left.bind (run row5498Orientation.signs 11 0xb162b285b582b285b582b28553626582816280628652) = box5498_14_gram13_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0xb162b285b582b285b582b28553626582816280628652 box5498_14_gram13_run0_eq (box5498_14_gram13_run8_eq)

private def box5498_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram13_run8 0 0 3 8 (50403822783731) false).map Grid.toRows)
private def box5498_14_gram13_left : Option (Grid 12) := box5498_14_gram13_leftRows.map Grid.ofRows
private theorem box5498_14_gram13_left_eq : splitChild? row5498Orientation.signs box5498_14_gram13_run8 0 0 3 8 (50403822783731) false = box5498_14_gram13_left := by decide +kernel

private def box5498_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram13_run8 0 0 3 8 (50403822783731) true).map Grid.toRows)
private def box5498_14_gram13_right : Option (Grid 12) := box5498_14_gram13_rightRows.map Grid.ofRows
private theorem box5498_14_gram13_right_eq : splitChild? row5498Orientation.signs box5498_14_gram13_run8 0 0 3 8 (50403822783731) true = box5498_14_gram13_right := by decide +kernel

private def box5498_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram13_left.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b4975087758386324381425172318630512053875087728575837483718351837083817380735382813280324381))).map Grid.toRows)
private def box5498_14_gram14_run0 : Option (Grid 12) := box5498_14_gram14_run0Rows.map Grid.ofRows
private theorem box5498_14_gram14_run0_eq : (box5498_14_gram13_left.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b4975087758386324381425172318630512053875087728575837483718351837083817380735382813280324381)) = box5498_14_gram14_run0 := by decide +kernel

private def box5498_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run0.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b49750877583863243814251723186305120538750877285758374837183))).map Grid.toRows)
private def box5498_14_gram14_run8 : Option (Grid 12) := box5498_14_gram14_run8Rows.map Grid.ofRows
private theorem box5498_14_gram14_run8_eq : (box5498_14_gram14_run0.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b49750877583863243814251723186305120538750877285758374837183)) = box5498_14_gram14_run8 := by decide +kernel

private def box5498_14_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run8.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b497508775838632438142517231))).map Grid.toRows)
private def box5498_14_gram14_run16 : Option (Grid 12) := box5498_14_gram14_run16Rows.map Grid.ofRows
private theorem box5498_14_gram14_run16_eq : (box5498_14_gram14_run8.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b497508775838632438142517231)) = box5498_14_gram14_run16 := by decide +kernel

private def box5498_14_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run16.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b4977483428343215120))).map Grid.toRows)
private def box5498_14_gram14_run24 : Option (Grid 12) := box5498_14_gram14_run24Rows.map Grid.ofRows
private theorem box5498_14_gram14_run24_eq : (box5498_14_gram14_run16.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b4977483428343215120)) = box5498_14_gram14_run24 := by decide +kernel

private def box5498_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run24.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142))).map Grid.toRows)
private def box5498_14_gram14_run32 : Option (Grid 12) := box5498_14_gram14_run32Rows.map Grid.ofRows
private theorem box5498_14_gram14_run32_eq : (box5498_14_gram14_run24.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142)) = box5498_14_gram14_run32 := by decide +kernel

private def box5498_14_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run32.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430))).map Grid.toRows)
private def box5498_14_gram14_run40 : Option (Grid 12) := box5498_14_gram14_run40Rows.map Grid.ofRows
private theorem box5498_14_gram14_run40_eq : (box5498_14_gram14_run32.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430)) = box5498_14_gram14_run40 := by decide +kernel

private def box5498_14_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run40.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143))).map Grid.toRows)
private def box5498_14_gram14_run48 : Option (Grid 12) := box5498_14_gram14_run48Rows.map Grid.ofRows
private theorem box5498_14_gram14_run48_eq : (box5498_14_gram14_run40.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143)) = box5498_14_gram14_run48 := by decide +kernel

private def box5498_14_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run48.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b8))).map Grid.toRows)
private def box5498_14_gram14_run56 : Option (Grid 12) := box5498_14_gram14_run56Rows.map Grid.ofRows
private theorem box5498_14_gram14_run56_eq : (box5498_14_gram14_run48.bind (run row5498Orientation.signs 8 0xb052b5425042b561b26142616451b2516521512064b8)) = box5498_14_gram14_run56 := by decide +kernel

private def box5498_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram14_run56.bind (run row5498Orientation.signs 3 0xb052b5425042))).map Grid.toRows)
private def box5498_14_gram14_run64 : Option (Grid 12) := box5498_14_gram14_run64Rows.map Grid.ofRows
private theorem box5498_14_gram14_run64_eq : (box5498_14_gram14_run56.bind (run row5498Orientation.signs 3 0xb052b5425042)) = box5498_14_gram14_run64 := by decide +kernel

private theorem box5498_14_gram14_run : box5498_14_gram13_left.bind (run row5498Orientation.signs 67 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b4975087758386324381425172318630512053875087728575837483718351837083817380735382813280324381) = box5498_14_gram14_run64 :=
  run_from_eq row5498Orientation.signs 8 59 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b4975087758386324381425172318630512053875087728575837483718351837083817380735382813280324381 box5498_14_gram14_run0_eq (run_from_eq row5498Orientation.signs 8 51 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b49750877583863243814251723186305120538750877285758374837183 box5498_14_gram14_run8_eq (run_from_eq row5498Orientation.signs 8 43 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b497508775838632438142517231 box5498_14_gram14_run16_eq (run_from_eq row5498Orientation.signs 8 35 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b4977483428343215120 box5498_14_gram14_run24_eq (run_from_eq row5498Orientation.signs 8 27 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142 box5498_14_gram14_run32_eq (run_from_eq row5498Orientation.signs 8 19 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430 box5498_14_gram14_run40_eq (run_from_eq row5498Orientation.signs 8 11 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143 box5498_14_gram14_run48_eq (run_from_eq row5498Orientation.signs 8 3 0xb052b5425042b561b26142616451b2516521512064b8 box5498_14_gram14_run56_eq (box5498_14_gram14_run64_eq))))))))

def box5498_14_gram14 : Tree 12 := .close 67 0xb052b5425042b561b26142616451b2516521512064b85087b465b18454834283b083b2638143754253425142b4516521642143216430423064b8b497b384b184748342835142643140314321b497748342834321512042b8b4975087758386324381425172318630512053875087728575837483718351837083817380735382813280324381
private theorem box5498_14_gram14_checked : box5498_14_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram14_run (by decide +kernel)

private theorem box5498_14_gram15_run : box5498_14_gram13_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram13_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram13_right

private def box5498_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram13_right 0 0 2 8 (-198044980524769) false).map Grid.toRows)
private def box5498_14_gram15_left : Option (Grid 12) := box5498_14_gram15_leftRows.map Grid.ofRows
private theorem box5498_14_gram15_left_eq : splitChild? row5498Orientation.signs box5498_14_gram13_right 0 0 2 8 (-198044980524769) false = box5498_14_gram15_left := by decide +kernel

private def box5498_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram13_right 0 0 2 8 (-198044980524769) true).map Grid.toRows)
private def box5498_14_gram15_right : Option (Grid 12) := box5498_14_gram15_rightRows.map Grid.ofRows
private theorem box5498_14_gram15_right_eq : splitChild? row5498Orientation.signs box5498_14_gram13_right 0 0 2 8 (-198044980524769) true = box5498_14_gram15_right := by decide +kernel

private def box5498_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram15_left.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8b285b5824381b2836582538286328132))).map Grid.toRows)
private def box5498_14_gram16_run0 : Option (Grid 12) := box5498_14_gram16_run0Rows.map Grid.ofRows
private theorem box5498_14_gram16_run0_eq : (box5498_14_gram15_left.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8b285b5824381b2836582538286328132)) = box5498_14_gram16_run0 := by decide +kernel

private def box5498_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram16_run0.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8))).map Grid.toRows)
private def box5498_14_gram16_run8 : Option (Grid 12) := box5498_14_gram16_run8Rows.map Grid.ofRows
private theorem box5498_14_gram16_run8_eq : (box5498_14_gram16_run0.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8)) = box5498_14_gram16_run8 := by decide +kernel

private def box5498_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram16_run8.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285))).map Grid.toRows)
private def box5498_14_gram16_run16 : Option (Grid 12) := box5498_14_gram16_run16Rows.map Grid.ofRows
private theorem box5498_14_gram16_run16_eq : (box5498_14_gram16_run8.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285)) = box5498_14_gram16_run16 := by decide +kernel

private def box5498_14_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram16_run16.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285))).map Grid.toRows)
private def box5498_14_gram16_run24 : Option (Grid 12) := box5498_14_gram16_run24Rows.map Grid.ofRows
private theorem box5498_14_gram16_run24_eq : (box5498_14_gram16_run16.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285)) = box5498_14_gram16_run24 := by decide +kernel

private def box5498_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram16_run24.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b5836453))).map Grid.toRows)
private def box5498_14_gram16_run32 : Option (Grid 12) := box5498_14_gram16_run32Rows.map Grid.ofRows
private theorem box5498_14_gram16_run32_eq : (box5498_14_gram16_run24.bind (run row5498Orientation.signs 8 0x54323241432143b842b85387b285b465b365b5836453)) = box5498_14_gram16_run32 := by decide +kernel

private def box5498_14_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram16_run32.bind (run row5498Orientation.signs 3 0x543232414321))).map Grid.toRows)
private def box5498_14_gram16_run40 : Option (Grid 12) := box5498_14_gram16_run40Rows.map Grid.ofRows
private theorem box5498_14_gram16_run40_eq : (box5498_14_gram16_run32.bind (run row5498Orientation.signs 3 0x543232414321)) = box5498_14_gram16_run40 := by decide +kernel

private theorem box5498_14_gram16_run : box5498_14_gram15_left.bind (run row5498Orientation.signs 43 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8b285b5824381b2836582538286328132) = box5498_14_gram16_run40 :=
  run_from_eq row5498Orientation.signs 8 35 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8b285b5824381b2836582538286328132 box5498_14_gram16_run0_eq (run_from_eq row5498Orientation.signs 8 27 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8 box5498_14_gram16_run8_eq (run_from_eq row5498Orientation.signs 8 19 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285 box5498_14_gram16_run16_eq (run_from_eq row5498Orientation.signs 8 11 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285 box5498_14_gram16_run24_eq (run_from_eq row5498Orientation.signs 8 3 0x54323241432143b842b85387b285b465b365b5836453 box5498_14_gram16_run32_eq (box5498_14_gram16_run40_eq)))))

def box5498_14_gram16 : Tree 12 := .close 43 0x54323241432143b842b85387b285b465b365b583645365326431432175b864b842b85387b285b365b583b453b582653275b85387b285b365b582653275b85387b285b58275b8b285b5824381b2836582538286328132
private theorem box5498_14_gram16_checked : box5498_14_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram16_run (by decide +kernel)

private def box5498_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram15_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_14_gram17_run0 : Option (Grid 12) := box5498_14_gram17_run0Rows.map Grid.ofRows
private theorem box5498_14_gram17_run0_eq : (box5498_14_gram15_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_14_gram17_run0 := by decide +kernel

private theorem box5498_14_gram17_run : box5498_14_gram15_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_14_gram17_run0 :=
  box5498_14_gram17_run0_eq

def box5498_14_gram17 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_14_gram17_checked : box5498_14_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram17_run (by decide +kernel)

def box5498_14_gram15 : Tree 12 := .split 0 0x0 2 8 (-198044980524769) box5498_14_gram16 box5498_14_gram17
private theorem box5498_14_gram15_checked : box5498_14_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram15_run box5498_14_gram15_left_eq box5498_14_gram15_right_eq box5498_14_gram16_checked box5498_14_gram17_checked

def box5498_14_gram13 : Tree 12 := .split 11 0xb162b285b582b285b582b28553626582816280628652 3 8 (50403822783731) box5498_14_gram14 box5498_14_gram15
private theorem box5498_14_gram13_checked : box5498_14_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram13_run box5498_14_gram13_left_eq box5498_14_gram13_right_eq box5498_14_gram14_checked box5498_14_gram15_checked

private def box5498_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_14_gram18_run0 : Option (Grid 12) := box5498_14_gram18_run0Rows.map Grid.ofRows
private theorem box5498_14_gram18_run0_eq : (box5498_14_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_14_gram18_run0 := by decide +kernel

private theorem box5498_14_gram18_run : box5498_14_gram12_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_14_gram18_run0 :=
  box5498_14_gram18_run0_eq

private def box5498_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram18_run0 0 0 3 8 (50403822783731) false).map Grid.toRows)
private def box5498_14_gram18_left : Option (Grid 12) := box5498_14_gram18_leftRows.map Grid.ofRows
private theorem box5498_14_gram18_left_eq : splitChild? row5498Orientation.signs box5498_14_gram18_run0 0 0 3 8 (50403822783731) false = box5498_14_gram18_left := by decide +kernel

private def box5498_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram18_run0 0 0 3 8 (50403822783731) true).map Grid.toRows)
private def box5498_14_gram18_right : Option (Grid 12) := box5498_14_gram18_rightRows.map Grid.ofRows
private theorem box5498_14_gram18_right_eq : splitChild? row5498Orientation.signs box5498_14_gram18_run0 0 0 3 8 (50403822783731) true = box5498_14_gram18_right := by decide +kernel

private def box5498_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032))).map Grid.toRows)
private def box5498_14_gram19_run0 : Option (Grid 12) := box5498_14_gram19_run0Rows.map Grid.ofRows
private theorem box5498_14_gram19_run0_eq : (box5498_14_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032)) = box5498_14_gram19_run0 := by decide +kernel

private theorem box5498_14_gram19_run : box5498_14_gram18_left.bind (run row5498Orientation.signs 3 0x832080738032) = box5498_14_gram19_run0 :=
  box5498_14_gram19_run0_eq

def box5498_14_gram19 : Tree 12 := .close 3 0x832080738032
private theorem box5498_14_gram19_checked : box5498_14_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram19_run (by decide +kernel)

private def box5498_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram18_right.bind (run row5498Orientation.signs 5 0x31203285538775835382))).map Grid.toRows)
private def box5498_14_gram20_run0 : Option (Grid 12) := box5498_14_gram20_run0Rows.map Grid.ofRows
private theorem box5498_14_gram20_run0_eq : (box5498_14_gram18_right.bind (run row5498Orientation.signs 5 0x31203285538775835382)) = box5498_14_gram20_run0 := by decide +kernel

private theorem box5498_14_gram20_run : box5498_14_gram18_right.bind (run row5498Orientation.signs 5 0x31203285538775835382) = box5498_14_gram20_run0 :=
  box5498_14_gram20_run0_eq

def box5498_14_gram20 : Tree 12 := .close 5 0x31203285538775835382
private theorem box5498_14_gram20_checked : box5498_14_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram20_run (by decide +kernel)

def box5498_14_gram18 : Tree 12 := .split 3 0x536265828062 3 8 (50403822783731) box5498_14_gram19 box5498_14_gram20
private theorem box5498_14_gram18_checked : box5498_14_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram18_run box5498_14_gram18_left_eq box5498_14_gram18_right_eq box5498_14_gram19_checked box5498_14_gram20_checked

def box5498_14_gram12 : Tree 12 := .split 11 0x32106032213032102130321021303210213032102130 2 8 (-186760539307032) box5498_14_gram13 box5498_14_gram18
private theorem box5498_14_gram12_checked : box5498_14_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram12_run box5498_14_gram12_left_eq box5498_14_gram12_right_eq box5498_14_gram13_checked box5498_14_gram18_checked

def box5498_14_gram4 : Tree 12 := .split 1 0x5387 2 3 (87413832829098) box5498_14_gram5 box5498_14_gram12
private theorem box5498_14_gram4_checked : box5498_14_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram4_run box5498_14_gram4_left_eq box5498_14_gram4_right_eq box5498_14_gram5_checked box5498_14_gram12_checked

private def box5498_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_14_gram21_run0 : Option (Grid 12) := box5498_14_gram21_run0Rows.map Grid.ofRows
private theorem box5498_14_gram21_run0_eq : (box5498_14_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_14_gram21_run0 := by decide +kernel

private theorem box5498_14_gram21_run : box5498_14_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_14_gram21_run0 :=
  box5498_14_gram21_run0_eq

private def box5498_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram21_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram21_left : Option (Grid 12) := box5498_14_gram21_leftRows.map Grid.ofRows
private theorem box5498_14_gram21_left_eq : splitChild? row5498Orientation.signs box5498_14_gram21_run0 0 0 2 3 (87413832829098) false = box5498_14_gram21_left := by decide +kernel

private def box5498_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram21_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram21_right : Option (Grid 12) := box5498_14_gram21_rightRows.map Grid.ofRows
private theorem box5498_14_gram21_right_eq : splitChild? row5498Orientation.signs box5498_14_gram21_run0 0 0 2 3 (87413832829098) true = box5498_14_gram21_right := by decide +kernel

private def box5498_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram21_left.bind (run row5498Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5498_14_gram22_run0 : Option (Grid 12) := box5498_14_gram22_run0Rows.map Grid.ofRows
private theorem box5498_14_gram22_run0_eq : (box5498_14_gram21_left.bind (run row5498Orientation.signs 2 0x32612130)) = box5498_14_gram22_run0 := by decide +kernel

private theorem box5498_14_gram22_run : box5498_14_gram21_left.bind (run row5498Orientation.signs 2 0x32612130) = box5498_14_gram22_run0 :=
  box5498_14_gram22_run0_eq

private def box5498_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram22_run0 0 0 2 8 (-186760539307032) false).map Grid.toRows)
private def box5498_14_gram22_left : Option (Grid 12) := box5498_14_gram22_leftRows.map Grid.ofRows
private theorem box5498_14_gram22_left_eq : splitChild? row5498Orientation.signs box5498_14_gram22_run0 0 0 2 8 (-186760539307032) false = box5498_14_gram22_left := by decide +kernel

private def box5498_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram22_run0 0 0 2 8 (-186760539307032) true).map Grid.toRows)
private def box5498_14_gram22_right : Option (Grid 12) := box5498_14_gram22_rightRows.map Grid.ofRows
private theorem box5498_14_gram22_right_eq : splitChild? row5498Orientation.signs box5498_14_gram22_run0 0 0 2 8 (-186760539307032) true = box5498_14_gram22_right := by decide +kernel

private def box5498_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram22_left.bind (run row5498Orientation.signs 4 0x5362658286528632))).map Grid.toRows)
private def box5498_14_gram23_run0 : Option (Grid 12) := box5498_14_gram23_run0Rows.map Grid.ofRows
private theorem box5498_14_gram23_run0_eq : (box5498_14_gram22_left.bind (run row5498Orientation.signs 4 0x5362658286528632)) = box5498_14_gram23_run0 := by decide +kernel

private theorem box5498_14_gram23_run : box5498_14_gram22_left.bind (run row5498Orientation.signs 4 0x5362658286528632) = box5498_14_gram23_run0 :=
  box5498_14_gram23_run0_eq

private def box5498_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram23_run0 0 0 3 8 (93654743833775) false).map Grid.toRows)
private def box5498_14_gram23_left : Option (Grid 12) := box5498_14_gram23_leftRows.map Grid.ofRows
private theorem box5498_14_gram23_left_eq : splitChild? row5498Orientation.signs box5498_14_gram23_run0 0 0 3 8 (93654743833775) false = box5498_14_gram23_left := by decide +kernel

private def box5498_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram23_run0 0 0 3 8 (93654743833775) true).map Grid.toRows)
private def box5498_14_gram23_right : Option (Grid 12) := box5498_14_gram23_rightRows.map Grid.ofRows
private theorem box5498_14_gram23_right_eq : splitChild? row5498Orientation.signs box5498_14_gram23_run0 0 0 3 8 (93654743833775) true = box5498_14_gram23_right := by decide +kernel

private def box5498_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram23_left.bind (run row5498Orientation.signs 3 0x328553875382))).map Grid.toRows)
private def box5498_14_gram24_run0 : Option (Grid 12) := box5498_14_gram24_run0Rows.map Grid.ofRows
private theorem box5498_14_gram24_run0_eq : (box5498_14_gram23_left.bind (run row5498Orientation.signs 3 0x328553875382)) = box5498_14_gram24_run0 := by decide +kernel

private theorem box5498_14_gram24_run : box5498_14_gram23_left.bind (run row5498Orientation.signs 3 0x328553875382) = box5498_14_gram24_run0 :=
  box5498_14_gram24_run0_eq

private def box5498_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram24_run0 0 0 2 3 (75480074686763) false).map Grid.toRows)
private def box5498_14_gram24_left : Option (Grid 12) := box5498_14_gram24_leftRows.map Grid.ofRows
private theorem box5498_14_gram24_left_eq : splitChild? row5498Orientation.signs box5498_14_gram24_run0 0 0 2 3 (75480074686763) false = box5498_14_gram24_left := by decide +kernel

private def box5498_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram24_run0 0 0 2 3 (75480074686763) true).map Grid.toRows)
private def box5498_14_gram24_right : Option (Grid 12) := box5498_14_gram24_rightRows.map Grid.ofRows
private theorem box5498_14_gram24_right_eq : splitChild? row5498Orientation.signs box5498_14_gram24_run0 0 0 2 3 (75480074686763) true = box5498_14_gram24_right := by decide +kernel

private def box5498_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram24_left.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_14_gram25_run0 : Option (Grid 12) := box5498_14_gram25_run0Rows.map Grid.ofRows
private theorem box5498_14_gram25_run0_eq : (box5498_14_gram24_left.bind (run row5498Orientation.signs 1 0x8532)) = box5498_14_gram25_run0 := by decide +kernel

private theorem box5498_14_gram25_run : box5498_14_gram24_left.bind (run row5498Orientation.signs 1 0x8532) = box5498_14_gram25_run0 :=
  box5498_14_gram25_run0_eq

def box5498_14_gram25 : Tree 12 := .close 1 0x8532
private theorem box5498_14_gram25_checked : box5498_14_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram25_run (by decide +kernel)

private def box5498_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram24_right.bind (run row5498Orientation.signs 8 0x85325387756050626532658286326032))).map Grid.toRows)
private def box5498_14_gram26_run0 : Option (Grid 12) := box5498_14_gram26_run0Rows.map Grid.ofRows
private theorem box5498_14_gram26_run0_eq : (box5498_14_gram24_right.bind (run row5498Orientation.signs 8 0x85325387756050626532658286326032)) = box5498_14_gram26_run0 := by decide +kernel

private theorem box5498_14_gram26_run : box5498_14_gram24_right.bind (run row5498Orientation.signs 8 0x85325387756050626532658286326032) = box5498_14_gram26_run0 :=
  box5498_14_gram26_run0_eq

def box5498_14_gram26 : Tree 12 := .close 8 0x85325387756050626532658286326032
private theorem box5498_14_gram26_checked : box5498_14_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram26_run (by decide +kernel)

def box5498_14_gram24 : Tree 12 := .split 3 0x328553875382 2 3 (75480074686763) box5498_14_gram25 box5498_14_gram26
private theorem box5498_14_gram24_checked : box5498_14_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram24_run box5498_14_gram24_left_eq box5498_14_gram24_right_eq box5498_14_gram25_checked box5498_14_gram26_checked

private def box5498_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram23_right.bind (run row5498Orientation.signs 6 0x538775b8b582b28365828632))).map Grid.toRows)
private def box5498_14_gram27_run0 : Option (Grid 12) := box5498_14_gram27_run0Rows.map Grid.ofRows
private theorem box5498_14_gram27_run0_eq : (box5498_14_gram23_right.bind (run row5498Orientation.signs 6 0x538775b8b582b28365828632)) = box5498_14_gram27_run0 := by decide +kernel

private theorem box5498_14_gram27_run : box5498_14_gram23_right.bind (run row5498Orientation.signs 6 0x538775b8b582b28365828632) = box5498_14_gram27_run0 :=
  box5498_14_gram27_run0_eq

private def box5498_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram27_run0 0 0 2 3 (72208355570816) false).map Grid.toRows)
private def box5498_14_gram27_left : Option (Grid 12) := box5498_14_gram27_leftRows.map Grid.ofRows
private theorem box5498_14_gram27_left_eq : splitChild? row5498Orientation.signs box5498_14_gram27_run0 0 0 2 3 (72208355570816) false = box5498_14_gram27_left := by decide +kernel

private def box5498_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram27_run0 0 0 2 3 (72208355570816) true).map Grid.toRows)
private def box5498_14_gram27_right : Option (Grid 12) := box5498_14_gram27_rightRows.map Grid.ofRows
private theorem box5498_14_gram27_right_eq : splitChild? row5498Orientation.signs box5498_14_gram27_run0 0 0 2 3 (72208355570816) true = box5498_14_gram27_right := by decide +kernel

private def box5498_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram27_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_14_gram28_run0 : Option (Grid 12) := box5498_14_gram28_run0Rows.map Grid.ofRows
private theorem box5498_14_gram28_run0_eq : (box5498_14_gram27_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_14_gram28_run0 := by decide +kernel

private theorem box5498_14_gram28_run : box5498_14_gram27_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_14_gram28_run0 :=
  box5498_14_gram28_run0_eq

def box5498_14_gram28 : Tree 12 := .close 2 0x32102163
private theorem box5498_14_gram28_checked : box5498_14_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram28_run (by decide +kernel)

private def box5498_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram27_right.bind (run row5498Orientation.signs 8 0x6052503253205387506353625062653275b053205063b5825362b06250626532b283536265326032))).map Grid.toRows)
private def box5498_14_gram29_run0 : Option (Grid 12) := box5498_14_gram29_run0Rows.map Grid.ofRows
private theorem box5498_14_gram29_run0_eq : (box5498_14_gram27_right.bind (run row5498Orientation.signs 8 0x6052503253205387506353625062653275b053205063b5825362b06250626532b283536265326032)) = box5498_14_gram29_run0 := by decide +kernel

private def box5498_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram29_run0.bind (run row5498Orientation.signs 8 0x6052503253205387506353625062653275b053205063b582))).map Grid.toRows)
private def box5498_14_gram29_run8 : Option (Grid 12) := box5498_14_gram29_run8Rows.map Grid.ofRows
private theorem box5498_14_gram29_run8_eq : (box5498_14_gram29_run0.bind (run row5498Orientation.signs 8 0x6052503253205387506353625062653275b053205063b582)) = box5498_14_gram29_run8 := by decide +kernel

private def box5498_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram29_run8.bind (run row5498Orientation.signs 4 0x6052503253205387))).map Grid.toRows)
private def box5498_14_gram29_run16 : Option (Grid 12) := box5498_14_gram29_run16Rows.map Grid.ofRows
private theorem box5498_14_gram29_run16_eq : (box5498_14_gram29_run8.bind (run row5498Orientation.signs 4 0x6052503253205387)) = box5498_14_gram29_run16 := by decide +kernel

private theorem box5498_14_gram29_run : box5498_14_gram27_right.bind (run row5498Orientation.signs 20 0x6052503253205387506353625062653275b053205063b5825362b06250626532b283536265326032) = box5498_14_gram29_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x6052503253205387506353625062653275b053205063b5825362b06250626532b283536265326032 box5498_14_gram29_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x6052503253205387506353625062653275b053205063b582 box5498_14_gram29_run8_eq (box5498_14_gram29_run16_eq))

def box5498_14_gram29 : Tree 12 := .close 20 0x6052503253205387506353625062653275b053205063b5825362b06250626532b283536265326032
private theorem box5498_14_gram29_checked : box5498_14_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram29_run (by decide +kernel)

def box5498_14_gram27 : Tree 12 := .split 6 0x538775b8b582b28365828632 2 3 (72208355570816) box5498_14_gram28 box5498_14_gram29
private theorem box5498_14_gram27_checked : box5498_14_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram27_run box5498_14_gram27_left_eq box5498_14_gram27_right_eq box5498_14_gram28_checked box5498_14_gram29_checked

def box5498_14_gram23 : Tree 12 := .split 4 0x5362658286528632 3 8 (93654743833775) box5498_14_gram24 box5498_14_gram27
private theorem box5498_14_gram23_checked : box5498_14_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram23_run box5498_14_gram23_left_eq box5498_14_gram23_right_eq box5498_14_gram24_checked box5498_14_gram27_checked

private def box5498_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram22_right.bind (run row5498Orientation.signs 3 0x536265828632))).map Grid.toRows)
private def box5498_14_gram30_run0 : Option (Grid 12) := box5498_14_gram30_run0Rows.map Grid.ofRows
private theorem box5498_14_gram30_run0_eq : (box5498_14_gram22_right.bind (run row5498Orientation.signs 3 0x536265828632)) = box5498_14_gram30_run0 := by decide +kernel

private theorem box5498_14_gram30_run : box5498_14_gram22_right.bind (run row5498Orientation.signs 3 0x536265828632) = box5498_14_gram30_run0 :=
  box5498_14_gram30_run0_eq

private def box5498_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram30_run0 0 0 3 8 (93654743833775) false).map Grid.toRows)
private def box5498_14_gram30_left : Option (Grid 12) := box5498_14_gram30_leftRows.map Grid.ofRows
private theorem box5498_14_gram30_left_eq : splitChild? row5498Orientation.signs box5498_14_gram30_run0 0 0 3 8 (93654743833775) false = box5498_14_gram30_left := by decide +kernel

private def box5498_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram30_run0 0 0 3 8 (93654743833775) true).map Grid.toRows)
private def box5498_14_gram30_right : Option (Grid 12) := box5498_14_gram30_rightRows.map Grid.ofRows
private theorem box5498_14_gram30_right_eq : splitChild? row5498Orientation.signs box5498_14_gram30_run0 0 0 3 8 (93654743833775) true = box5498_14_gram30_right := by decide +kernel

private def box5498_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram30_left.bind (run row5498Orientation.signs 3 0x853232855382))).map Grid.toRows)
private def box5498_14_gram31_run0 : Option (Grid 12) := box5498_14_gram31_run0Rows.map Grid.ofRows
private theorem box5498_14_gram31_run0_eq : (box5498_14_gram30_left.bind (run row5498Orientation.signs 3 0x853232855382)) = box5498_14_gram31_run0 := by decide +kernel

private theorem box5498_14_gram31_run : box5498_14_gram30_left.bind (run row5498Orientation.signs 3 0x853232855382) = box5498_14_gram31_run0 :=
  box5498_14_gram31_run0_eq

def box5498_14_gram31 : Tree 12 := .close 3 0x853232855382
private theorem box5498_14_gram31_checked : box5498_14_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram31_run (by decide +kernel)

private def box5498_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram30_right.bind (run row5498Orientation.signs 4 0x5362538765828632))).map Grid.toRows)
private def box5498_14_gram32_run0 : Option (Grid 12) := box5498_14_gram32_run0Rows.map Grid.ofRows
private theorem box5498_14_gram32_run0_eq : (box5498_14_gram30_right.bind (run row5498Orientation.signs 4 0x5362538765828632)) = box5498_14_gram32_run0 := by decide +kernel

private theorem box5498_14_gram32_run : box5498_14_gram30_right.bind (run row5498Orientation.signs 4 0x5362538765828632) = box5498_14_gram32_run0 :=
  box5498_14_gram32_run0_eq

private def box5498_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram32_run0 0 0 2 3 (72208355570816) false).map Grid.toRows)
private def box5498_14_gram32_left : Option (Grid 12) := box5498_14_gram32_leftRows.map Grid.ofRows
private theorem box5498_14_gram32_left_eq : splitChild? row5498Orientation.signs box5498_14_gram32_run0 0 0 2 3 (72208355570816) false = box5498_14_gram32_left := by decide +kernel

private def box5498_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram32_run0 0 0 2 3 (72208355570816) true).map Grid.toRows)
private def box5498_14_gram32_right : Option (Grid 12) := box5498_14_gram32_rightRows.map Grid.ofRows
private theorem box5498_14_gram32_right_eq : splitChild? row5498Orientation.signs box5498_14_gram32_run0 0 0 2 3 (72208355570816) true = box5498_14_gram32_right := by decide +kernel

private def box5498_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram32_left.bind (run row5498Orientation.signs 2 0x82535382))).map Grid.toRows)
private def box5498_14_gram33_run0 : Option (Grid 12) := box5498_14_gram33_run0Rows.map Grid.ofRows
private theorem box5498_14_gram33_run0_eq : (box5498_14_gram32_left.bind (run row5498Orientation.signs 2 0x82535382)) = box5498_14_gram33_run0 := by decide +kernel

private theorem box5498_14_gram33_run : box5498_14_gram32_left.bind (run row5498Orientation.signs 2 0x82535382) = box5498_14_gram33_run0 :=
  box5498_14_gram33_run0_eq

def box5498_14_gram33 : Tree 12 := .close 2 0x82535382
private theorem box5498_14_gram33_checked : box5498_14_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram33_run (by decide +kernel)

private def box5498_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram32_right.bind (run row5498Orientation.signs 2 0x85325382))).map Grid.toRows)
private def box5498_14_gram34_run0 : Option (Grid 12) := box5498_14_gram34_run0Rows.map Grid.ofRows
private theorem box5498_14_gram34_run0_eq : (box5498_14_gram32_right.bind (run row5498Orientation.signs 2 0x85325382)) = box5498_14_gram34_run0 := by decide +kernel

private theorem box5498_14_gram34_run : box5498_14_gram32_right.bind (run row5498Orientation.signs 2 0x85325382) = box5498_14_gram34_run0 :=
  box5498_14_gram34_run0_eq

def box5498_14_gram34 : Tree 12 := .close 2 0x85325382
private theorem box5498_14_gram34_checked : box5498_14_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram34_run (by decide +kernel)

def box5498_14_gram32 : Tree 12 := .split 4 0x5362538765828632 2 3 (72208355570816) box5498_14_gram33 box5498_14_gram34
private theorem box5498_14_gram32_checked : box5498_14_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram32_run box5498_14_gram32_left_eq box5498_14_gram32_right_eq box5498_14_gram33_checked box5498_14_gram34_checked

def box5498_14_gram30 : Tree 12 := .split 3 0x536265828632 3 8 (93654743833775) box5498_14_gram31 box5498_14_gram32
private theorem box5498_14_gram30_checked : box5498_14_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram30_run box5498_14_gram30_left_eq box5498_14_gram30_right_eq box5498_14_gram31_checked box5498_14_gram32_checked

def box5498_14_gram22 : Tree 12 := .split 2 0x32612130 2 8 (-186760539307032) box5498_14_gram23 box5498_14_gram30
private theorem box5498_14_gram22_checked : box5498_14_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram22_run box5498_14_gram22_left_eq box5498_14_gram22_right_eq box5498_14_gram23_checked box5498_14_gram30_checked

private def box5498_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram21_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130))).map Grid.toRows)
private def box5498_14_gram35_run0 : Option (Grid 12) := box5498_14_gram35_run0Rows.map Grid.ofRows
private theorem box5498_14_gram35_run0_eq : (box5498_14_gram21_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130)) = box5498_14_gram35_run0 := by decide +kernel

private def box5498_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram35_run0.bind (run row5498Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5498_14_gram35_run8 : Option (Grid 12) := box5498_14_gram35_run8Rows.map Grid.ofRows
private theorem box5498_14_gram35_run8_eq : (box5498_14_gram35_run0.bind (run row5498Orientation.signs 1 0x6032)) = box5498_14_gram35_run8 := by decide +kernel

private theorem box5498_14_gram35_run : box5498_14_gram21_right.bind (run row5498Orientation.signs 9 0x603232102130321021303210213032102130) = box5498_14_gram35_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x603232102130321021303210213032102130 box5498_14_gram35_run0_eq (box5498_14_gram35_run8_eq)

private def box5498_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram35_run8 0 0 2 8 (-186760539307032) false).map Grid.toRows)
private def box5498_14_gram35_left : Option (Grid 12) := box5498_14_gram35_leftRows.map Grid.ofRows
private theorem box5498_14_gram35_left_eq : splitChild? row5498Orientation.signs box5498_14_gram35_run8 0 0 2 8 (-186760539307032) false = box5498_14_gram35_left := by decide +kernel

private def box5498_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram35_run8 0 0 2 8 (-186760539307032) true).map Grid.toRows)
private def box5498_14_gram35_right : Option (Grid 12) := box5498_14_gram35_rightRows.map Grid.ofRows
private theorem box5498_14_gram35_right_eq : splitChild? row5498Orientation.signs box5498_14_gram35_run8 0 0 2 8 (-186760539307032) true = box5498_14_gram35_right := by decide +kernel

private def box5498_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram35_left.bind (run row5498Orientation.signs 8 0x75b8b58253624285b2836582816286528632))).map Grid.toRows)
private def box5498_14_gram36_run0 : Option (Grid 12) := box5498_14_gram36_run0Rows.map Grid.ofRows
private theorem box5498_14_gram36_run0_eq : (box5498_14_gram35_left.bind (run row5498Orientation.signs 8 0x75b8b58253624285b2836582816286528632)) = box5498_14_gram36_run0 := by decide +kernel

private def box5498_14_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram36_run0.bind (run row5498Orientation.signs 1 0x75b8))).map Grid.toRows)
private def box5498_14_gram36_run8 : Option (Grid 12) := box5498_14_gram36_run8Rows.map Grid.ofRows
private theorem box5498_14_gram36_run8_eq : (box5498_14_gram36_run0.bind (run row5498Orientation.signs 1 0x75b8)) = box5498_14_gram36_run8 := by decide +kernel

private theorem box5498_14_gram36_run : box5498_14_gram35_left.bind (run row5498Orientation.signs 9 0x75b8b58253624285b2836582816286528632) = box5498_14_gram36_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x75b8b58253624285b2836582816286528632 box5498_14_gram36_run0_eq (box5498_14_gram36_run8_eq)

private def box5498_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram36_run8 0 0 3 8 (93654743833775) false).map Grid.toRows)
private def box5498_14_gram36_left : Option (Grid 12) := box5498_14_gram36_leftRows.map Grid.ofRows
private theorem box5498_14_gram36_left_eq : splitChild? row5498Orientation.signs box5498_14_gram36_run8 0 0 3 8 (93654743833775) false = box5498_14_gram36_left := by decide +kernel

private def box5498_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram36_run8 0 0 3 8 (93654743833775) true).map Grid.toRows)
private def box5498_14_gram36_right : Option (Grid 12) := box5498_14_gram36_rightRows.map Grid.ofRows
private theorem box5498_14_gram36_right_eq : splitChild? row5498Orientation.signs box5498_14_gram36_run8 0 0 3 8 (93654743833775) true = box5498_14_gram36_right := by decide +kernel

private def box5498_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram36_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_14_gram37_run0 : Option (Grid 12) := box5498_14_gram37_run0Rows.map Grid.ofRows
private theorem box5498_14_gram37_run0_eq : (box5498_14_gram36_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_14_gram37_run0 := by decide +kernel

private theorem box5498_14_gram37_run : box5498_14_gram36_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_14_gram37_run0 :=
  box5498_14_gram37_run0_eq

private def box5498_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram37_run0 0 0 2 8 (-198044980524769) false).map Grid.toRows)
private def box5498_14_gram37_left : Option (Grid 12) := box5498_14_gram37_leftRows.map Grid.ofRows
private theorem box5498_14_gram37_left_eq : splitChild? row5498Orientation.signs box5498_14_gram37_run0 0 0 2 8 (-198044980524769) false = box5498_14_gram37_left := by decide +kernel

private def box5498_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram37_run0 0 0 2 8 (-198044980524769) true).map Grid.toRows)
private def box5498_14_gram37_right : Option (Grid 12) := box5498_14_gram37_rightRows.map Grid.ofRows
private theorem box5498_14_gram37_right_eq : splitChild? row5498Orientation.signs box5498_14_gram37_run0 0 0 2 8 (-198044980524769) true = box5498_14_gram37_right := by decide +kernel

private def box5498_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram37_left.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b85387b453b5825362438175b84285b365b283b5826582816286528632))).map Grid.toRows)
private def box5498_14_gram38_run0 : Option (Grid 12) := box5498_14_gram38_run0Rows.map Grid.ofRows
private theorem box5498_14_gram38_run0_eq : (box5498_14_gram37_left.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b85387b453b5825362438175b84285b365b283b5826582816286528632)) = box5498_14_gram38_run0 := by decide +kernel

private def box5498_14_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram38_run0.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b85387b453b5825362438175b8))).map Grid.toRows)
private def box5498_14_gram38_run8 : Option (Grid 12) := box5498_14_gram38_run8Rows.map Grid.ofRows
private theorem box5498_14_gram38_run8_eq : (box5498_14_gram38_run0.bind (run row5498Orientation.signs 8 0x642164b842b8b453645342536431432142b85387b453b5825362438175b8)) = box5498_14_gram38_run8 := by decide +kernel

private def box5498_14_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram38_run8.bind (run row5498Orientation.signs 7 0x642164b842b8b453645342536431))).map Grid.toRows)
private def box5498_14_gram38_run16 : Option (Grid 12) := box5498_14_gram38_run16Rows.map Grid.ofRows
private theorem box5498_14_gram38_run16_eq : (box5498_14_gram38_run8.bind (run row5498Orientation.signs 7 0x642164b842b8b453645342536431)) = box5498_14_gram38_run16 := by decide +kernel

private theorem box5498_14_gram38_run : box5498_14_gram37_left.bind (run row5498Orientation.signs 23 0x642164b842b8b453645342536431432142b85387b453b5825362438175b84285b365b283b5826582816286528632) = box5498_14_gram38_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x642164b842b8b453645342536431432142b85387b453b5825362438175b84285b365b283b5826582816286528632 box5498_14_gram38_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x642164b842b8b453645342536431432142b85387b453b5825362438175b8 box5498_14_gram38_run8_eq (box5498_14_gram38_run16_eq))

def box5498_14_gram38 : Tree 12 := .close 23 0x642164b842b8b453645342536431432142b85387b453b5825362438175b84285b365b283b5826582816286528632
private theorem box5498_14_gram38_checked : box5498_14_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram38_run (by decide +kernel)

private def box5498_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram37_right.bind (run row5498Orientation.signs 8 0x321021b6b285b184b5747483b453432142b85387b365b4536532438175b8b365b5826582538286328132))).map Grid.toRows)
private def box5498_14_gram39_run0 : Option (Grid 12) := box5498_14_gram39_run0Rows.map Grid.ofRows
private theorem box5498_14_gram39_run0_eq : (box5498_14_gram37_right.bind (run row5498Orientation.signs 8 0x321021b6b285b184b5747483b453432142b85387b365b4536532438175b8b365b5826582538286328132)) = box5498_14_gram39_run0 := by decide +kernel

private def box5498_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram39_run0.bind (run row5498Orientation.signs 8 0x321021b6b285b184b5747483b453432142b85387b365b4536532))).map Grid.toRows)
private def box5498_14_gram39_run8 : Option (Grid 12) := box5498_14_gram39_run8Rows.map Grid.ofRows
private theorem box5498_14_gram39_run8_eq : (box5498_14_gram39_run0.bind (run row5498Orientation.signs 8 0x321021b6b285b184b5747483b453432142b85387b365b4536532)) = box5498_14_gram39_run8 := by decide +kernel

private def box5498_14_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram39_run8.bind (run row5498Orientation.signs 5 0x321021b6b285b184b574))).map Grid.toRows)
private def box5498_14_gram39_run16 : Option (Grid 12) := box5498_14_gram39_run16Rows.map Grid.ofRows
private theorem box5498_14_gram39_run16_eq : (box5498_14_gram39_run8.bind (run row5498Orientation.signs 5 0x321021b6b285b184b574)) = box5498_14_gram39_run16 := by decide +kernel

private theorem box5498_14_gram39_run : box5498_14_gram37_right.bind (run row5498Orientation.signs 21 0x321021b6b285b184b5747483b453432142b85387b365b4536532438175b8b365b5826582538286328132) = box5498_14_gram39_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x321021b6b285b184b5747483b453432142b85387b365b4536532438175b8b365b5826582538286328132 box5498_14_gram39_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x321021b6b285b184b5747483b453432142b85387b365b4536532 box5498_14_gram39_run8_eq (box5498_14_gram39_run16_eq))

def box5498_14_gram39 : Tree 12 := .close 21 0x321021b6b285b184b5747483b453432142b85387b365b4536532438175b8b365b5826582538286328132
private theorem box5498_14_gram39_checked : box5498_14_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram39_run (by decide +kernel)

def box5498_14_gram37 : Tree 12 := .split 1 0x5387 2 8 (-198044980524769) box5498_14_gram38 box5498_14_gram39
private theorem box5498_14_gram37_checked : box5498_14_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram37_run box5498_14_gram37_left_eq box5498_14_gram37_right_eq box5498_14_gram38_checked box5498_14_gram39_checked

private def box5498_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram36_right.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362b162b0625062514242b8b28365828632))).map Grid.toRows)
private def box5498_14_gram40_run0 : Option (Grid 12) := box5498_14_gram40_run0Rows.map Grid.ofRows
private theorem box5498_14_gram40_run0_eq : (box5498_14_gram36_right.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362b162b0625062514242b8b28365828632)) = box5498_14_gram40_run0 := by decide +kernel

private def box5498_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram40_run0.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362))).map Grid.toRows)
private def box5498_14_gram40_run8 : Option (Grid 12) := box5498_14_gram40_run8Rows.map Grid.ofRows
private theorem box5498_14_gram40_run8_eq : (box5498_14_gram40_run0.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362)) = box5498_14_gram40_run8 := by decide +kernel

private def box5498_14_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram40_run8.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063))).map Grid.toRows)
private def box5498_14_gram40_run16 : Option (Grid 12) := box5498_14_gram40_run16Rows.map Grid.ofRows
private theorem box5498_14_gram40_run16_eq : (box5498_14_gram40_run8.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063)) = box5498_14_gram40_run16 := by decide +kernel

private def box5498_14_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram40_run16.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532))).map Grid.toRows)
private def box5498_14_gram40_run24 : Option (Grid 12) := box5498_14_gram40_run24Rows.map Grid.ofRows
private theorem box5498_14_gram40_run24_eq : (box5498_14_gram40_run16.bind (run row5498Orientation.signs 8 0xb184b45381525142513243514251532051205387b3655063506251426532)) = box5498_14_gram40_run24 := by decide +kernel

private def box5498_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram40_run24.bind (run row5498Orientation.signs 7 0xb184b45381525142513243514251))).map Grid.toRows)
private def box5498_14_gram40_run32 : Option (Grid 12) := box5498_14_gram40_run32Rows.map Grid.ofRows
private theorem box5498_14_gram40_run32_eq : (box5498_14_gram40_run24.bind (run row5498Orientation.signs 7 0xb184b45381525142513243514251)) = box5498_14_gram40_run32 := by decide +kernel

private theorem box5498_14_gram40_run : box5498_14_gram36_right.bind (run row5498Orientation.signs 39 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362b162b0625062514242b8b28365828632) = box5498_14_gram40_run32 :=
  run_from_eq row5498Orientation.signs 8 31 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362b162b0625062514242b8b28365828632 box5498_14_gram40_run0_eq (run_from_eq row5498Orientation.signs 8 23 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362 box5498_14_gram40_run8_eq (run_from_eq row5498Orientation.signs 8 15 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063 box5498_14_gram40_run16_eq (run_from_eq row5498Orientation.signs 8 7 0xb184b45381525142513243514251532051205387b3655063506251426532 box5498_14_gram40_run24_eq (box5498_14_gram40_run32_eq))))

def box5498_14_gram40 : Tree 12 := .close 39 0xb184b45381525142513243514251532051205387b3655063506251426532425175b05320512042b8b495b5835063536250626532538775b0b582b3625362b162b0625062514242b8b28365828632
private theorem box5498_14_gram40_checked : box5498_14_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram40_run (by decide +kernel)

def box5498_14_gram36 : Tree 12 := .split 9 0x75b8b58253624285b2836582816286528632 3 8 (93654743833775) box5498_14_gram37 box5498_14_gram40
private theorem box5498_14_gram36_checked : box5498_14_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram36_run box5498_14_gram36_left_eq box5498_14_gram36_right_eq box5498_14_gram37_checked box5498_14_gram40_checked

private def box5498_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram35_right.bind (run row5498Orientation.signs 4 0x5362658281628632))).map Grid.toRows)
private def box5498_14_gram41_run0 : Option (Grid 12) := box5498_14_gram41_run0Rows.map Grid.ofRows
private theorem box5498_14_gram41_run0_eq : (box5498_14_gram35_right.bind (run row5498Orientation.signs 4 0x5362658281628632)) = box5498_14_gram41_run0 := by decide +kernel

private theorem box5498_14_gram41_run : box5498_14_gram35_right.bind (run row5498Orientation.signs 4 0x5362658281628632) = box5498_14_gram41_run0 :=
  box5498_14_gram41_run0_eq

private def box5498_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram41_run0 0 0 3 8 (93654743833775) false).map Grid.toRows)
private def box5498_14_gram41_left : Option (Grid 12) := box5498_14_gram41_leftRows.map Grid.ofRows
private theorem box5498_14_gram41_left_eq : splitChild? row5498Orientation.signs box5498_14_gram41_run0 0 0 3 8 (93654743833775) false = box5498_14_gram41_left := by decide +kernel

private def box5498_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram41_run0 0 0 3 8 (93654743833775) true).map Grid.toRows)
private def box5498_14_gram41_right : Option (Grid 12) := box5498_14_gram41_rightRows.map Grid.ofRows
private theorem box5498_14_gram41_right_eq : splitChild? row5498Orientation.signs box5498_14_gram41_run0 0 0 3 8 (93654743833775) true = box5498_14_gram41_right := by decide +kernel

private def box5498_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram41_left.bind (run row5498Orientation.signs 7 0x8532538775437483438153828132))).map Grid.toRows)
private def box5498_14_gram42_run0 : Option (Grid 12) := box5498_14_gram42_run0Rows.map Grid.ofRows
private theorem box5498_14_gram42_run0_eq : (box5498_14_gram41_left.bind (run row5498Orientation.signs 7 0x8532538775437483438153828132)) = box5498_14_gram42_run0 := by decide +kernel

private theorem box5498_14_gram42_run : box5498_14_gram41_left.bind (run row5498Orientation.signs 7 0x8532538775437483438153828132) = box5498_14_gram42_run0 :=
  box5498_14_gram42_run0_eq

def box5498_14_gram42 : Tree 12 := .close 7 0x8532538775437483438153828132
private theorem box5498_14_gram42_checked : box5498_14_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram42_run (by decide +kernel)

private def box5498_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram41_right.bind (run row5498Orientation.signs 1 0xb283))).map Grid.toRows)
private def box5498_14_gram43_run0 : Option (Grid 12) := box5498_14_gram43_run0Rows.map Grid.ofRows
private theorem box5498_14_gram43_run0_eq : (box5498_14_gram41_right.bind (run row5498Orientation.signs 1 0xb283)) = box5498_14_gram43_run0 := by decide +kernel

private theorem box5498_14_gram43_run : box5498_14_gram41_right.bind (run row5498Orientation.signs 1 0xb283) = box5498_14_gram43_run0 :=
  box5498_14_gram43_run0_eq

private def box5498_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram43_run0 0 0 2 8 (-175476098089295) false).map Grid.toRows)
private def box5498_14_gram43_left : Option (Grid 12) := box5498_14_gram43_leftRows.map Grid.ofRows
private theorem box5498_14_gram43_left_eq : splitChild? row5498Orientation.signs box5498_14_gram43_run0 0 0 2 8 (-175476098089295) false = box5498_14_gram43_left := by decide +kernel

private def box5498_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram43_run0 0 0 2 8 (-175476098089295) true).map Grid.toRows)
private def box5498_14_gram43_right : Option (Grid 12) := box5498_14_gram43_rightRows.map Grid.ofRows
private theorem box5498_14_gram43_right_eq : splitChild? row5498Orientation.signs box5498_14_gram43_run0 0 0 2 8 (-175476098089295) true = box5498_14_gram43_right := by decide +kernel

private def box5498_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram43_left.bind (run row5498Orientation.signs 8 0x5432432142b84283b45343215387438175b842b84285b283b58281628652))).map Grid.toRows)
private def box5498_14_gram44_run0 : Option (Grid 12) := box5498_14_gram44_run0Rows.map Grid.ofRows
private theorem box5498_14_gram44_run0_eq : (box5498_14_gram43_left.bind (run row5498Orientation.signs 8 0x5432432142b84283b45343215387438175b842b84285b283b58281628652)) = box5498_14_gram44_run0 := by decide +kernel

private def box5498_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram44_run0.bind (run row5498Orientation.signs 7 0x5432432142b84283b45343215387))).map Grid.toRows)
private def box5498_14_gram44_run8 : Option (Grid 12) := box5498_14_gram44_run8Rows.map Grid.ofRows
private theorem box5498_14_gram44_run8_eq : (box5498_14_gram44_run0.bind (run row5498Orientation.signs 7 0x5432432142b84283b45343215387)) = box5498_14_gram44_run8 := by decide +kernel

private theorem box5498_14_gram44_run : box5498_14_gram43_left.bind (run row5498Orientation.signs 15 0x5432432142b84283b45343215387438175b842b84285b283b58281628652) = box5498_14_gram44_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x5432432142b84283b45343215387438175b842b84285b283b58281628652 box5498_14_gram44_run0_eq (box5498_14_gram44_run8_eq)

def box5498_14_gram44 : Tree 12 := .close 15 0x5432432142b84283b45343215387438175b842b84285b283b58281628652
private theorem box5498_14_gram44_checked : box5498_14_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram44_run (by decide +kernel)

private def box5498_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram43_right.bind (run row5498Orientation.signs 8 0x5432432142b8538742877285b453754353877483538253624381723175b87183b58265828132))).map Grid.toRows)
private def box5498_14_gram45_run0 : Option (Grid 12) := box5498_14_gram45_run0Rows.map Grid.ofRows
private theorem box5498_14_gram45_run0_eq : (box5498_14_gram43_right.bind (run row5498Orientation.signs 8 0x5432432142b8538742877285b453754353877483538253624381723175b87183b58265828132)) = box5498_14_gram45_run0 := by decide +kernel

private def box5498_14_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram45_run0.bind (run row5498Orientation.signs 8 0x5432432142b8538742877285b4537543538774835382))).map Grid.toRows)
private def box5498_14_gram45_run8 : Option (Grid 12) := box5498_14_gram45_run8Rows.map Grid.ofRows
private theorem box5498_14_gram45_run8_eq : (box5498_14_gram45_run0.bind (run row5498Orientation.signs 8 0x5432432142b8538742877285b4537543538774835382)) = box5498_14_gram45_run8 := by decide +kernel

private def box5498_14_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram45_run8.bind (run row5498Orientation.signs 3 0x5432432142b8))).map Grid.toRows)
private def box5498_14_gram45_run16 : Option (Grid 12) := box5498_14_gram45_run16Rows.map Grid.ofRows
private theorem box5498_14_gram45_run16_eq : (box5498_14_gram45_run8.bind (run row5498Orientation.signs 3 0x5432432142b8)) = box5498_14_gram45_run16 := by decide +kernel

private theorem box5498_14_gram45_run : box5498_14_gram43_right.bind (run row5498Orientation.signs 19 0x5432432142b8538742877285b453754353877483538253624381723175b87183b58265828132) = box5498_14_gram45_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x5432432142b8538742877285b453754353877483538253624381723175b87183b58265828132 box5498_14_gram45_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x5432432142b8538742877285b4537543538774835382 box5498_14_gram45_run8_eq (box5498_14_gram45_run16_eq))

def box5498_14_gram45 : Tree 12 := .close 19 0x5432432142b8538742877285b453754353877483538253624381723175b87183b58265828132
private theorem box5498_14_gram45_checked : box5498_14_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram45_run (by decide +kernel)

def box5498_14_gram43 : Tree 12 := .split 1 0xb283 2 8 (-175476098089295) box5498_14_gram44 box5498_14_gram45
private theorem box5498_14_gram43_checked : box5498_14_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram43_run box5498_14_gram43_left_eq box5498_14_gram43_right_eq box5498_14_gram44_checked box5498_14_gram45_checked

def box5498_14_gram41 : Tree 12 := .split 4 0x5362658281628632 3 8 (93654743833775) box5498_14_gram42 box5498_14_gram43
private theorem box5498_14_gram41_checked : box5498_14_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram41_run box5498_14_gram41_left_eq box5498_14_gram41_right_eq box5498_14_gram42_checked box5498_14_gram43_checked

def box5498_14_gram35 : Tree 12 := .split 9 0x603232102130321021303210213032102130 2 8 (-186760539307032) box5498_14_gram36 box5498_14_gram41
private theorem box5498_14_gram35_checked : box5498_14_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram35_run box5498_14_gram35_left_eq box5498_14_gram35_right_eq box5498_14_gram36_checked box5498_14_gram41_checked

def box5498_14_gram21 : Tree 12 := .split 1 0x5387 2 3 (87413832829098) box5498_14_gram22 box5498_14_gram35
private theorem box5498_14_gram21_checked : box5498_14_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram21_run box5498_14_gram21_left_eq box5498_14_gram21_right_eq box5498_14_gram22_checked box5498_14_gram35_checked

def box5498_14_gram3 : Tree 12 := .split 1 0x8652 3 8 (72029283308753) box5498_14_gram4 box5498_14_gram21
private theorem box5498_14_gram3_checked : box5498_14_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram3_run box5498_14_gram3_left_eq box5498_14_gram3_right_eq box5498_14_gram4_checked box5498_14_gram21_checked

private theorem box5498_14_gram46_run : box5498_14_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram2_right

private def box5498_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram2_right 0 0 3 8 (72029283308753) false).map Grid.toRows)
private def box5498_14_gram46_left : Option (Grid 12) := box5498_14_gram46_leftRows.map Grid.ofRows
private theorem box5498_14_gram46_left_eq : splitChild? row5498Orientation.signs box5498_14_gram2_right 0 0 3 8 (72029283308753) false = box5498_14_gram46_left := by decide +kernel

private def box5498_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram2_right 0 0 3 8 (72029283308753) true).map Grid.toRows)
private def box5498_14_gram46_right : Option (Grid 12) := box5498_14_gram46_rightRows.map Grid.ofRows
private theorem box5498_14_gram46_right_eq : splitChild? row5498Orientation.signs box5498_14_gram2_right 0 0 3 8 (72029283308753) true = box5498_14_gram46_right := by decide +kernel

private def box5498_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram46_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_14_gram47_run0 : Option (Grid 12) := box5498_14_gram47_run0Rows.map Grid.ofRows
private theorem box5498_14_gram47_run0_eq : (box5498_14_gram46_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_14_gram47_run0 := by decide +kernel

private theorem box5498_14_gram47_run : box5498_14_gram46_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_14_gram47_run0 :=
  box5498_14_gram47_run0_eq

private def box5498_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram47_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram47_left : Option (Grid 12) := box5498_14_gram47_leftRows.map Grid.ofRows
private theorem box5498_14_gram47_left_eq : splitChild? row5498Orientation.signs box5498_14_gram47_run0 0 0 2 3 (87413832829098) false = box5498_14_gram47_left := by decide +kernel

private def box5498_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram47_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram47_right : Option (Grid 12) := box5498_14_gram47_rightRows.map Grid.ofRows
private theorem box5498_14_gram47_right_eq : splitChild? row5498Orientation.signs box5498_14_gram47_run0 0 0 2 3 (87413832829098) true = box5498_14_gram47_right := by decide +kernel

private def box5498_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram47_left.bind (run row5498Orientation.signs 8 0x50626582867272312130718381323261613021306032326161302130728575a47483603243813261613021308132603232612130))).map Grid.toRows)
private def box5498_14_gram48_run0 : Option (Grid 12) := box5498_14_gram48_run0Rows.map Grid.ofRows
private theorem box5498_14_gram48_run0_eq : (box5498_14_gram47_left.bind (run row5498Orientation.signs 8 0x50626582867272312130718381323261613021306032326161302130728575a47483603243813261613021308132603232612130)) = box5498_14_gram48_run0 := by decide +kernel

private def box5498_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram48_run0.bind (run row5498Orientation.signs 8 0x50626582867272312130718381323261613021306032326161302130728575a474836032))).map Grid.toRows)
private def box5498_14_gram48_run8 : Option (Grid 12) := box5498_14_gram48_run8Rows.map Grid.ofRows
private theorem box5498_14_gram48_run8_eq : (box5498_14_gram48_run0.bind (run row5498Orientation.signs 8 0x50626582867272312130718381323261613021306032326161302130728575a474836032)) = box5498_14_gram48_run8 := by decide +kernel

private def box5498_14_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram48_run8.bind (run row5498Orientation.signs 8 0x5062658286727231213071838132326161302130))).map Grid.toRows)
private def box5498_14_gram48_run16 : Option (Grid 12) := box5498_14_gram48_run16Rows.map Grid.ofRows
private theorem box5498_14_gram48_run16_eq : (box5498_14_gram48_run8.bind (run row5498Orientation.signs 8 0x5062658286727231213071838132326161302130)) = box5498_14_gram48_run16 := by decide +kernel

private def box5498_14_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram48_run16.bind (run row5498Orientation.signs 2 0x50626582))).map Grid.toRows)
private def box5498_14_gram48_run24 : Option (Grid 12) := box5498_14_gram48_run24Rows.map Grid.ofRows
private theorem box5498_14_gram48_run24_eq : (box5498_14_gram48_run16.bind (run row5498Orientation.signs 2 0x50626582)) = box5498_14_gram48_run24 := by decide +kernel

private theorem box5498_14_gram48_run : box5498_14_gram47_left.bind (run row5498Orientation.signs 26 0x50626582867272312130718381323261613021306032326161302130728575a47483603243813261613021308132603232612130) = box5498_14_gram48_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x50626582867272312130718381323261613021306032326161302130728575a47483603243813261613021308132603232612130 box5498_14_gram48_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x50626582867272312130718381323261613021306032326161302130728575a474836032 box5498_14_gram48_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x5062658286727231213071838132326161302130 box5498_14_gram48_run16_eq (box5498_14_gram48_run24_eq)))

private def box5498_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram48_run24 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box5498_14_gram48_left : Option (Grid 12) := box5498_14_gram48_leftRows.map Grid.ofRows
private theorem box5498_14_gram48_left_eq : splitChild? row5498Orientation.signs box5498_14_gram48_run24 0 0 2 8 (-141622774436083) false = box5498_14_gram48_left := by decide +kernel

private def box5498_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram48_run24 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box5498_14_gram48_right : Option (Grid 12) := box5498_14_gram48_rightRows.map Grid.ofRows
private theorem box5498_14_gram48_right_eq : splitChild? row5498Orientation.signs box5498_14_gram48_run24 0 0 2 8 (-141622774436083) true = box5498_14_gram48_right := by decide +kernel

private def box5498_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram48_left.bind (run row5498Orientation.signs 5 0x71327285758353825320))).map Grid.toRows)
private def box5498_14_gram49_run0 : Option (Grid 12) := box5498_14_gram49_run0Rows.map Grid.ofRows
private theorem box5498_14_gram49_run0_eq : (box5498_14_gram48_left.bind (run row5498Orientation.signs 5 0x71327285758353825320)) = box5498_14_gram49_run0 := by decide +kernel

private theorem box5498_14_gram49_run : box5498_14_gram48_left.bind (run row5498Orientation.signs 5 0x71327285758353825320) = box5498_14_gram49_run0 :=
  box5498_14_gram49_run0_eq

def box5498_14_gram49 : Tree 12 := .close 5 0x71327285758353825320
private theorem box5498_14_gram49_checked : box5498_14_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram49_run (by decide +kernel)

private def box5498_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram48_right.bind (run row5498Orientation.signs 6 0x713272807285807280628632))).map Grid.toRows)
private def box5498_14_gram50_run0 : Option (Grid 12) := box5498_14_gram50_run0Rows.map Grid.ofRows
private theorem box5498_14_gram50_run0_eq : (box5498_14_gram48_right.bind (run row5498Orientation.signs 6 0x713272807285807280628632)) = box5498_14_gram50_run0 := by decide +kernel

private theorem box5498_14_gram50_run : box5498_14_gram48_right.bind (run row5498Orientation.signs 6 0x713272807285807280628632) = box5498_14_gram50_run0 :=
  box5498_14_gram50_run0_eq

def box5498_14_gram50 : Tree 12 := .close 6 0x713272807285807280628632
private theorem box5498_14_gram50_checked : box5498_14_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram50_run (by decide +kernel)

def box5498_14_gram48 : Tree 12 := .split 26 0x50626582867272312130718381323261613021306032326161302130728575a47483603243813261613021308132603232612130 2 8 (-141622774436083) box5498_14_gram49 box5498_14_gram50
private theorem box5498_14_gram48_checked : box5498_14_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram48_run box5498_14_gram48_left_eq box5498_14_gram48_right_eq box5498_14_gram49_checked box5498_14_gram50_checked

private def box5498_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram47_right.bind (run row5498Orientation.signs 8 0x42108132403121303210b497748343812130321081322130))).map Grid.toRows)
private def box5498_14_gram51_run0 : Option (Grid 12) := box5498_14_gram51_run0Rows.map Grid.ofRows
private theorem box5498_14_gram51_run0_eq : (box5498_14_gram47_right.bind (run row5498Orientation.signs 8 0x42108132403121303210b497748343812130321081322130)) = box5498_14_gram51_run0 := by decide +kernel

private def box5498_14_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram51_run0.bind (run row5498Orientation.signs 4 0x4210813240312130))).map Grid.toRows)
private def box5498_14_gram51_run8 : Option (Grid 12) := box5498_14_gram51_run8Rows.map Grid.ofRows
private theorem box5498_14_gram51_run8_eq : (box5498_14_gram51_run0.bind (run row5498Orientation.signs 4 0x4210813240312130)) = box5498_14_gram51_run8 := by decide +kernel

private theorem box5498_14_gram51_run : box5498_14_gram47_right.bind (run row5498Orientation.signs 12 0x42108132403121303210b497748343812130321081322130) = box5498_14_gram51_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x42108132403121303210b497748343812130321081322130 box5498_14_gram51_run0_eq (box5498_14_gram51_run8_eq)

private def box5498_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram51_run8 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box5498_14_gram51_left : Option (Grid 12) := box5498_14_gram51_leftRows.map Grid.ofRows
private theorem box5498_14_gram51_left_eq : splitChild? row5498Orientation.signs box5498_14_gram51_run8 0 0 2 8 (-141622774436083) false = box5498_14_gram51_left := by decide +kernel

private def box5498_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram51_run8 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box5498_14_gram51_right : Option (Grid 12) := box5498_14_gram51_rightRows.map Grid.ofRows
private theorem box5498_14_gram51_right_eq : splitChild? row5498Orientation.signs box5498_14_gram51_run8 0 0 2 8 (-141622774436083) true = box5498_14_gram51_right := by decide +kernel

private def box5498_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram51_left.bind (run row5498Orientation.signs 8 0x50877085804375425042743140314321423072857583428340835382536272314031432142b8b2857183658280328021))).map Grid.toRows)
private def box5498_14_gram52_run0 : Option (Grid 12) := box5498_14_gram52_run0Rows.map Grid.ofRows
private theorem box5498_14_gram52_run0_eq : (box5498_14_gram51_left.bind (run row5498Orientation.signs 8 0x50877085804375425042743140314321423072857583428340835382536272314031432142b8b2857183658280328021)) = box5498_14_gram52_run0 := by decide +kernel

private def box5498_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram52_run0.bind (run row5498Orientation.signs 8 0x5087708580437542504274314031432142307285758342834083538253627231))).map Grid.toRows)
private def box5498_14_gram52_run8 : Option (Grid 12) := box5498_14_gram52_run8Rows.map Grid.ofRows
private theorem box5498_14_gram52_run8_eq : (box5498_14_gram52_run0.bind (run row5498Orientation.signs 8 0x5087708580437542504274314031432142307285758342834083538253627231)) = box5498_14_gram52_run8 := by decide +kernel

private def box5498_14_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram52_run8.bind (run row5498Orientation.signs 8 0x50877085804375425042743140314321))).map Grid.toRows)
private def box5498_14_gram52_run16 : Option (Grid 12) := box5498_14_gram52_run16Rows.map Grid.ofRows
private theorem box5498_14_gram52_run16_eq : (box5498_14_gram52_run8.bind (run row5498Orientation.signs 8 0x50877085804375425042743140314321)) = box5498_14_gram52_run16 := by decide +kernel

private theorem box5498_14_gram52_run : box5498_14_gram51_left.bind (run row5498Orientation.signs 24 0x50877085804375425042743140314321423072857583428340835382536272314031432142b8b2857183658280328021) = box5498_14_gram52_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x50877085804375425042743140314321423072857583428340835382536272314031432142b8b2857183658280328021 box5498_14_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x5087708580437542504274314031432142307285758342834083538253627231 box5498_14_gram52_run8_eq (box5498_14_gram52_run16_eq))

def box5498_14_gram52 : Tree 12 := .close 24 0x50877085804375425042743140314321423072857583428340835382536272314031432142b8b2857183658280328021
private theorem box5498_14_gram52_checked : box5498_14_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram52_run (by decide +kernel)

private def box5498_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram51_right.bind (run row5498Orientation.signs 4 0x8730832080328021))).map Grid.toRows)
private def box5498_14_gram53_run0 : Option (Grid 12) := box5498_14_gram53_run0Rows.map Grid.ofRows
private theorem box5498_14_gram53_run0_eq : (box5498_14_gram51_right.bind (run row5498Orientation.signs 4 0x8730832080328021)) = box5498_14_gram53_run0 := by decide +kernel

private theorem box5498_14_gram53_run : box5498_14_gram51_right.bind (run row5498Orientation.signs 4 0x8730832080328021) = box5498_14_gram53_run0 :=
  box5498_14_gram53_run0_eq

def box5498_14_gram53 : Tree 12 := .close 4 0x8730832080328021
private theorem box5498_14_gram53_checked : box5498_14_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram53_run (by decide +kernel)

def box5498_14_gram51 : Tree 12 := .split 12 0x42108132403121303210b497748343812130321081322130 2 8 (-141622774436083) box5498_14_gram52 box5498_14_gram53
private theorem box5498_14_gram51_checked : box5498_14_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram51_run box5498_14_gram51_left_eq box5498_14_gram51_right_eq box5498_14_gram52_checked box5498_14_gram53_checked

def box5498_14_gram47 : Tree 12 := .split 2 0x53878073 2 3 (87413832829098) box5498_14_gram48 box5498_14_gram51
private theorem box5498_14_gram47_checked : box5498_14_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram47_run box5498_14_gram47_left_eq box5498_14_gram47_right_eq box5498_14_gram48_checked box5498_14_gram51_checked

private def box5498_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram46_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_14_gram54_run0 : Option (Grid 12) := box5498_14_gram54_run0Rows.map Grid.ofRows
private theorem box5498_14_gram54_run0_eq : (box5498_14_gram46_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_14_gram54_run0 := by decide +kernel

private theorem box5498_14_gram54_run : box5498_14_gram46_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_14_gram54_run0 :=
  box5498_14_gram54_run0_eq

private def box5498_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram54_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram54_left : Option (Grid 12) := box5498_14_gram54_leftRows.map Grid.ofRows
private theorem box5498_14_gram54_left_eq : splitChild? row5498Orientation.signs box5498_14_gram54_run0 0 0 2 3 (87413832829098) false = box5498_14_gram54_left := by decide +kernel

private def box5498_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram54_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram54_right : Option (Grid 12) := box5498_14_gram54_rightRows.map Grid.ofRows
private theorem box5498_14_gram54_right_eq : splitChild? row5498Orientation.signs box5498_14_gram54_run0 0 0 2 3 (87413832829098) true = box5498_14_gram54_right := by decide +kernel

private theorem box5498_14_gram55_run : box5498_14_gram54_left.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram54_left :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram54_left

private def box5498_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram54_left 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box5498_14_gram55_left : Option (Grid 12) := box5498_14_gram55_leftRows.map Grid.ofRows
private theorem box5498_14_gram55_left_eq : splitChild? row5498Orientation.signs box5498_14_gram54_left 0 0 2 8 (-141622774436083) false = box5498_14_gram55_left := by decide +kernel

private def box5498_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram54_left 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box5498_14_gram55_right : Option (Grid 12) := box5498_14_gram55_rightRows.map Grid.ofRows
private theorem box5498_14_gram55_right_eq : splitChild? row5498Orientation.signs box5498_14_gram54_left 0 0 2 8 (-141622774436083) true = box5498_14_gram55_right := by decide +kernel

private def box5498_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram55_left.bind (run row5498Orientation.signs 5 0x32855382536265828632))).map Grid.toRows)
private def box5498_14_gram56_run0 : Option (Grid 12) := box5498_14_gram56_run0Rows.map Grid.ofRows
private theorem box5498_14_gram56_run0_eq : (box5498_14_gram55_left.bind (run row5498Orientation.signs 5 0x32855382536265828632)) = box5498_14_gram56_run0 := by decide +kernel

private theorem box5498_14_gram56_run : box5498_14_gram55_left.bind (run row5498Orientation.signs 5 0x32855382536265828632) = box5498_14_gram56_run0 :=
  box5498_14_gram56_run0_eq

def box5498_14_gram56 : Tree 12 := .close 5 0x32855382536265828632
private theorem box5498_14_gram56_checked : box5498_14_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram56_run (by decide +kernel)

private def box5498_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram55_right.bind (run row5498Orientation.signs 5 0x82535382536265828632))).map Grid.toRows)
private def box5498_14_gram57_run0 : Option (Grid 12) := box5498_14_gram57_run0Rows.map Grid.ofRows
private theorem box5498_14_gram57_run0_eq : (box5498_14_gram55_right.bind (run row5498Orientation.signs 5 0x82535382536265828632)) = box5498_14_gram57_run0 := by decide +kernel

private theorem box5498_14_gram57_run : box5498_14_gram55_right.bind (run row5498Orientation.signs 5 0x82535382536265828632) = box5498_14_gram57_run0 :=
  box5498_14_gram57_run0_eq

def box5498_14_gram57 : Tree 12 := .close 5 0x82535382536265828632
private theorem box5498_14_gram57_checked : box5498_14_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram57_run (by decide +kernel)

def box5498_14_gram55 : Tree 12 := .split 0 0x0 2 8 (-141622774436083) box5498_14_gram56 box5498_14_gram57
private theorem box5498_14_gram55_checked : box5498_14_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram55_run box5498_14_gram55_left_eq box5498_14_gram55_right_eq box5498_14_gram56_checked box5498_14_gram57_checked

private def box5498_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram54_right.bind (run row5498Orientation.signs 8 0x8062863260324381403121308132321021303210816286322130))).map Grid.toRows)
private def box5498_14_gram58_run0 : Option (Grid 12) := box5498_14_gram58_run0Rows.map Grid.ofRows
private theorem box5498_14_gram58_run0_eq : (box5498_14_gram54_right.bind (run row5498Orientation.signs 8 0x8062863260324381403121308132321021303210816286322130)) = box5498_14_gram58_run0 := by decide +kernel

private def box5498_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram58_run0.bind (run row5498Orientation.signs 5 0x80628632603243814031))).map Grid.toRows)
private def box5498_14_gram58_run8 : Option (Grid 12) := box5498_14_gram58_run8Rows.map Grid.ofRows
private theorem box5498_14_gram58_run8_eq : (box5498_14_gram58_run0.bind (run row5498Orientation.signs 5 0x80628632603243814031)) = box5498_14_gram58_run8 := by decide +kernel

private theorem box5498_14_gram58_run : box5498_14_gram54_right.bind (run row5498Orientation.signs 13 0x8062863260324381403121308132321021303210816286322130) = box5498_14_gram58_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x8062863260324381403121308132321021303210816286322130 box5498_14_gram58_run0_eq (box5498_14_gram58_run8_eq)

private def box5498_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram58_run8 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box5498_14_gram58_left : Option (Grid 12) := box5498_14_gram58_leftRows.map Grid.ofRows
private theorem box5498_14_gram58_left_eq : splitChild? row5498Orientation.signs box5498_14_gram58_run8 0 0 2 8 (-141622774436083) false = box5498_14_gram58_left := by decide +kernel

private def box5498_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram58_run8 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box5498_14_gram58_right : Option (Grid 12) := box5498_14_gram58_rightRows.map Grid.ofRows
private theorem box5498_14_gram58_right_eq : splitChild? row5498Orientation.signs box5498_14_gram58_run8 0 0 2 8 (-141622774436083) true = box5498_14_gram58_right := by decide +kernel

private def box5498_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram58_left.bind (run row5498Orientation.signs 8 0x4031432142104031536242b8728565828132))).map Grid.toRows)
private def box5498_14_gram59_run0 : Option (Grid 12) := box5498_14_gram59_run0Rows.map Grid.ofRows
private theorem box5498_14_gram59_run0_eq : (box5498_14_gram58_left.bind (run row5498Orientation.signs 8 0x4031432142104031536242b8728565828132)) = box5498_14_gram59_run0 := by decide +kernel

private def box5498_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram59_run0.bind (run row5498Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5498_14_gram59_run8 : Option (Grid 12) := box5498_14_gram59_run8Rows.map Grid.ofRows
private theorem box5498_14_gram59_run8_eq : (box5498_14_gram59_run0.bind (run row5498Orientation.signs 1 0x4031)) = box5498_14_gram59_run8 := by decide +kernel

private theorem box5498_14_gram59_run : box5498_14_gram58_left.bind (run row5498Orientation.signs 9 0x4031432142104031536242b8728565828132) = box5498_14_gram59_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x4031432142104031536242b8728565828132 box5498_14_gram59_run0_eq (box5498_14_gram59_run8_eq)

private def box5498_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram59_run8 0 0 3 8 (93654743833775) false).map Grid.toRows)
private def box5498_14_gram59_left : Option (Grid 12) := box5498_14_gram59_leftRows.map Grid.ofRows
private theorem box5498_14_gram59_left_eq : splitChild? row5498Orientation.signs box5498_14_gram59_run8 0 0 3 8 (93654743833775) false = box5498_14_gram59_left := by decide +kernel

private def box5498_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram59_run8 0 0 3 8 (93654743833775) true).map Grid.toRows)
private def box5498_14_gram59_right : Option (Grid 12) := box5498_14_gram59_rightRows.map Grid.ofRows
private theorem box5498_14_gram59_right_eq : splitChild? row5498Orientation.signs box5498_14_gram59_run8 0 0 3 8 (93654743833775) true = box5498_14_gram59_right := by decide +kernel

private def box5498_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram59_left.bind (run row5498Orientation.signs 8 0x85737543835253427421432174804230213053873285748342837183408353828132803243818031))).map Grid.toRows)
private def box5498_14_gram60_run0 : Option (Grid 12) := box5498_14_gram60_run0Rows.map Grid.ofRows
private theorem box5498_14_gram60_run0_eq : (box5498_14_gram59_left.bind (run row5498Orientation.signs 8 0x85737543835253427421432174804230213053873285748342837183408353828132803243818031)) = box5498_14_gram60_run0 := by decide +kernel

private def box5498_14_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram60_run0.bind (run row5498Orientation.signs 8 0x857375438352534274214321748042302130538732857483))).map Grid.toRows)
private def box5498_14_gram60_run8 : Option (Grid 12) := box5498_14_gram60_run8Rows.map Grid.ofRows
private theorem box5498_14_gram60_run8_eq : (box5498_14_gram60_run0.bind (run row5498Orientation.signs 8 0x857375438352534274214321748042302130538732857483)) = box5498_14_gram60_run8 := by decide +kernel

private def box5498_14_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram60_run8.bind (run row5498Orientation.signs 4 0x8573754383525342))).map Grid.toRows)
private def box5498_14_gram60_run16 : Option (Grid 12) := box5498_14_gram60_run16Rows.map Grid.ofRows
private theorem box5498_14_gram60_run16_eq : (box5498_14_gram60_run8.bind (run row5498Orientation.signs 4 0x8573754383525342)) = box5498_14_gram60_run16 := by decide +kernel

private theorem box5498_14_gram60_run : box5498_14_gram59_left.bind (run row5498Orientation.signs 20 0x85737543835253427421432174804230213053873285748342837183408353828132803243818031) = box5498_14_gram60_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x85737543835253427421432174804230213053873285748342837183408353828132803243818031 box5498_14_gram60_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x857375438352534274214321748042302130538732857483 box5498_14_gram60_run8_eq (box5498_14_gram60_run16_eq))

def box5498_14_gram60 : Tree 12 := .close 20 0x85737543835253427421432174804230213053873285748342837183408353828132803243818031
private theorem box5498_14_gram60_checked : box5498_14_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram60_run (by decide +kernel)

private def box5498_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram59_right.bind (run row5498Orientation.signs 8 0x7285758372837543538253627231432142b853877483b283718365828632))).map Grid.toRows)
private def box5498_14_gram61_run0 : Option (Grid 12) := box5498_14_gram61_run0Rows.map Grid.ofRows
private theorem box5498_14_gram61_run0_eq : (box5498_14_gram59_right.bind (run row5498Orientation.signs 8 0x7285758372837543538253627231432142b853877483b283718365828632)) = box5498_14_gram61_run0 := by decide +kernel

private def box5498_14_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram61_run0.bind (run row5498Orientation.signs 7 0x7285758372837543538253627231))).map Grid.toRows)
private def box5498_14_gram61_run8 : Option (Grid 12) := box5498_14_gram61_run8Rows.map Grid.ofRows
private theorem box5498_14_gram61_run8_eq : (box5498_14_gram61_run0.bind (run row5498Orientation.signs 7 0x7285758372837543538253627231)) = box5498_14_gram61_run8 := by decide +kernel

private theorem box5498_14_gram61_run : box5498_14_gram59_right.bind (run row5498Orientation.signs 15 0x7285758372837543538253627231432142b853877483b283718365828632) = box5498_14_gram61_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x7285758372837543538253627231432142b853877483b283718365828632 box5498_14_gram61_run0_eq (box5498_14_gram61_run8_eq)

def box5498_14_gram61 : Tree 12 := .close 15 0x7285758372837543538253627231432142b853877483b283718365828632
private theorem box5498_14_gram61_checked : box5498_14_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram61_run (by decide +kernel)

def box5498_14_gram59 : Tree 12 := .split 9 0x4031432142104031536242b8728565828132 3 8 (93654743833775) box5498_14_gram60 box5498_14_gram61
private theorem box5498_14_gram59_checked : box5498_14_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram59_run box5498_14_gram59_left_eq box5498_14_gram59_right_eq box5498_14_gram60_checked box5498_14_gram61_checked

private def box5498_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram58_right.bind (run row5498Orientation.signs 8 0x5473534274214321748042307483428340835362723180314031432142b8728580324210))).map Grid.toRows)
private def box5498_14_gram62_run0 : Option (Grid 12) := box5498_14_gram62_run0Rows.map Grid.ofRows
private theorem box5498_14_gram62_run0_eq : (box5498_14_gram58_right.bind (run row5498Orientation.signs 8 0x5473534274214321748042307483428340835362723180314031432142b8728580324210)) = box5498_14_gram62_run0 := by decide +kernel

private def box5498_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram62_run0.bind (run row5498Orientation.signs 8 0x5473534274214321748042307483428340835362))).map Grid.toRows)
private def box5498_14_gram62_run8 : Option (Grid 12) := box5498_14_gram62_run8Rows.map Grid.ofRows
private theorem box5498_14_gram62_run8_eq : (box5498_14_gram62_run0.bind (run row5498Orientation.signs 8 0x5473534274214321748042307483428340835362)) = box5498_14_gram62_run8 := by decide +kernel

private def box5498_14_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram62_run8.bind (run row5498Orientation.signs 2 0x54735342))).map Grid.toRows)
private def box5498_14_gram62_run16 : Option (Grid 12) := box5498_14_gram62_run16Rows.map Grid.ofRows
private theorem box5498_14_gram62_run16_eq : (box5498_14_gram62_run8.bind (run row5498Orientation.signs 2 0x54735342)) = box5498_14_gram62_run16 := by decide +kernel

private theorem box5498_14_gram62_run : box5498_14_gram58_right.bind (run row5498Orientation.signs 18 0x5473534274214321748042307483428340835362723180314031432142b8728580324210) = box5498_14_gram62_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x5473534274214321748042307483428340835362723180314031432142b8728580324210 box5498_14_gram62_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x5473534274214321748042307483428340835362 box5498_14_gram62_run8_eq (box5498_14_gram62_run16_eq))

def box5498_14_gram62 : Tree 12 := .close 18 0x5473534274214321748042307483428340835362723180314031432142b8728580324210
private theorem box5498_14_gram62_checked : box5498_14_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram62_run (by decide +kernel)

def box5498_14_gram58 : Tree 12 := .split 13 0x8062863260324381403121308132321021303210816286322130 2 8 (-141622774436083) box5498_14_gram59 box5498_14_gram62
private theorem box5498_14_gram58_checked : box5498_14_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram58_run box5498_14_gram58_left_eq box5498_14_gram58_right_eq box5498_14_gram59_checked box5498_14_gram62_checked

def box5498_14_gram54 : Tree 12 := .split 1 0x5387 2 3 (87413832829098) box5498_14_gram55 box5498_14_gram58
private theorem box5498_14_gram54_checked : box5498_14_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram54_run box5498_14_gram54_left_eq box5498_14_gram54_right_eq box5498_14_gram55_checked box5498_14_gram58_checked

def box5498_14_gram46 : Tree 12 := .split 0 0x0 3 8 (72029283308753) box5498_14_gram47 box5498_14_gram54
private theorem box5498_14_gram46_checked : box5498_14_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram46_run box5498_14_gram46_left_eq box5498_14_gram46_right_eq box5498_14_gram47_checked box5498_14_gram54_checked

def box5498_14_gram2 : Tree 12 := .split 0 0x0 2 8 (-164191656871557) box5498_14_gram3 box5498_14_gram46
theorem box5498_14_gram2_checked : box5498_14_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram2_run box5498_14_gram2_left_eq box5498_14_gram2_right_eq box5498_14_gram3_checked box5498_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
