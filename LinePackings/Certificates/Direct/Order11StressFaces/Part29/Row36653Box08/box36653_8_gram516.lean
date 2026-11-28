module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_8_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram448_right.bind (run row36653Orientation.signs 7 0x4083438040515410408340516083))).map Grid.toRows)
private def box36653_8_gram516_run0 : Option (Grid 11) := box36653_8_gram516_run0Rows.map Grid.ofRows
private theorem box36653_8_gram516_run0_eq : (box36653_8_gram448_right.bind (run row36653Orientation.signs 7 0x4083438040515410408340516083)) = box36653_8_gram516_run0 := by decide +kernel

private theorem box36653_8_gram516_run : box36653_8_gram448_right.bind (run row36653Orientation.signs 7 0x4083438040515410408340516083) = box36653_8_gram516_run0 :=
  box36653_8_gram516_run0_eq

private def box36653_8_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram516_run0 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram516_left : Option (Grid 11) := box36653_8_gram516_leftRows.map Grid.ofRows
private theorem box36653_8_gram516_left_eq : splitChild? row36653Orientation.signs box36653_8_gram516_run0 0 0 5 8 (-46612339976207) false = box36653_8_gram516_left := by decide +kernel

private def box36653_8_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram516_run0 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram516_right : Option (Grid 11) := box36653_8_gram516_rightRows.map Grid.ofRows
private theorem box36653_8_gram516_right_eq : splitChild? row36653Orientation.signs box36653_8_gram516_run0 0 0 5 8 (-46612339976207) true = box36653_8_gram516_right := by decide +kernel

private theorem box36653_8_gram517_run : box36653_8_gram516_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram516_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram516_left

private def box36653_8_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram516_left 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram517_left : Option (Grid 11) := box36653_8_gram517_leftRows.map Grid.ofRows
private theorem box36653_8_gram517_left_eq : splitChild? row36653Orientation.signs box36653_8_gram516_left 0 0 0 5 (172840822932959) false = box36653_8_gram517_left := by decide +kernel

private def box36653_8_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram516_left 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram517_right : Option (Grid 11) := box36653_8_gram517_rightRows.map Grid.ofRows
private theorem box36653_8_gram517_right_eq : splitChild? row36653Orientation.signs box36653_8_gram516_left 0 0 0 5 (172840822932959) true = box36653_8_gram517_right := by decide +kernel

private def box36653_8_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram517_left.bind (run row36653Orientation.signs 8 0x53a8a3844051438053402150652053205410))).map Grid.toRows)
private def box36653_8_gram518_run0 : Option (Grid 11) := box36653_8_gram518_run0Rows.map Grid.ofRows
private theorem box36653_8_gram518_run0_eq : (box36653_8_gram517_left.bind (run row36653Orientation.signs 8 0x53a8a3844051438053402150652053205410)) = box36653_8_gram518_run0 := by decide +kernel

private def box36653_8_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram518_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram518_run8 : Option (Grid 11) := box36653_8_gram518_run8Rows.map Grid.ofRows
private theorem box36653_8_gram518_run8_eq : (box36653_8_gram518_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram518_run8 := by decide +kernel

private theorem box36653_8_gram518_run : box36653_8_gram517_left.bind (run row36653Orientation.signs 9 0x53a8a3844051438053402150652053205410) = box36653_8_gram518_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844051438053402150652053205410 box36653_8_gram518_run0_eq (box36653_8_gram518_run8_eq)

private def box36653_8_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram518_run8 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram518_left : Option (Grid 11) := box36653_8_gram518_leftRows.map Grid.ofRows
private theorem box36653_8_gram518_left_eq : splitChild? row36653Orientation.signs box36653_8_gram518_run8 0 0 0 8 (172840822932959) false = box36653_8_gram518_left := by decide +kernel

private def box36653_8_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram518_run8 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram518_right : Option (Grid 11) := box36653_8_gram518_rightRows.map Grid.ofRows
private theorem box36653_8_gram518_right_eq : splitChild? row36653Orientation.signs box36653_8_gram518_run8 0 0 0 8 (172840822932959) true = box36653_8_gram518_right := by decide +kernel

private def box36653_8_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram518_left.bind (run row36653Orientation.signs 8 0x43104086316431545463645360525360436065206120541040636052652053a8a3546543605243805340541053a8a354408365434380))).map Grid.toRows)
private def box36653_8_gram519_run0 : Option (Grid 11) := box36653_8_gram519_run0Rows.map Grid.ofRows
private theorem box36653_8_gram519_run0_eq : (box36653_8_gram518_left.bind (run row36653Orientation.signs 8 0x43104086316431545463645360525360436065206120541040636052652053a8a3546543605243805340541053a8a354408365434380)) = box36653_8_gram519_run0 := by decide +kernel

private def box36653_8_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram519_run0.bind (run row36653Orientation.signs 8 0x43104086316431545463645360525360436065206120541040636052652053a8a35465436052))).map Grid.toRows)
private def box36653_8_gram519_run8 : Option (Grid 11) := box36653_8_gram519_run8Rows.map Grid.ofRows
private theorem box36653_8_gram519_run8_eq : (box36653_8_gram519_run0.bind (run row36653Orientation.signs 8 0x43104086316431545463645360525360436065206120541040636052652053a8a35465436052)) = box36653_8_gram519_run8 := by decide +kernel

private def box36653_8_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram519_run8.bind (run row36653Orientation.signs 8 0x43104086316431545463645360525360436065206120))).map Grid.toRows)
private def box36653_8_gram519_run16 : Option (Grid 11) := box36653_8_gram519_run16Rows.map Grid.ofRows
private theorem box36653_8_gram519_run16_eq : (box36653_8_gram519_run8.bind (run row36653Orientation.signs 8 0x43104086316431545463645360525360436065206120)) = box36653_8_gram519_run16 := by decide +kernel

private def box36653_8_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram519_run16.bind (run row36653Orientation.signs 3 0x431040863164))).map Grid.toRows)
private def box36653_8_gram519_run24 : Option (Grid 11) := box36653_8_gram519_run24Rows.map Grid.ofRows
private theorem box36653_8_gram519_run24_eq : (box36653_8_gram519_run16.bind (run row36653Orientation.signs 3 0x431040863164)) = box36653_8_gram519_run24 := by decide +kernel

private theorem box36653_8_gram519_run : box36653_8_gram518_left.bind (run row36653Orientation.signs 27 0x43104086316431545463645360525360436065206120541040636052652053a8a3546543605243805340541053a8a354408365434380) = box36653_8_gram519_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x43104086316431545463645360525360436065206120541040636052652053a8a3546543605243805340541053a8a354408365434380 box36653_8_gram519_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x43104086316431545463645360525360436065206120541040636052652053a8a35465436052 box36653_8_gram519_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x43104086316431545463645360525360436065206120 box36653_8_gram519_run16_eq (box36653_8_gram519_run24_eq)))

def box36653_8_gram519 : Tree 11 := .close 27 0x43104086316431545463645360525360436065206120541040636052652053a8a3546543605243805340541053a8a354408365434380
private theorem box36653_8_gram519_checked : box36653_8_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram518_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram519_run (by decide +kernel)

private def box36653_8_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram518_right.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a3545463a643654361436052643153604360316065205410618464834063615260526580438081508120))).map Grid.toRows)
private def box36653_8_gram520_run0 : Option (Grid 11) := box36653_8_gram520_run0Rows.map Grid.ofRows
private theorem box36653_8_gram520_run0_eq : (box36653_8_gram518_right.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a3545463a643654361436052643153604360316065205410618464834063615260526580438081508120)) = box36653_8_gram520_run0 := by decide +kernel

private def box36653_8_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram520_run0.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a3545463a6436543614360526431536043603160652054106184))).map Grid.toRows)
private def box36653_8_gram520_run8 : Option (Grid 11) := box36653_8_gram520_run8Rows.map Grid.ofRows
private theorem box36653_8_gram520_run8_eq : (box36653_8_gram520_run0.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a3545463a6436543614360526431536043603160652054106184)) = box36653_8_gram520_run8 := by decide +kernel

private def box36653_8_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram520_run8.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a3545463a64365436143))).map Grid.toRows)
private def box36653_8_gram520_run16 : Option (Grid 11) := box36653_8_gram520_run16Rows.map Grid.ofRows
private theorem box36653_8_gram520_run16_eq : (box36653_8_gram520_run8.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a3545463a64365436143)) = box36653_8_gram520_run16 := by decide +kernel

private def box36653_8_gram520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram520_run16.bind (run row36653Orientation.signs 2 0x631063a8))).map Grid.toRows)
private def box36653_8_gram520_run24 : Option (Grid 11) := box36653_8_gram520_run24Rows.map Grid.ofRows
private theorem box36653_8_gram520_run24_eq : (box36653_8_gram520_run16.bind (run row36653Orientation.signs 2 0x631063a8)) = box36653_8_gram520_run24 := by decide +kernel

private theorem box36653_8_gram520_run : box36653_8_gram518_right.bind (run row36653Orientation.signs 26 0x631063a8a685316553a4a3545463a643654361436052643153604360316065205410618464834063615260526580438081508120) = box36653_8_gram520_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x631063a8a685316553a4a3545463a643654361436052643153604360316065205410618464834063615260526580438081508120 box36653_8_gram520_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x631063a8a685316553a4a3545463a6436543614360526431536043603160652054106184 box36653_8_gram520_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x631063a8a685316553a4a3545463a64365436143 box36653_8_gram520_run16_eq (box36653_8_gram520_run24_eq)))

def box36653_8_gram520 : Tree 11 := .close 26 0x631063a8a685316553a4a3545463a643654361436052643153604360316065205410618464834063615260526580438081508120
private theorem box36653_8_gram520_checked : box36653_8_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram518_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram520_run (by decide +kernel)

def box36653_8_gram518 : Tree 11 := .split 9 0x53a8a3844051438053402150652053205410 0 8 (172840822932959) box36653_8_gram519 box36653_8_gram520
private theorem box36653_8_gram518_checked : box36653_8_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram517_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram518_run box36653_8_gram518_left_eq box36653_8_gram518_right_eq box36653_8_gram519_checked box36653_8_gram520_checked

private def box36653_8_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram517_right.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084a0546052405165802150652053205410))).map Grid.toRows)
private def box36653_8_gram521_run0 : Option (Grid 11) := box36653_8_gram521_run0Rows.map Grid.ofRows
private theorem box36653_8_gram521_run0_eq : (box36653_8_gram517_right.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084a0546052405165802150652053205410)) = box36653_8_gram521_run0 := by decide +kernel

private def box36653_8_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram521_run0.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084))).map Grid.toRows)
private def box36653_8_gram521_run8 : Option (Grid 11) := box36653_8_gram521_run8Rows.map Grid.ofRows
private theorem box36653_8_gram521_run8_eq : (box36653_8_gram521_run0.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084)) = box36653_8_gram521_run8 := by decide +kernel

private def box36653_8_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram521_run8.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a86184408360526430813065203120))).map Grid.toRows)
private def box36653_8_gram521_run16 : Option (Grid 11) := box36653_8_gram521_run16Rows.map Grid.ofRows
private theorem box36653_8_gram521_run16_eq : (box36653_8_gram521_run8.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a86184408360526430813065203120)) = box36653_8_gram521_run16 := by decide +kernel

private def box36653_8_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram521_run16.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a354614360524051438053603160652061205410))).map Grid.toRows)
private def box36653_8_gram521_run24 : Option (Grid 11) := box36653_8_gram521_run24Rows.map Grid.ofRows
private theorem box36653_8_gram521_run24_eq : (box36653_8_gram521_run16.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a354614360524051438053603160652061205410)) = box36653_8_gram521_run24 := by decide +kernel

private def box36653_8_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram521_run24.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a3546143))).map Grid.toRows)
private def box36653_8_gram521_run32 : Option (Grid 11) := box36653_8_gram521_run32Rows.map Grid.ofRows
private theorem box36653_8_gram521_run32_eq : (box36653_8_gram521_run24.bind (run row36653Orientation.signs 8 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a3546143)) = box36653_8_gram521_run32 := by decide +kernel

private def box36653_8_gram521_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram521_run32.bind (run row36653Orientation.signs 8 0x604360524361405154314380316061206510548640636143))).map Grid.toRows)
private def box36653_8_gram521_run40 : Option (Grid 11) := box36653_8_gram521_run40Rows.map Grid.ofRows
private theorem box36653_8_gram521_run40_eq : (box36653_8_gram521_run32.bind (run row36653Orientation.signs 8 0x604360524361405154314380316061206510548640636143)) = box36653_8_gram521_run40 := by decide +kernel

private def box36653_8_gram521_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram521_run40.bind (run row36653Orientation.signs 4 0x6043605243614051))).map Grid.toRows)
private def box36653_8_gram521_run48 : Option (Grid 11) := box36653_8_gram521_run48Rows.map Grid.ofRows
private theorem box36653_8_gram521_run48_eq : (box36653_8_gram521_run40.bind (run row36653Orientation.signs 4 0x6043605243614051)) = box36653_8_gram521_run48 := by decide +kernel

private theorem box36653_8_gram521_run : box36653_8_gram517_right.bind (run row36653Orientation.signs 52 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084a0546052405165802150652053205410) = box36653_8_gram521_run48 :=
  run_from_eq row36653Orientation.signs 8 44 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084a0546052405165802150652053205410 box36653_8_gram521_run0_eq (run_from_eq row36653Orientation.signs 8 36 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084 box36653_8_gram521_run8_eq (run_from_eq row36653Orientation.signs 8 28 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a86184408360526430813065203120 box36653_8_gram521_run16_eq (run_from_eq row36653Orientation.signs 8 20 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a354614360524051438053603160652061205410 box36653_8_gram521_run24_eq (run_from_eq row36653Orientation.signs 8 12 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a3546143 box36653_8_gram521_run32_eq (run_from_eq row36653Orientation.signs 8 4 0x604360524361405154314380316061206510548640636143 box36653_8_gram521_run40_eq (box36653_8_gram521_run48_eq))))))

def box36653_8_gram521 : Tree 11 := .close 52 0x6043605243614051543143803160612065105486406361436052653143803160652053a8a35461436052405143805360316065206120541053a861844083605264308130652031206052405143803260a34065205410a084a0546052405165802150652053205410
private theorem box36653_8_gram521_checked : box36653_8_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram517_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram521_run (by decide +kernel)

def box36653_8_gram517 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram518 box36653_8_gram521
private theorem box36653_8_gram517_checked : box36653_8_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram516_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram517_run box36653_8_gram517_left_eq box36653_8_gram517_right_eq box36653_8_gram518_checked box36653_8_gram521_checked

private def box36653_8_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram516_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_8_gram522_run0 : Option (Grid 11) := box36653_8_gram522_run0Rows.map Grid.ofRows
private theorem box36653_8_gram522_run0_eq : (box36653_8_gram516_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_8_gram522_run0 := by decide +kernel

private theorem box36653_8_gram522_run : box36653_8_gram516_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_8_gram522_run0 :=
  box36653_8_gram522_run0_eq

private def box36653_8_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram522_run0 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram522_left : Option (Grid 11) := box36653_8_gram522_leftRows.map Grid.ofRows
private theorem box36653_8_gram522_left_eq : splitChild? row36653Orientation.signs box36653_8_gram522_run0 0 0 0 5 (172840822932959) false = box36653_8_gram522_left := by decide +kernel

private def box36653_8_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram522_run0 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram522_right : Option (Grid 11) := box36653_8_gram522_rightRows.map Grid.ofRows
private theorem box36653_8_gram522_right_eq : splitChild? row36653Orientation.signs box36653_8_gram522_run0 0 0 0 5 (172840822932959) true = box36653_8_gram522_right := by decide +kernel

private def box36653_8_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram522_left.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430654360524051541042104385408365434051534054104385408365824051534054108210438540512150534053205410))).map Grid.toRows)
private def box36653_8_gram523_run0 : Option (Grid 11) := box36653_8_gram523_run0Rows.map Grid.ofRows
private theorem box36653_8_gram523_run0_eq : (box36653_8_gram522_left.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430654360524051541042104385408365434051534054104385408365824051534054108210438540512150534053205410)) = box36653_8_gram523_run0 := by decide +kernel

private def box36653_8_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run0.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a3544063605240515360436064306520541065844063605264306520541065844083605264306543605240515410421043854083654340515340541043854083658240515340))).map Grid.toRows)
private def box36653_8_gram523_run8 : Option (Grid 11) := box36653_8_gram523_run8Rows.map Grid.ofRows
private theorem box36653_8_gram523_run8_eq : (box36653_8_gram523_run0.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a3544063605240515360436064306520541065844063605264306520541065844083605264306543605240515410421043854083654340515340541043854083658240515340)) = box36653_8_gram523_run8 := by decide +kernel

private def box36653_8_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run8.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a35440636052405153604360643065205410658440636052643065205410658440836052643065436052405154104210438540836543))).map Grid.toRows)
private def box36653_8_gram523_run16 : Option (Grid 11) := box36653_8_gram523_run16Rows.map Grid.ofRows
private theorem box36653_8_gram523_run16_eq : (box36653_8_gram523_run8.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a35440636052405153604360643065205410658440636052643065205410658440836052643065436052405154104210438540836543)) = box36653_8_gram523_run16 := by decide +kernel

private def box36653_8_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run16.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430))).map Grid.toRows)
private def box36653_8_gram523_run24 : Option (Grid 11) := box36653_8_gram523_run24Rows.map Grid.ofRows
private theorem box36653_8_gram523_run24_eq : (box36653_8_gram523_run16.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430)) = box36653_8_gram523_run24 := by decide +kernel

private def box36653_8_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run24.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a3544063605240515360436064306520541065844063))).map Grid.toRows)
private def box36653_8_gram523_run32 : Option (Grid 11) := box36653_8_gram523_run32Rows.map Grid.ofRows
private theorem box36653_8_gram523_run32_eq : (box36653_8_gram523_run24.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a3544063605240515360436064306520541065844063)) = box36653_8_gram523_run32 := by decide +kernel

private def box36653_8_gram523_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run32.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a35440636052))).map Grid.toRows)
private def box36653_8_gram523_run40 : Option (Grid 11) := box36653_8_gram523_run40Rows.map Grid.ofRows
private theorem box36653_8_gram523_run40_eq : (box36653_8_gram523_run32.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a35440636052)) = box36653_8_gram523_run40 := by decide +kernel

private def box36653_8_gram523_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run40.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120))).map Grid.toRows)
private def box36653_8_gram523_run48 : Option (Grid 11) := box36653_8_gram523_run48Rows.map Grid.ofRows
private theorem box36653_8_gram523_run48_eq : (box36653_8_gram523_run40.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120)) = box36653_8_gram523_run48 := by decide +kernel

private def box36653_8_gram523_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run48.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a154546342636453))).map Grid.toRows)
private def box36653_8_gram523_run56 : Option (Grid 11) := box36653_8_gram523_run56Rows.map Grid.ofRows
private theorem box36653_8_gram523_run56_eq : (box36653_8_gram523_run48.bind (run row36653Orientation.signs 8 0x32103265216553a421a43164a254a154546342636453)) = box36653_8_gram523_run56 := by decide +kernel

private def box36653_8_gram523_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram523_run56.bind (run row36653Orientation.signs 3 0x321032652165))).map Grid.toRows)
private def box36653_8_gram523_run64 : Option (Grid 11) := box36653_8_gram523_run64Rows.map Grid.ofRows
private theorem box36653_8_gram523_run64_eq : (box36653_8_gram523_run56.bind (run row36653Orientation.signs 3 0x321032652165)) = box36653_8_gram523_run64 := by decide +kernel

private theorem box36653_8_gram523_run : box36653_8_gram522_left.bind (run row36653Orientation.signs 67 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430654360524051541042104385408365434051534054104385408365824051534054108210438540512150534053205410) = box36653_8_gram523_run64 :=
  run_from_eq row36653Orientation.signs 8 59 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430654360524051541042104385408365434051534054104385408365824051534054108210438540512150534053205410 box36653_8_gram523_run0_eq (run_from_eq row36653Orientation.signs 8 51 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a3544063605240515360436064306520541065844063605264306520541065844083605264306543605240515410421043854083654340515340541043854083658240515340 box36653_8_gram523_run8_eq (run_from_eq row36653Orientation.signs 8 43 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a35440636052405153604360643065205410658440636052643065205410658440836052643065436052405154104210438540836543 box36653_8_gram523_run16_eq (run_from_eq row36653Orientation.signs 8 35 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430 box36653_8_gram523_run24_eq (run_from_eq row36653Orientation.signs 8 27 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a3544063605240515360436064306520541065844063 box36653_8_gram523_run32_eq (run_from_eq row36653Orientation.signs 8 19 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a35440636052 box36653_8_gram523_run40_eq (run_from_eq row36653Orientation.signs 8 11 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120 box36653_8_gram523_run48_eq (run_from_eq row36653Orientation.signs 8 3 0x32103265216553a421a43164a254a154546342636453 box36653_8_gram523_run56_eq (box36653_8_gram523_run64_eq))))))))

def box36653_8_gram523 : Tree 11 := .close 67 0x32103265216553a421a43164a254a1545463426364536543a143614353603260314065206120541042866485438553a4a354406360524051536043606430652054106584406360526430652054106584408360526430654360524051541042104385408365434051534054104385408365824051534054108210438540512150534053205410
private theorem box36653_8_gram523_checked : box36653_8_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram522_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram523_run (by decide +kernel)

private def box36653_8_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram522_right.bind (run row36653Orientation.signs 8 0x5041548665846430652054104063605243856584645365435340541043854083405153405410438540515340652053205410))).map Grid.toRows)
private def box36653_8_gram524_run0 : Option (Grid 11) := box36653_8_gram524_run0Rows.map Grid.ofRows
private theorem box36653_8_gram524_run0_eq : (box36653_8_gram522_right.bind (run row36653Orientation.signs 8 0x5041548665846430652054104063605243856584645365435340541043854083405153405410438540515340652053205410)) = box36653_8_gram524_run0 := by decide +kernel

private def box36653_8_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram524_run0.bind (run row36653Orientation.signs 8 0x50415486658464306520541040636052438565846453654353405410438540834051))).map Grid.toRows)
private def box36653_8_gram524_run8 : Option (Grid 11) := box36653_8_gram524_run8Rows.map Grid.ofRows
private theorem box36653_8_gram524_run8_eq : (box36653_8_gram524_run0.bind (run row36653Orientation.signs 8 0x50415486658464306520541040636052438565846453654353405410438540834051)) = box36653_8_gram524_run8 := by decide +kernel

private def box36653_8_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram524_run8.bind (run row36653Orientation.signs 8 0x504154866584643065205410406360524385))).map Grid.toRows)
private def box36653_8_gram524_run16 : Option (Grid 11) := box36653_8_gram524_run16Rows.map Grid.ofRows
private theorem box36653_8_gram524_run16_eq : (box36653_8_gram524_run8.bind (run row36653Orientation.signs 8 0x504154866584643065205410406360524385)) = box36653_8_gram524_run16 := by decide +kernel

private def box36653_8_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram524_run16.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_8_gram524_run24 : Option (Grid 11) := box36653_8_gram524_run24Rows.map Grid.ofRows
private theorem box36653_8_gram524_run24_eq : (box36653_8_gram524_run16.bind (run row36653Orientation.signs 1 0x5041)) = box36653_8_gram524_run24 := by decide +kernel

private theorem box36653_8_gram524_run : box36653_8_gram522_right.bind (run row36653Orientation.signs 25 0x5041548665846430652054104063605243856584645365435340541043854083405153405410438540515340652053205410) = box36653_8_gram524_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5041548665846430652054104063605243856584645365435340541043854083405153405410438540515340652053205410 box36653_8_gram524_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x50415486658464306520541040636052438565846453654353405410438540834051 box36653_8_gram524_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504154866584643065205410406360524385 box36653_8_gram524_run16_eq (box36653_8_gram524_run24_eq)))

def box36653_8_gram524 : Tree 11 := .close 25 0x5041548665846430652054104063605243856584645365435340541043854083405153405410438540515340652053205410
private theorem box36653_8_gram524_checked : box36653_8_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram522_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram524_run (by decide +kernel)

def box36653_8_gram522 : Tree 11 := .split 2 0x53a8a285 0 5 (172840822932959) box36653_8_gram523 box36653_8_gram524
private theorem box36653_8_gram522_checked : box36653_8_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram516_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram522_run box36653_8_gram522_left_eq box36653_8_gram522_right_eq box36653_8_gram523_checked box36653_8_gram524_checked

def box36653_8_gram516 : Tree 11 := .split 7 0x4083438040515410408340516083 5 8 (-46612339976207) box36653_8_gram517 box36653_8_gram522
theorem box36653_8_gram516_checked : box36653_8_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram448_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram516_run box36653_8_gram516_left_eq box36653_8_gram516_right_eq box36653_8_gram517_checked box36653_8_gram522_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
