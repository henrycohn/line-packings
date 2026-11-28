module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds

/-! # Gram checks for row 30243 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_14_gram9_run : box30243_14_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_14_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_14_gram1_right

private def box30243_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram1_right 0 0 1 3 (84152602088570) false).map Grid.toRows)
private def box30243_14_gram9_left : Option (Grid 12) := box30243_14_gram9_leftRows.map Grid.ofRows
private theorem box30243_14_gram9_left_eq : splitChild? row30243Orientation.signs box30243_14_gram1_right 0 0 1 3 (84152602088570) false = box30243_14_gram9_left := by decide +kernel

private def box30243_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram1_right 0 0 1 3 (84152602088570) true).map Grid.toRows)
private def box30243_14_gram9_right : Option (Grid 12) := box30243_14_gram9_rightRows.map Grid.ofRows
private theorem box30243_14_gram9_right_eq : splitChild? row30243Orientation.signs box30243_14_gram1_right 0 0 1 3 (84152602088570) true = box30243_14_gram9_right := by decide +kernel

private def box30243_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram9_left.bind (run row30243Orientation.signs 2 0x71837153))).map Grid.toRows)
private def box30243_14_gram10_run0 : Option (Grid 12) := box30243_14_gram10_run0Rows.map Grid.ofRows
private theorem box30243_14_gram10_run0_eq : (box30243_14_gram9_left.bind (run row30243Orientation.signs 2 0x71837153)) = box30243_14_gram10_run0 := by decide +kernel

private theorem box30243_14_gram10_run : box30243_14_gram9_left.bind (run row30243Orientation.signs 2 0x71837153) = box30243_14_gram10_run0 :=
  box30243_14_gram10_run0_eq

private def box30243_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram10_run0 0 0 3 4 (39073231669356) false).map Grid.toRows)
private def box30243_14_gram10_left : Option (Grid 12) := box30243_14_gram10_leftRows.map Grid.ofRows
private theorem box30243_14_gram10_left_eq : splitChild? row30243Orientation.signs box30243_14_gram10_run0 0 0 3 4 (39073231669356) false = box30243_14_gram10_left := by decide +kernel

private def box30243_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram10_run0 0 0 3 4 (39073231669356) true).map Grid.toRows)
private def box30243_14_gram10_right : Option (Grid 12) := box30243_14_gram10_rightRows.map Grid.ofRows
private theorem box30243_14_gram10_right_eq : splitChild? row30243Orientation.signs box30243_14_gram10_run0 0 0 3 4 (39073231669356) true = box30243_14_gram10_right := by decide +kernel

private def box30243_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram10_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_14_gram11_run0 : Option (Grid 12) := box30243_14_gram11_run0Rows.map Grid.ofRows
private theorem box30243_14_gram11_run0_eq : (box30243_14_gram10_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_14_gram11_run0 := by decide +kernel

private theorem box30243_14_gram11_run : box30243_14_gram10_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_14_gram11_run0 :=
  box30243_14_gram11_run0_eq

private def box30243_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram11_run0 0 0 1 3 (56465482173640) false).map Grid.toRows)
private def box30243_14_gram11_left : Option (Grid 12) := box30243_14_gram11_leftRows.map Grid.ofRows
private theorem box30243_14_gram11_left_eq : splitChild? row30243Orientation.signs box30243_14_gram11_run0 0 0 1 3 (56465482173640) false = box30243_14_gram11_left := by decide +kernel

private def box30243_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram11_run0 0 0 1 3 (56465482173640) true).map Grid.toRows)
private def box30243_14_gram11_right : Option (Grid 12) := box30243_14_gram11_rightRows.map Grid.ofRows
private theorem box30243_14_gram11_right_eq : splitChild? row30243Orientation.signs box30243_14_gram11_run0 0 0 1 3 (56465482173640) true = box30243_14_gram11_right := by decide +kernel

private def box30243_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram11_left.bind (run row30243Orientation.signs 3 0x217081757153))).map Grid.toRows)
private def box30243_14_gram12_run0 : Option (Grid 12) := box30243_14_gram12_run0Rows.map Grid.ofRows
private theorem box30243_14_gram12_run0_eq : (box30243_14_gram11_left.bind (run row30243Orientation.signs 3 0x217081757153)) = box30243_14_gram12_run0 := by decide +kernel

private theorem box30243_14_gram12_run : box30243_14_gram11_left.bind (run row30243Orientation.signs 3 0x217081757153) = box30243_14_gram12_run0 :=
  box30243_14_gram12_run0_eq

private def box30243_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram12_run0 0 0 3 4 (22047612662041) false).map Grid.toRows)
private def box30243_14_gram12_left : Option (Grid 12) := box30243_14_gram12_leftRows.map Grid.ofRows
private theorem box30243_14_gram12_left_eq : splitChild? row30243Orientation.signs box30243_14_gram12_run0 0 0 3 4 (22047612662041) false = box30243_14_gram12_left := by decide +kernel

private def box30243_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram12_run0 0 0 3 4 (22047612662041) true).map Grid.toRows)
private def box30243_14_gram12_right : Option (Grid 12) := box30243_14_gram12_rightRows.map Grid.ofRows
private theorem box30243_14_gram12_right_eq : splitChild? row30243Orientation.signs box30243_14_gram12_run0 0 0 3 4 (22047612662041) true = box30243_14_gram12_right := by decide +kernel

private def box30243_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram12_left.bind (run row30243Orientation.signs 32 0x64ba9143a681938186316120a1869143614360439381863164ba91436143a681938186316120914360439381643164ba9143a68193819143612061a8b4979384a174a154845374536053504154314031))).map Grid.toRows)
private def box30243_14_gram13_run0 : Option (Grid 12) := box30243_14_gram13_run0Rows.map Grid.ofRows
private theorem box30243_14_gram13_run0_eq : (box30243_14_gram12_left.bind (run row30243Orientation.signs 32 0x64ba9143a681938186316120a1869143614360439381863164ba91436143a681938186316120914360439381643164ba9143a68193819143612061a8b4979384a174a154845374536053504154314031)) = box30243_14_gram13_run0 := by decide +kernel

private def box30243_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram13_run0.bind (run row30243Orientation.signs 8 0x64ba9143a681938186316120a1869143))).map Grid.toRows)
private def box30243_14_gram13_run32 : Option (Grid 12) := box30243_14_gram13_run32Rows.map Grid.ofRows
private theorem box30243_14_gram13_run32_eq : (box30243_14_gram13_run0.bind (run row30243Orientation.signs 8 0x64ba9143a681938186316120a1869143)) = box30243_14_gram13_run32 := by decide +kernel

private theorem box30243_14_gram13_run : box30243_14_gram12_left.bind (run row30243Orientation.signs 40 0x64ba9143a681938186316120a1869143614360439381863164ba91436143a681938186316120914360439381643164ba9143a68193819143612061a8b4979384a174a154845374536053504154314031) = box30243_14_gram13_run32 :=
  run_from_eq row30243Orientation.signs 32 8 0x64ba9143a681938186316120a1869143614360439381863164ba91436143a681938186316120914360439381643164ba9143a68193819143612061a8b4979384a174a154845374536053504154314031 box30243_14_gram13_run0_eq (box30243_14_gram13_run32_eq)

private def box30243_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram13_run32 0 0 1 3 (42621922216175) false).map Grid.toRows)
private def box30243_14_gram13_left : Option (Grid 12) := box30243_14_gram13_leftRows.map Grid.ofRows
private theorem box30243_14_gram13_left_eq : splitChild? row30243Orientation.signs box30243_14_gram13_run32 0 0 1 3 (42621922216175) false = box30243_14_gram13_left := by decide +kernel

private def box30243_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram13_run32 0 0 1 3 (42621922216175) true).map Grid.toRows)
private def box30243_14_gram13_right : Option (Grid 12) := box30243_14_gram13_rightRows.map Grid.ofRows
private theorem box30243_14_gram13_right_eq : splitChild? row30243Orientation.signs box30243_14_gram13_run32 0 0 1 3 (42621922216175) true = box30243_14_gram13_right := by decide +kernel

private def box30243_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram13_left.bind (run row30243Orientation.signs 32 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043615260526542a681938186316431423142702170612064ba61a8b4978175a1743254a154708374537153654391436043a6819381425150418631543180314031))).map Grid.toRows)
private def box30243_14_gram14_run0 : Option (Grid 12) := box30243_14_gram14_run0Rows.map Grid.ofRows
private theorem box30243_14_gram14_run0_eq : (box30243_14_gram13_left.bind (run row30243Orientation.signs 32 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043615260526542a681938186316431423142702170612064ba61a8b4978175a1743254a154708374537153654391436043a6819381425150418631543180314031)) = box30243_14_gram14_run0 := by decide +kernel

private def box30243_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram14_run0.bind (run row30243Orientation.signs 20 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043))).map Grid.toRows)
private def box30243_14_gram14_run32 : Option (Grid 12) := box30243_14_gram14_run32Rows.map Grid.ofRows
private theorem box30243_14_gram14_run32_eq : (box30243_14_gram14_run0.bind (run row30243Orientation.signs 20 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043)) = box30243_14_gram14_run32 := by decide +kernel

private theorem box30243_14_gram14_run : box30243_14_gram13_left.bind (run row30243Orientation.signs 52 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043615260526542a681938186316431423142702170612064ba61a8b4978175a1743254a154708374537153654391436043a6819381425150418631543180314031) = box30243_14_gram14_run32 :=
  run_from_eq row30243Orientation.signs 32 20 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043615260526542a681938186316431423142702170612064ba61a8b4978175a1743254a154708374537153654391436043a6819381425150418631543180314031 box30243_14_gram14_run0_eq (box30243_14_gram14_run32_eq)

def box30243_14_gram14 : Tree 12 := .close 52 0x6431612064baa6b9b4a9a9b660436052a981a681968196318631612064ba61a8a186654391436043615260526542a681938186316431423142702170612064ba61a8b4978175a1743254a154708374537153654391436043a6819381425150418631543180314031
private theorem box30243_14_gram14_checked : box30243_14_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram14_run (by decide +kernel)

private def box30243_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram13_right.bind (run row30243Orientation.signs 9 0x76a476537453764365436531643154316130))).map Grid.toRows)
private def box30243_14_gram15_run0 : Option (Grid 12) := box30243_14_gram15_run0Rows.map Grid.ofRows
private theorem box30243_14_gram15_run0_eq : (box30243_14_gram13_right.bind (run row30243Orientation.signs 9 0x76a476537453764365436531643154316130)) = box30243_14_gram15_run0 := by decide +kernel

private theorem box30243_14_gram15_run : box30243_14_gram13_right.bind (run row30243Orientation.signs 9 0x76a476537453764365436531643154316130) = box30243_14_gram15_run0 :=
  box30243_14_gram15_run0_eq

def box30243_14_gram15 : Tree 12 := .close 9 0x76a476537453764365436531643154316130
private theorem box30243_14_gram15_checked : box30243_14_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram15_run (by decide +kernel)

def box30243_14_gram13 : Tree 12 := .split 40 0x64ba9143a681938186316120a1869143614360439381863164ba91436143a681938186316120914360439381643164ba9143a68193819143612061a8b4979384a174a154845374536053504154314031 1 3 (42621922216175) box30243_14_gram14 box30243_14_gram15
private theorem box30243_14_gram13_checked : box30243_14_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram13_run box30243_14_gram13_left_eq box30243_14_gram13_right_eq box30243_14_gram14_checked box30243_14_gram15_checked

private def box30243_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram12_right.bind (run row30243Orientation.signs 26 0x914393819143938191439381914393819143938191439381a354914393819184a574a174a1548453745364536053504354314031))).map Grid.toRows)
private def box30243_14_gram16_run0 : Option (Grid 12) := box30243_14_gram16_run0Rows.map Grid.ofRows
private theorem box30243_14_gram16_run0_eq : (box30243_14_gram12_right.bind (run row30243Orientation.signs 26 0x914393819143938191439381914393819143938191439381a354914393819184a574a174a1548453745364536053504354314031)) = box30243_14_gram16_run0 := by decide +kernel

private theorem box30243_14_gram16_run : box30243_14_gram12_right.bind (run row30243Orientation.signs 26 0x914393819143938191439381914393819143938191439381a354914393819184a574a174a1548453745364536053504354314031) = box30243_14_gram16_run0 :=
  box30243_14_gram16_run0_eq

private def box30243_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram16_run0 0 0 1 3 (42621922216175) false).map Grid.toRows)
private def box30243_14_gram16_left : Option (Grid 12) := box30243_14_gram16_leftRows.map Grid.ofRows
private theorem box30243_14_gram16_left_eq : splitChild? row30243Orientation.signs box30243_14_gram16_run0 0 0 1 3 (42621922216175) false = box30243_14_gram16_left := by decide +kernel

private def box30243_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram16_run0 0 0 1 3 (42621922216175) true).map Grid.toRows)
private def box30243_14_gram16_right : Option (Grid 12) := box30243_14_gram16_rightRows.map Grid.ofRows
private theorem box30243_14_gram16_right_eq : splitChild? row30243Orientation.signs box30243_14_gram16_run0 0 0 1 3 (42621922216175) true = box30243_14_gram16_right := by decide +kernel

private def box30243_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram16_left.bind (run row30243Orientation.signs 32 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170612064ba61a8a35491436043a6819381a3417041863164ba61a8b4978175a574a1743254a1547453715360539143a68193814251504186316431543140316130))).map Grid.toRows)
private def box30243_14_gram17_run0 : Option (Grid 12) := box30243_14_gram17_run0Rows.map Grid.ofRows
private theorem box30243_14_gram17_run0_eq : (box30243_14_gram16_left.bind (run row30243Orientation.signs 32 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170612064ba61a8a35491436043a6819381a3417041863164ba61a8b4978175a574a1743254a1547453715360539143a68193814251504186316431543140316130)) = box30243_14_gram17_run0 := by decide +kernel

private def box30243_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram17_run0.bind (run row30243Orientation.signs 31 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170))).map Grid.toRows)
private def box30243_14_gram17_run32 : Option (Grid 12) := box30243_14_gram17_run32Rows.map Grid.ofRows
private theorem box30243_14_gram17_run32_eq : (box30243_14_gram17_run0.bind (run row30243Orientation.signs 31 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170)) = box30243_14_gram17_run32 := by decide +kernel

private theorem box30243_14_gram17_run : box30243_14_gram16_left.bind (run row30243Orientation.signs 63 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170612064ba61a8a35491436043a6819381a3417041863164ba61a8b4978175a574a1743254a1547453715360539143a68193814251504186316431543140316130) = box30243_14_gram17_run32 :=
  run_from_eq row30243Orientation.signs 32 31 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170612064ba61a8a35491436043a6819381a3417041863164ba61a8b4978175a574a1743254a1547453715360539143a68193814251504186316431543140316130 box30243_14_gram17_run0_eq (box30243_14_gram17_run32_eq)

def box30243_14_gram17 : Tree 12 := .close 63 0xa198a197a9b6a6737653764365436542963164314231612096ba64baa6b9a9b6a3543254a973a5736543914360439781a681938196318631423142702170612064ba61a8a35491436043a6819381a3417041863164ba61a8b4978175a574a1743254a1547453715360539143a68193814251504186316431543140316130
private theorem box30243_14_gram17_checked : box30243_14_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram17_run (by decide +kernel)

private def box30243_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram16_right.bind (run row30243Orientation.signs 32 0xa9b6a6737653a9819681a381a3416531a870613096baa9b6a186a0868175a174a074a054a67396738673a06370637653745371537643914380436043a9819381a341653164315431803140316130))).map Grid.toRows)
private def box30243_14_gram18_run0 : Option (Grid 12) := box30243_14_gram18_run0Rows.map Grid.ofRows
private theorem box30243_14_gram18_run0_eq : (box30243_14_gram16_right.bind (run row30243Orientation.signs 32 0xa9b6a6737653a9819681a381a3416531a870613096baa9b6a186a0868175a174a074a054a67396738673a06370637653745371537643914380436043a9819381a341653164315431803140316130)) = box30243_14_gram18_run0 := by decide +kernel

private def box30243_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram18_run0.bind (run row30243Orientation.signs 7 0xa9b6a6737653a9819681a381a341))).map Grid.toRows)
private def box30243_14_gram18_run32 : Option (Grid 12) := box30243_14_gram18_run32Rows.map Grid.ofRows
private theorem box30243_14_gram18_run32_eq : (box30243_14_gram18_run0.bind (run row30243Orientation.signs 7 0xa9b6a6737653a9819681a381a341)) = box30243_14_gram18_run32 := by decide +kernel

private theorem box30243_14_gram18_run : box30243_14_gram16_right.bind (run row30243Orientation.signs 39 0xa9b6a6737653a9819681a381a3416531a870613096baa9b6a186a0868175a174a074a054a67396738673a06370637653745371537643914380436043a9819381a341653164315431803140316130) = box30243_14_gram18_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0xa9b6a6737653a9819681a381a3416531a870613096baa9b6a186a0868175a174a074a054a67396738673a06370637653745371537643914380436043a9819381a341653164315431803140316130 box30243_14_gram18_run0_eq (box30243_14_gram18_run32_eq)

def box30243_14_gram18 : Tree 12 := .close 39 0xa9b6a6737653a9819681a381a3416531a870613096baa9b6a186a0868175a174a074a054a67396738673a06370637653745371537643914380436043a9819381a341653164315431803140316130
private theorem box30243_14_gram18_checked : box30243_14_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram18_run (by decide +kernel)

def box30243_14_gram16 : Tree 12 := .split 26 0x914393819143938191439381914393819143938191439381a354914393819184a574a174a1548453745364536053504354314031 1 3 (42621922216175) box30243_14_gram17 box30243_14_gram18
private theorem box30243_14_gram16_checked : box30243_14_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram16_run box30243_14_gram16_left_eq box30243_14_gram16_right_eq box30243_14_gram17_checked box30243_14_gram18_checked

def box30243_14_gram12 : Tree 12 := .split 3 0x217081757153 3 4 (22047612662041) box30243_14_gram13 box30243_14_gram16
private theorem box30243_14_gram12_checked : box30243_14_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram12_run box30243_14_gram12_left_eq box30243_14_gram12_right_eq box30243_14_gram13_checked box30243_14_gram16_checked

private def box30243_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram11_right.bind (run row30243Orientation.signs 32 0x71a47163745361435461436164baa186b4768175317571a4a184a67386737653a34165316431613064bab497b786a186a3768175a684a17460838673765384537453645371536153a68176816531543180316130))).map Grid.toRows)
private def box30243_14_gram19_run0 : Option (Grid 12) := box30243_14_gram19_run0Rows.map Grid.ofRows
private theorem box30243_14_gram19_run0_eq : (box30243_14_gram11_right.bind (run row30243Orientation.signs 32 0x71a47163745361435461436164baa186b4768175317571a4a184a67386737653a34165316431613064bab497b786a186a3768175a684a17460838673765384537453645371536153a68176816531543180316130)) = box30243_14_gram19_run0 := by decide +kernel

private def box30243_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram19_run0.bind (run row30243Orientation.signs 10 0x71a47163745361435461436164baa186b4768175))).map Grid.toRows)
private def box30243_14_gram19_run32 : Option (Grid 12) := box30243_14_gram19_run32Rows.map Grid.ofRows
private theorem box30243_14_gram19_run32_eq : (box30243_14_gram19_run0.bind (run row30243Orientation.signs 10 0x71a47163745361435461436164baa186b4768175)) = box30243_14_gram19_run32 := by decide +kernel

private theorem box30243_14_gram19_run : box30243_14_gram11_right.bind (run row30243Orientation.signs 42 0x71a47163745361435461436164baa186b4768175317571a4a184a67386737653a34165316431613064bab497b786a186a3768175a684a17460838673765384537453645371536153a68176816531543180316130) = box30243_14_gram19_run32 :=
  run_from_eq row30243Orientation.signs 32 10 0x71a47163745361435461436164baa186b4768175317571a4a184a67386737653a34165316431613064bab497b786a186a3768175a684a17460838673765384537453645371536153a68176816531543180316130 box30243_14_gram19_run0_eq (box30243_14_gram19_run32_eq)

def box30243_14_gram19 : Tree 12 := .close 42 0x71a47163745361435461436164baa186b4768175317571a4a184a67386737653a34165316431613064bab497b786a186a3768175a684a17460838673765384537453645371536153a68176816531543180316130
private theorem box30243_14_gram19_checked : box30243_14_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram19_run (by decide +kernel)

def box30243_14_gram11 : Tree 12 := .split 2 0x64304031 1 3 (56465482173640) box30243_14_gram12 box30243_14_gram19
private theorem box30243_14_gram11_checked : box30243_14_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram11_run box30243_14_gram11_left_eq box30243_14_gram11_right_eq box30243_14_gram12_checked box30243_14_gram19_checked

private def box30243_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram10_right.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_14_gram20_run0 : Option (Grid 12) := box30243_14_gram20_run0Rows.map Grid.ofRows
private theorem box30243_14_gram20_run0_eq : (box30243_14_gram10_right.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_14_gram20_run0 := by decide +kernel

private theorem box30243_14_gram20_run : box30243_14_gram10_right.bind (run row30243Orientation.signs 2 0x64304031) = box30243_14_gram20_run0 :=
  box30243_14_gram20_run0_eq

private def box30243_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram20_run0 0 0 1 3 (56465482173640) false).map Grid.toRows)
private def box30243_14_gram20_left : Option (Grid 12) := box30243_14_gram20_leftRows.map Grid.ofRows
private theorem box30243_14_gram20_left_eq : splitChild? row30243Orientation.signs box30243_14_gram20_run0 0 0 1 3 (56465482173640) false = box30243_14_gram20_left := by decide +kernel

private def box30243_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram20_run0 0 0 1 3 (56465482173640) true).map Grid.toRows)
private def box30243_14_gram20_right : Option (Grid 12) := box30243_14_gram20_rightRows.map Grid.ofRows
private theorem box30243_14_gram20_right_eq : splitChild? row30243Orientation.signs box30243_14_gram20_run0 0 0 1 3 (56465482173640) true = box30243_14_gram20_right := by decide +kernel

private def box30243_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram20_left.bind (run row30243Orientation.signs 6 0x643081759184845371534031))).map Grid.toRows)
private def box30243_14_gram21_run0 : Option (Grid 12) := box30243_14_gram21_run0Rows.map Grid.ofRows
private theorem box30243_14_gram21_run0_eq : (box30243_14_gram20_left.bind (run row30243Orientation.signs 6 0x643081759184845371534031)) = box30243_14_gram21_run0 := by decide +kernel

private theorem box30243_14_gram21_run : box30243_14_gram20_left.bind (run row30243Orientation.signs 6 0x643081759184845371534031) = box30243_14_gram21_run0 :=
  box30243_14_gram21_run0_eq

private def box30243_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram21_run0 0 0 3 4 (56098850676671) false).map Grid.toRows)
private def box30243_14_gram21_left : Option (Grid 12) := box30243_14_gram21_leftRows.map Grid.ofRows
private theorem box30243_14_gram21_left_eq : splitChild? row30243Orientation.signs box30243_14_gram21_run0 0 0 3 4 (56098850676671) false = box30243_14_gram21_left := by decide +kernel

private def box30243_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram21_run0 0 0 3 4 (56098850676671) true).map Grid.toRows)
private def box30243_14_gram21_right : Option (Grid 12) := box30243_14_gram21_rightRows.map Grid.ofRows
private theorem box30243_14_gram21_right_eq : splitChild? row30243Orientation.signs box30243_14_gram21_run0 0 0 3 4 (56098850676671) true = box30243_14_gram21_right := by decide +kernel

private def box30243_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram21_left.bind (run row30243Orientation.signs 11 0x91439381914393819143938191439381914393812170))).map Grid.toRows)
private def box30243_14_gram22_run0 : Option (Grid 12) := box30243_14_gram22_run0Rows.map Grid.ofRows
private theorem box30243_14_gram22_run0_eq : (box30243_14_gram21_left.bind (run row30243Orientation.signs 11 0x91439381914393819143938191439381914393812170)) = box30243_14_gram22_run0 := by decide +kernel

private theorem box30243_14_gram22_run : box30243_14_gram21_left.bind (run row30243Orientation.signs 11 0x91439381914393819143938191439381914393812170) = box30243_14_gram22_run0 :=
  box30243_14_gram22_run0_eq

private def box30243_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram22_run0 0 0 1 3 (42621922216175) false).map Grid.toRows)
private def box30243_14_gram22_left : Option (Grid 12) := box30243_14_gram22_leftRows.map Grid.ofRows
private theorem box30243_14_gram22_left_eq : splitChild? row30243Orientation.signs box30243_14_gram22_run0 0 0 1 3 (42621922216175) false = box30243_14_gram22_left := by decide +kernel

private def box30243_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram22_run0 0 0 1 3 (42621922216175) true).map Grid.toRows)
private def box30243_14_gram22_right : Option (Grid 12) := box30243_14_gram22_rightRows.map Grid.ofRows
private theorem box30243_14_gram22_right_eq : splitChild? row30243Orientation.signs box30243_14_gram22_run0 0 0 1 3 (42621922216175) true = box30243_14_gram22_right := by decide +kernel

private def box30243_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram22_left.bind (run row30243Orientation.signs 32 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093a973605391439781938196315087a354709391439781a681938190818631903180314210b4a88175a574a1748453745371536543914393816431543140316130))).map Grid.toRows)
private def box30243_14_gram23_run0 : Option (Grid 12) := box30243_14_gram23_run0Rows.map Grid.ofRows
private theorem box30243_14_gram23_run0_eq : (box30243_14_gram22_left.bind (run row30243Orientation.signs 32 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093a973605391439781938196315087a354709391439781a681938190818631903180314210b4a88175a574a1748453745371536543914393816431543140316130)) = box30243_14_gram23_run0 := by decide +kernel

private def box30243_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram23_run0.bind (run row30243Orientation.signs 29 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093))).map Grid.toRows)
private def box30243_14_gram23_run32 : Option (Grid 12) := box30243_14_gram23_run32Rows.map Grid.ofRows
private theorem box30243_14_gram23_run32_eq : (box30243_14_gram23_run0.bind (run row30243Orientation.signs 29 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093)) = box30243_14_gram23_run32 := by decide +kernel

private theorem box30243_14_gram23_run : box30243_14_gram22_left.bind (run row30243Orientation.signs 61 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093a973605391439781938196315087a354709391439781a681938190818631903180314210b4a88175a574a1748453745371536543914393816431543140316130) = box30243_14_gram23_run32 :=
  run_from_eq row30243Orientation.signs 32 29 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093a973605391439781938196315087a354709391439781a681938190818631903180314210b4a88175a574a1748453745371536543914393816431543140316130 box30243_14_gram23_run0_eq (box30243_14_gram23_run32_eq)

def box30243_14_gram23 : Tree 12 := .close 61 0xa6737653764365436542a3416431427064baa6b9b4a9a9b6a186a68196318631612096baa6b961a8a9b6604393819631a6b964b9a9b6a9747093a973605391439781938196315087a354709391439781a681938190818631903180314210b4a88175a574a1748453745371536543914393816431543140316130
private theorem box30243_14_gram23_checked : box30243_14_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram23_run (by decide +kernel)

private def box30243_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram22_right.bind (run row30243Orientation.signs 32 0xa097a9b6a0869673706376539781a68193816081a0416531903180316130a1868175a174608386737653745371536153914390438043768193816531543140316130))).map Grid.toRows)
private def box30243_14_gram24_run0 : Option (Grid 12) := box30243_14_gram24_run0Rows.map Grid.ofRows
private theorem box30243_14_gram24_run0_eq : (box30243_14_gram22_right.bind (run row30243Orientation.signs 32 0xa097a9b6a0869673706376539781a68193816081a0416531903180316130a1868175a174608386737653745371536153914390438043768193816531543140316130)) = box30243_14_gram24_run0 := by decide +kernel

private def box30243_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram24_run0.bind (run row30243Orientation.signs 1 0xa097))).map Grid.toRows)
private def box30243_14_gram24_run32 : Option (Grid 12) := box30243_14_gram24_run32Rows.map Grid.ofRows
private theorem box30243_14_gram24_run32_eq : (box30243_14_gram24_run0.bind (run row30243Orientation.signs 1 0xa097)) = box30243_14_gram24_run32 := by decide +kernel

private theorem box30243_14_gram24_run : box30243_14_gram22_right.bind (run row30243Orientation.signs 33 0xa097a9b6a0869673706376539781a68193816081a0416531903180316130a1868175a174608386737653745371536153914390438043768193816531543140316130) = box30243_14_gram24_run32 :=
  run_from_eq row30243Orientation.signs 32 1 0xa097a9b6a0869673706376539781a68193816081a0416531903180316130a1868175a174608386737653745371536153914390438043768193816531543140316130 box30243_14_gram24_run0_eq (box30243_14_gram24_run32_eq)

def box30243_14_gram24 : Tree 12 := .close 33 0xa097a9b6a0869673706376539781a68193816081a0416531903180316130a1868175a174608386737653745371536153914390438043768193816531543140316130
private theorem box30243_14_gram24_checked : box30243_14_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram24_run (by decide +kernel)

def box30243_14_gram22 : Tree 12 := .split 11 0x91439381914393819143938191439381914393812170 1 3 (42621922216175) box30243_14_gram23 box30243_14_gram24
private theorem box30243_14_gram22_checked : box30243_14_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram22_run box30243_14_gram22_left_eq box30243_14_gram22_right_eq box30243_14_gram23_checked box30243_14_gram24_checked

private def box30243_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram21_right.bind (run row30243Orientation.signs 16 0x938191439381914393819143938191439381a154645360539143504393815431))).map Grid.toRows)
private def box30243_14_gram25_run0 : Option (Grid 12) := box30243_14_gram25_run0Rows.map Grid.ofRows
private theorem box30243_14_gram25_run0_eq : (box30243_14_gram21_right.bind (run row30243Orientation.signs 16 0x938191439381914393819143938191439381a154645360539143504393815431)) = box30243_14_gram25_run0 := by decide +kernel

private theorem box30243_14_gram25_run : box30243_14_gram21_right.bind (run row30243Orientation.signs 16 0x938191439381914393819143938191439381a154645360539143504393815431) = box30243_14_gram25_run0 :=
  box30243_14_gram25_run0_eq

private def box30243_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram25_run0 0 0 1 3 (42621922216175) false).map Grid.toRows)
private def box30243_14_gram25_left : Option (Grid 12) := box30243_14_gram25_leftRows.map Grid.ofRows
private theorem box30243_14_gram25_left_eq : splitChild? row30243Orientation.signs box30243_14_gram25_run0 0 0 1 3 (42621922216175) false = box30243_14_gram25_left := by decide +kernel

private def box30243_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram25_run0 0 0 1 3 (42621922216175) true).map Grid.toRows)
private def box30243_14_gram25_right : Option (Grid 12) := box30243_14_gram25_rightRows.map Grid.ofRows
private theorem box30243_14_gram25_right_eq : splitChild? row30243Orientation.signs box30243_14_gram25_run0 0 0 1 3 (42621922216175) true = box30243_14_gram25_right := by decide +kernel

private def box30243_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram25_left.bind (run row30243Orientation.signs 30 0x9631953164b960538491978193819631508770939143978193819143938180312170b4a88175a1748453745371539143904393816431543190316130))).map Grid.toRows)
private def box30243_14_gram26_run0 : Option (Grid 12) := box30243_14_gram26_run0Rows.map Grid.ofRows
private theorem box30243_14_gram26_run0_eq : (box30243_14_gram25_left.bind (run row30243Orientation.signs 30 0x9631953164b960538491978193819631508770939143978193819143938180312170b4a88175a1748453745371539143904393816431543190316130)) = box30243_14_gram26_run0 := by decide +kernel

private theorem box30243_14_gram26_run : box30243_14_gram25_left.bind (run row30243Orientation.signs 30 0x9631953164b960538491978193819631508770939143978193819143938180312170b4a88175a1748453745371539143904393816431543190316130) = box30243_14_gram26_run0 :=
  box30243_14_gram26_run0_eq

private def box30243_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram26_run0 0 0 3 4 (64611660180328) false).map Grid.toRows)
private def box30243_14_gram26_left : Option (Grid 12) := box30243_14_gram26_leftRows.map Grid.ofRows
private theorem box30243_14_gram26_left_eq : splitChild? row30243Orientation.signs box30243_14_gram26_run0 0 0 3 4 (64611660180328) false = box30243_14_gram26_left := by decide +kernel

private def box30243_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram26_run0 0 0 3 4 (64611660180328) true).map Grid.toRows)
private def box30243_14_gram26_right : Option (Grid 12) := box30243_14_gram26_rightRows.map Grid.ofRows
private theorem box30243_14_gram26_right_eq : splitChild? row30243Orientation.signs box30243_14_gram26_run0 0 0 3 4 (64611660180328) true = box30243_14_gram26_right := by decide +kernel

private def box30243_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram26_left.bind (run row30243Orientation.signs 22 0x96baa6b9a9b6a974a681963186316120a6b99785a984a974a174a97384537453954391436043a34154314031))).map Grid.toRows)
private def box30243_14_gram27_run0 : Option (Grid 12) := box30243_14_gram27_run0Rows.map Grid.ofRows
private theorem box30243_14_gram27_run0_eq : (box30243_14_gram26_left.bind (run row30243Orientation.signs 22 0x96baa6b9a9b6a974a681963186316120a6b99785a984a974a174a97384537453954391436043a34154314031)) = box30243_14_gram27_run0 := by decide +kernel

private theorem box30243_14_gram27_run : box30243_14_gram26_left.bind (run row30243Orientation.signs 22 0x96baa6b9a9b6a974a681963186316120a6b99785a984a974a174a97384537453954391436043a34154314031) = box30243_14_gram27_run0 :=
  box30243_14_gram27_run0_eq

def box30243_14_gram27 : Tree 12 := .close 22 0x96baa6b9a9b6a974a681963186316120a6b99785a984a974a174a97384537453954391436043a34154314031
private theorem box30243_14_gram27_checked : box30243_14_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram27_run (by decide +kernel)

private def box30243_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram26_right.bind (run row30243Orientation.signs 32 0xa397a9b69785a394a653954365429381963195314270612096ba64baa6b9a394a984a974a574709374839143904360438491a981a6819381963186316120421064b9b4a89785a1747483845374539543654391436043904154314031))).map Grid.toRows)
private def box30243_14_gram28_run0 : Option (Grid 12) := box30243_14_gram28_run0Rows.map Grid.ofRows
private theorem box30243_14_gram28_run0_eq : (box30243_14_gram26_right.bind (run row30243Orientation.signs 32 0xa397a9b69785a394a653954365429381963195314270612096ba64baa6b9a394a984a974a574709374839143904360438491a981a6819381963186316120421064b9b4a89785a1747483845374539543654391436043904154314031)) = box30243_14_gram28_run0 := by decide +kernel

private def box30243_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram28_run0.bind (run row30243Orientation.signs 14 0xa397a9b69785a394a653954365429381963195314270612096ba64ba))).map Grid.toRows)
private def box30243_14_gram28_run32 : Option (Grid 12) := box30243_14_gram28_run32Rows.map Grid.ofRows
private theorem box30243_14_gram28_run32_eq : (box30243_14_gram28_run0.bind (run row30243Orientation.signs 14 0xa397a9b69785a394a653954365429381963195314270612096ba64ba)) = box30243_14_gram28_run32 := by decide +kernel

private theorem box30243_14_gram28_run : box30243_14_gram26_right.bind (run row30243Orientation.signs 46 0xa397a9b69785a394a653954365429381963195314270612096ba64baa6b9a394a984a974a574709374839143904360438491a981a6819381963186316120421064b9b4a89785a1747483845374539543654391436043904154314031) = box30243_14_gram28_run32 :=
  run_from_eq row30243Orientation.signs 32 14 0xa397a9b69785a394a653954365429381963195314270612096ba64baa6b9a394a984a974a574709374839143904360438491a981a6819381963186316120421064b9b4a89785a1747483845374539543654391436043904154314031 box30243_14_gram28_run0_eq (box30243_14_gram28_run32_eq)

def box30243_14_gram28 : Tree 12 := .close 46 0xa397a9b69785a394a653954365429381963195314270612096ba64baa6b9a394a984a974a574709374839143904360438491a981a6819381963186316120421064b9b4a89785a1747483845374539543654391436043904154314031
private theorem box30243_14_gram28_checked : box30243_14_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram28_run (by decide +kernel)

def box30243_14_gram26 : Tree 12 := .split 30 0x9631953164b960538491978193819631508770939143978193819143938180312170b4a88175a1748453745371539143904393816431543190316130 3 4 (64611660180328) box30243_14_gram27 box30243_14_gram28
private theorem box30243_14_gram26_checked : box30243_14_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram26_run box30243_14_gram26_left_eq box30243_14_gram26_right_eq box30243_14_gram27_checked box30243_14_gram28_checked

private def box30243_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram25_right.bind (run row30243Orientation.signs 32 0x64baa6b9b4a9a9b6967376539781a681938165316431a9706130a186a08697858175a174a07486737063765374537153615376439543914390436043a68193816081a04195316531643154319031803140316130))).map Grid.toRows)
private def box30243_14_gram29_run0 : Option (Grid 12) := box30243_14_gram29_run0Rows.map Grid.ofRows
private theorem box30243_14_gram29_run0_eq : (box30243_14_gram25_right.bind (run row30243Orientation.signs 32 0x64baa6b9b4a9a9b6967376539781a681938165316431a9706130a186a08697858175a174a07486737063765374537153615376439543914390436043a68193816081a04195316531643154319031803140316130)) = box30243_14_gram29_run0 := by decide +kernel

private def box30243_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram29_run0.bind (run row30243Orientation.signs 10 0x64baa6b9b4a9a9b6967376539781a68193816531))).map Grid.toRows)
private def box30243_14_gram29_run32 : Option (Grid 12) := box30243_14_gram29_run32Rows.map Grid.ofRows
private theorem box30243_14_gram29_run32_eq : (box30243_14_gram29_run0.bind (run row30243Orientation.signs 10 0x64baa6b9b4a9a9b6967376539781a68193816531)) = box30243_14_gram29_run32 := by decide +kernel

private theorem box30243_14_gram29_run : box30243_14_gram25_right.bind (run row30243Orientation.signs 42 0x64baa6b9b4a9a9b6967376539781a681938165316431a9706130a186a08697858175a174a07486737063765374537153615376439543914390436043a68193816081a04195316531643154319031803140316130) = box30243_14_gram29_run32 :=
  run_from_eq row30243Orientation.signs 32 10 0x64baa6b9b4a9a9b6967376539781a681938165316431a9706130a186a08697858175a174a07486737063765374537153615376439543914390436043a68193816081a04195316531643154319031803140316130 box30243_14_gram29_run0_eq (box30243_14_gram29_run32_eq)

def box30243_14_gram29 : Tree 12 := .close 42 0x64baa6b9b4a9a9b6967376539781a681938165316431a9706130a186a08697858175a174a07486737063765374537153615376439543914390436043a68193816081a04195316531643154319031803140316130
private theorem box30243_14_gram29_checked : box30243_14_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram29_run (by decide +kernel)

def box30243_14_gram25 : Tree 12 := .split 16 0x938191439381914393819143938191439381a154645360539143504393815431 1 3 (42621922216175) box30243_14_gram26 box30243_14_gram29
private theorem box30243_14_gram25_checked : box30243_14_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram25_run box30243_14_gram25_left_eq box30243_14_gram25_right_eq box30243_14_gram26_checked box30243_14_gram29_checked

def box30243_14_gram21 : Tree 12 := .split 6 0x643081759184845371534031 3 4 (56098850676671) box30243_14_gram22 box30243_14_gram25
private theorem box30243_14_gram21_checked : box30243_14_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram21_run box30243_14_gram21_left_eq box30243_14_gram21_right_eq box30243_14_gram22_checked box30243_14_gram25_checked

private def box30243_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram20_right.bind (run row30243Orientation.signs 25 0xb786a186b47686737653a681653164316130b497817571638653765374536453715361536053504376816531543140316130))).map Grid.toRows)
private def box30243_14_gram30_run0 : Option (Grid 12) := box30243_14_gram30_run0Rows.map Grid.ofRows
private theorem box30243_14_gram30_run0_eq : (box30243_14_gram20_right.bind (run row30243Orientation.signs 25 0xb786a186b47686737653a681653164316130b497817571638653765374536453715361536053504376816531543140316130)) = box30243_14_gram30_run0 := by decide +kernel

private theorem box30243_14_gram30_run : box30243_14_gram20_right.bind (run row30243Orientation.signs 25 0xb786a186b47686737653a681653164316130b497817571638653765374536453715361536053504376816531543140316130) = box30243_14_gram30_run0 :=
  box30243_14_gram30_run0_eq

private def box30243_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram30_run0 0 0 3 4 (56098850676671) false).map Grid.toRows)
private def box30243_14_gram30_left : Option (Grid 12) := box30243_14_gram30_leftRows.map Grid.ofRows
private theorem box30243_14_gram30_left_eq : splitChild? row30243Orientation.signs box30243_14_gram30_run0 0 0 3 4 (56098850676671) false = box30243_14_gram30_left := by decide +kernel

private def box30243_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram30_run0 0 0 3 4 (56098850676671) true).map Grid.toRows)
private def box30243_14_gram30_right : Option (Grid 12) := box30243_14_gram30_rightRows.map Grid.ofRows
private theorem box30243_14_gram30_right_eq : splitChild? row30243Orientation.signs box30243_14_gram30_run0 0 0 3 4 (56098850676671) true = box30243_14_gram30_right := by decide +kernel

private def box30243_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram30_left.bind (run row30243Orientation.signs 11 0x86b99681b8618175b1a471a49184a174845374535431))).map Grid.toRows)
private def box30243_14_gram31_run0 : Option (Grid 12) := box30243_14_gram31_run0Rows.map Grid.ofRows
private theorem box30243_14_gram31_run0_eq : (box30243_14_gram30_left.bind (run row30243Orientation.signs 11 0x86b99681b8618175b1a471a49184a174845374535431)) = box30243_14_gram31_run0 := by decide +kernel

private theorem box30243_14_gram31_run : box30243_14_gram30_left.bind (run row30243Orientation.signs 11 0x86b99681b8618175b1a471a49184a174845374535431) = box30243_14_gram31_run0 :=
  box30243_14_gram31_run0_eq

def box30243_14_gram31 : Tree 12 := .close 11 0x86b99681b8618175b1a471a49184a174845374535431
private theorem box30243_14_gram31_checked : box30243_14_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram31_run (by decide +kernel)

private def box30243_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram30_right.bind (run row30243Orientation.signs 13 0x86b99681b861b1a491439381b4769384a1748453745364535431))).map Grid.toRows)
private def box30243_14_gram32_run0 : Option (Grid 12) := box30243_14_gram32_run0Rows.map Grid.ofRows
private theorem box30243_14_gram32_run0_eq : (box30243_14_gram30_right.bind (run row30243Orientation.signs 13 0x86b99681b861b1a491439381b4769384a1748453745364535431)) = box30243_14_gram32_run0 := by decide +kernel

private theorem box30243_14_gram32_run : box30243_14_gram30_right.bind (run row30243Orientation.signs 13 0x86b99681b861b1a491439381b4769384a1748453745364535431) = box30243_14_gram32_run0 :=
  box30243_14_gram32_run0_eq

def box30243_14_gram32 : Tree 12 := .close 13 0x86b99681b861b1a491439381b4769384a1748453745364535431
private theorem box30243_14_gram32_checked : box30243_14_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram32_run (by decide +kernel)

def box30243_14_gram30 : Tree 12 := .split 25 0xb786a186b47686737653a681653164316130b497817571638653765374536453715361536053504376816531543140316130 3 4 (56098850676671) box30243_14_gram31 box30243_14_gram32
private theorem box30243_14_gram30_checked : box30243_14_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram30_run box30243_14_gram30_left_eq box30243_14_gram30_right_eq box30243_14_gram31_checked box30243_14_gram32_checked

def box30243_14_gram20 : Tree 12 := .split 2 0x64304031 1 3 (56465482173640) box30243_14_gram21 box30243_14_gram30
private theorem box30243_14_gram20_checked : box30243_14_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram20_run box30243_14_gram20_left_eq box30243_14_gram20_right_eq box30243_14_gram21_checked box30243_14_gram30_checked

def box30243_14_gram10 : Tree 12 := .split 2 0x71837153 3 4 (39073231669356) box30243_14_gram11 box30243_14_gram20
private theorem box30243_14_gram10_checked : box30243_14_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram10_run box30243_14_gram10_left_eq box30243_14_gram10_right_eq box30243_14_gram11_checked box30243_14_gram20_checked

private def box30243_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram9_right.bind (run row30243Orientation.signs 2 0x61536130))).map Grid.toRows)
private def box30243_14_gram33_run0 : Option (Grid 12) := box30243_14_gram33_run0Rows.map Grid.ofRows
private theorem box30243_14_gram33_run0_eq : (box30243_14_gram9_right.bind (run row30243Orientation.signs 2 0x61536130)) = box30243_14_gram33_run0 := by decide +kernel

private theorem box30243_14_gram33_run : box30243_14_gram9_right.bind (run row30243Orientation.signs 2 0x61536130) = box30243_14_gram33_run0 :=
  box30243_14_gram33_run0_eq

def box30243_14_gram33 : Tree 12 := .close 2 0x61536130
private theorem box30243_14_gram33_checked : box30243_14_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram33_run (by decide +kernel)

def box30243_14_gram9 : Tree 12 := .split 0 0x0 1 3 (84152602088570) box30243_14_gram10 box30243_14_gram33
theorem box30243_14_gram9_checked : box30243_14_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram9_run box30243_14_gram9_left_eq box30243_14_gram9_right_eq box30243_14_gram10_checked box30243_14_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
