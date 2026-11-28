module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18976_8_start : Option (Grid 12) := box18976_8_startRows.map Grid.ofRows
private theorem box18976_8_start_eq : (some (angleStart row18976Pattern row18976Cuts (206743370393976, 207112806300908))) = box18976_8_start := by decide +kernel

private def box18976_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_start.bind (run row18976Orientation.signs 4 0x2130321021533210))).map Grid.toRows)
private def box18976_8_gram0_run0 : Option (Grid 12) := box18976_8_gram0_run0Rows.map Grid.ofRows
private theorem box18976_8_gram0_run0_eq : (box18976_8_start.bind (run row18976Orientation.signs 4 0x2130321021533210)) = box18976_8_gram0_run0 := by decide +kernel

private theorem box18976_8_gram0_run : box18976_8_start.bind (run row18976Orientation.signs 4 0x2130321021533210) = box18976_8_gram0_run0 :=
  box18976_8_gram0_run0_eq

private def box18976_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram0_run0 0 0 4 5 (116833522949415) false).map Grid.toRows)
private def box18976_8_gram0_left : Option (Grid 12) := box18976_8_gram0_leftRows.map Grid.ofRows
private theorem box18976_8_gram0_left_eq : splitChild? row18976Orientation.signs box18976_8_gram0_run0 0 0 4 5 (116833522949415) false = box18976_8_gram0_left := by decide +kernel

private def box18976_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram0_run0 0 0 4 5 (116833522949415) true).map Grid.toRows)
private def box18976_8_gram0_right : Option (Grid 12) := box18976_8_gram0_rightRows.map Grid.ofRows
private theorem box18976_8_gram0_right_eq : splitChild? row18976Orientation.signs box18976_8_gram0_run0 0 0 4 5 (116833522949415) true = box18976_8_gram0_right := by decide +kernel

private def box18976_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram0_left.bind (run row18976Orientation.signs 17 0x21303210215365326032213032102153213032102153213032102153435142103210))).map Grid.toRows)
private def box18976_8_gram1_run0 : Option (Grid 12) := box18976_8_gram1_run0Rows.map Grid.ofRows
private theorem box18976_8_gram1_run0_eq : (box18976_8_gram0_left.bind (run row18976Orientation.signs 17 0x21303210215365326032213032102153213032102153213032102153435142103210)) = box18976_8_gram1_run0 := by decide +kernel

private theorem box18976_8_gram1_run : box18976_8_gram0_left.bind (run row18976Orientation.signs 17 0x21303210215365326032213032102153213032102153213032102153435142103210) = box18976_8_gram1_run0 :=
  box18976_8_gram1_run0_eq

private def box18976_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram1_run0 0 0 3 4 (142153186318984) false).map Grid.toRows)
private def box18976_8_gram1_left : Option (Grid 12) := box18976_8_gram1_leftRows.map Grid.ofRows
private theorem box18976_8_gram1_left_eq : splitChild? row18976Orientation.signs box18976_8_gram1_run0 0 0 3 4 (142153186318984) false = box18976_8_gram1_left := by decide +kernel

private def box18976_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram1_run0 0 0 3 4 (142153186318984) true).map Grid.toRows)
private def box18976_8_gram1_right : Option (Grid 12) := box18976_8_gram1_rightRows.map Grid.ofRows
private theorem box18976_8_gram1_right_eq : splitChild? row18976Orientation.signs box18976_8_gram1_run0 0 0 3 4 (142153186318984) true = box18976_8_gram1_right := by decide +kernel

private def box18976_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram1_left.bind (run row18976Orientation.signs 3 0x215361525341))).map Grid.toRows)
private def box18976_8_gram2_run0 : Option (Grid 12) := box18976_8_gram2_run0Rows.map Grid.ofRows
private theorem box18976_8_gram2_run0_eq : (box18976_8_gram1_left.bind (run row18976Orientation.signs 3 0x215361525341)) = box18976_8_gram2_run0 := by decide +kernel

private theorem box18976_8_gram2_run : box18976_8_gram1_left.bind (run row18976Orientation.signs 3 0x215361525341) = box18976_8_gram2_run0 :=
  box18976_8_gram2_run0_eq

private def box18976_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram2_run0 0 0 3 4 (110222050881098) false).map Grid.toRows)
private def box18976_8_gram2_left : Option (Grid 12) := box18976_8_gram2_leftRows.map Grid.ofRows
private theorem box18976_8_gram2_left_eq : splitChild? row18976Orientation.signs box18976_8_gram2_run0 0 0 3 4 (110222050881098) false = box18976_8_gram2_left := by decide +kernel

private def box18976_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram2_run0 0 0 3 4 (110222050881098) true).map Grid.toRows)
private def box18976_8_gram2_right : Option (Grid 12) := box18976_8_gram2_rightRows.map Grid.ofRows
private theorem box18976_8_gram2_right_eq : splitChild? row18976Orientation.signs box18976_8_gram2_run0 0 0 3 4 (110222050881098) true = box18976_8_gram2_right := by decide +kernel

private def box18976_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram2_left.bind (run row18976Orientation.signs 4 0x6354645365325341))).map Grid.toRows)
private def box18976_8_gram3_run0 : Option (Grid 12) := box18976_8_gram3_run0Rows.map Grid.ofRows
private theorem box18976_8_gram3_run0_eq : (box18976_8_gram2_left.bind (run row18976Orientation.signs 4 0x6354645365325341)) = box18976_8_gram3_run0 := by decide +kernel

private theorem box18976_8_gram3_run : box18976_8_gram2_left.bind (run row18976Orientation.signs 4 0x6354645365325341) = box18976_8_gram3_run0 :=
  box18976_8_gram3_run0_eq

def box18976_8_gram3 : Tree 12 := .close 4 0x6354645365325341
private theorem box18976_8_gram3_checked : box18976_8_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_8_gram3_run (by decide +kernel)

private def box18976_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram2_right.bind (run row18976Orientation.signs 22 0x6152653253613261632121303210618421636453654365326132632061846084546364538143653240313210))).map Grid.toRows)
private def box18976_8_gram4_run0 : Option (Grid 12) := box18976_8_gram4_run0Rows.map Grid.ofRows
private theorem box18976_8_gram4_run0_eq : (box18976_8_gram2_right.bind (run row18976Orientation.signs 22 0x6152653253613261632121303210618421636453654365326132632061846084546364538143653240313210)) = box18976_8_gram4_run0 := by decide +kernel

private theorem box18976_8_gram4_run : box18976_8_gram2_right.bind (run row18976Orientation.signs 22 0x6152653253613261632121303210618421636453654365326132632061846084546364538143653240313210) = box18976_8_gram4_run0 :=
  box18976_8_gram4_run0_eq

def box18976_8_gram4 : Tree 12 := .close 22 0x6152653253613261632121303210618421636453654365326132632061846084546364538143653240313210
private theorem box18976_8_gram4_checked : box18976_8_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_8_gram4_run (by decide +kernel)

def box18976_8_gram2 : Tree 12 := .split 3 0x215361525341 3 4 (110222050881098) box18976_8_gram3 box18976_8_gram4
private theorem box18976_8_gram2_checked : box18976_8_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_8_gram2_run box18976_8_gram2_left_eq box18976_8_gram2_right_eq box18976_8_gram3_checked box18976_8_gram4_checked

private def box18976_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram1_right.bind (run row18976Orientation.signs 7 0x6132814061206084645381434031))).map Grid.toRows)
private def box18976_8_gram5_run0 : Option (Grid 12) := box18976_8_gram5_run0Rows.map Grid.ofRows
private theorem box18976_8_gram5_run0_eq : (box18976_8_gram1_right.bind (run row18976Orientation.signs 7 0x6132814061206084645381434031)) = box18976_8_gram5_run0 := by decide +kernel

private theorem box18976_8_gram5_run : box18976_8_gram1_right.bind (run row18976Orientation.signs 7 0x6132814061206084645381434031) = box18976_8_gram5_run0 :=
  box18976_8_gram5_run0_eq

private def box18976_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram5_run0 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box18976_8_gram5_left : Option (Grid 12) := box18976_8_gram5_leftRows.map Grid.ofRows
private theorem box18976_8_gram5_left_eq : splitChild? row18976Orientation.signs box18976_8_gram5_run0 0 0 4 5 (71693881273668) false = box18976_8_gram5_left := by decide +kernel

private def box18976_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram5_run0 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box18976_8_gram5_right : Option (Grid 12) := box18976_8_gram5_rightRows.map Grid.ofRows
private theorem box18976_8_gram5_right_eq : splitChild? row18976Orientation.signs box18976_8_gram5_run0 0 0 4 5 (71693881273668) true = box18976_8_gram5_right := by decide +kernel

private theorem box18976_8_gram6_run : box18976_8_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_8_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_8_gram5_left

private def box18976_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram5_left 0 0 3 4 (174632996309946) false).map Grid.toRows)
private def box18976_8_gram6_left : Option (Grid 12) := box18976_8_gram6_leftRows.map Grid.ofRows
private theorem box18976_8_gram6_left_eq : splitChild? row18976Orientation.signs box18976_8_gram5_left 0 0 3 4 (174632996309946) false = box18976_8_gram6_left := by decide +kernel

private def box18976_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram5_left 0 0 3 4 (174632996309946) true).map Grid.toRows)
private def box18976_8_gram6_right : Option (Grid 12) := box18976_8_gram6_rightRows.map Grid.ofRows
private theorem box18976_8_gram6_right_eq : splitChild? row18976Orientation.signs box18976_8_gram5_left 0 0 3 4 (174632996309946) true = box18976_8_gram6_right := by decide +kernel

private def box18976_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram6_left.bind (run row18976Orientation.signs 12 0x605260316130618460846354654381436532534150414031))).map Grid.toRows)
private def box18976_8_gram7_run0 : Option (Grid 12) := box18976_8_gram7_run0Rows.map Grid.ofRows
private theorem box18976_8_gram7_run0_eq : (box18976_8_gram6_left.bind (run row18976Orientation.signs 12 0x605260316130618460846354654381436532534150414031)) = box18976_8_gram7_run0 := by decide +kernel

private theorem box18976_8_gram7_run : box18976_8_gram6_left.bind (run row18976Orientation.signs 12 0x605260316130618460846354654381436532534150414031) = box18976_8_gram7_run0 :=
  box18976_8_gram7_run0_eq

def box18976_8_gram7 : Tree 12 := .close 12 0x605260316130618460846354654381436532534150414031
private theorem box18976_8_gram7_checked : box18976_8_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_8_gram7_run (by decide +kernel)

private def box18976_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram6_right.bind (run row18976Orientation.signs 25 0x1063603232616321213032106184816321636132326121303210618481632163613221303210618421638140618481434031))).map Grid.toRows)
private def box18976_8_gram8_run0 : Option (Grid 12) := box18976_8_gram8_run0Rows.map Grid.ofRows
private theorem box18976_8_gram8_run0_eq : (box18976_8_gram6_right.bind (run row18976Orientation.signs 25 0x1063603232616321213032106184816321636132326121303210618481632163613221303210618421638140618481434031)) = box18976_8_gram8_run0 := by decide +kernel

private theorem box18976_8_gram8_run : box18976_8_gram6_right.bind (run row18976Orientation.signs 25 0x1063603232616321213032106184816321636132326121303210618481632163613221303210618421638140618481434031) = box18976_8_gram8_run0 :=
  box18976_8_gram8_run0_eq

def box18976_8_gram8 : Tree 12 := .close 25 0x1063603232616321213032106184816321636132326121303210618481632163613221303210618421638140618481434031
private theorem box18976_8_gram8_checked : box18976_8_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box18976_8_gram8_run (by decide +kernel)

def box18976_8_gram6 : Tree 12 := .split 0 0x0 3 4 (174632996309946) box18976_8_gram7 box18976_8_gram8
private theorem box18976_8_gram6_checked : box18976_8_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_8_gram6_run box18976_8_gram6_left_eq box18976_8_gram6_right_eq box18976_8_gram7_checked box18976_8_gram8_checked

private def box18976_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram5_right.bind (run row18976Orientation.signs 10 0x6184215361326431321061842130321021535341))).map Grid.toRows)
private def box18976_8_gram9_run0 : Option (Grid 12) := box18976_8_gram9_run0Rows.map Grid.ofRows
private theorem box18976_8_gram9_run0_eq : (box18976_8_gram5_right.bind (run row18976Orientation.signs 10 0x6184215361326431321061842130321021535341)) = box18976_8_gram9_run0 := by decide +kernel

private theorem box18976_8_gram9_run : box18976_8_gram5_right.bind (run row18976Orientation.signs 10 0x6184215361326431321061842130321021535341) = box18976_8_gram9_run0 :=
  box18976_8_gram9_run0_eq

private def box18976_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram9_run0 0 0 3 4 (174632996309946) false).map Grid.toRows)
private def box18976_8_gram9_left : Option (Grid 12) := box18976_8_gram9_leftRows.map Grid.ofRows
private theorem box18976_8_gram9_left_eq : splitChild? row18976Orientation.signs box18976_8_gram9_run0 0 0 3 4 (174632996309946) false = box18976_8_gram9_left := by decide +kernel

private def box18976_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram9_run0 0 0 3 4 (174632996309946) true).map Grid.toRows)
private def box18976_8_gram9_right : Option (Grid 12) := box18976_8_gram9_rightRows.map Grid.ofRows
private theorem box18976_8_gram9_right_eq : splitChild? row18976Orientation.signs box18976_8_gram9_run0 0 0 3 4 (174632996309946) true = box18976_8_gram9_right := by decide +kernel

private def box18976_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram9_left.bind (run row18976Orientation.signs 22 0x4260428660848243603232616431423121306320321061846084425321538143613253416431403121303210))).map Grid.toRows)
private def box18976_8_gram10_run0 : Option (Grid 12) := box18976_8_gram10_run0Rows.map Grid.ofRows
private theorem box18976_8_gram10_run0_eq : (box18976_8_gram9_left.bind (run row18976Orientation.signs 22 0x4260428660848243603232616431423121306320321061846084425321538143613253416431403121303210)) = box18976_8_gram10_run0 := by decide +kernel

private theorem box18976_8_gram10_run : box18976_8_gram9_left.bind (run row18976Orientation.signs 22 0x4260428660848243603232616431423121306320321061846084425321538143613253416431403121303210) = box18976_8_gram10_run0 :=
  box18976_8_gram10_run0_eq

def box18976_8_gram10 : Tree 12 := .close 22 0x4260428660848243603232616431423121306320321061846084425321538143613253416431403121303210
private theorem box18976_8_gram10_checked : box18976_8_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box18976_8_gram10_run (by decide +kernel)

private def box18976_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram9_right.bind (run row18976Orientation.signs 25 0x6532326163216540213053205410321061846084816361326032405164315021215021303210215381435341504140315021))).map Grid.toRows)
private def box18976_8_gram11_run0 : Option (Grid 12) := box18976_8_gram11_run0Rows.map Grid.ofRows
private theorem box18976_8_gram11_run0_eq : (box18976_8_gram9_right.bind (run row18976Orientation.signs 25 0x6532326163216540213053205410321061846084816361326032405164315021215021303210215381435341504140315021)) = box18976_8_gram11_run0 := by decide +kernel

private theorem box18976_8_gram11_run : box18976_8_gram9_right.bind (run row18976Orientation.signs 25 0x6532326163216540213053205410321061846084816361326032405164315021215021303210215381435341504140315021) = box18976_8_gram11_run0 :=
  box18976_8_gram11_run0_eq

def box18976_8_gram11 : Tree 12 := .close 25 0x6532326163216540213053205410321061846084816361326032405164315021215021303210215381435341504140315021
private theorem box18976_8_gram11_checked : box18976_8_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_8_gram11_run (by decide +kernel)

def box18976_8_gram9 : Tree 12 := .split 10 0x6184215361326431321061842130321021535341 3 4 (174632996309946) box18976_8_gram10 box18976_8_gram11
private theorem box18976_8_gram9_checked : box18976_8_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_8_gram9_run box18976_8_gram9_left_eq box18976_8_gram9_right_eq box18976_8_gram10_checked box18976_8_gram11_checked

def box18976_8_gram5 : Tree 12 := .split 7 0x6132814061206084645381434031 4 5 (71693881273668) box18976_8_gram6 box18976_8_gram9
private theorem box18976_8_gram5_checked : box18976_8_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_8_gram5_run box18976_8_gram5_left_eq box18976_8_gram5_right_eq box18976_8_gram6_checked box18976_8_gram9_checked

def box18976_8_gram1 : Tree 12 := .split 17 0x21303210215365326032213032102153213032102153213032102153435142103210 3 4 (142153186318984) box18976_8_gram2 box18976_8_gram5
private theorem box18976_8_gram1_checked : box18976_8_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_8_gram1_run box18976_8_gram1_left_eq box18976_8_gram1_right_eq box18976_8_gram2_checked box18976_8_gram5_checked

private def box18976_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram0_right.bind (run row18976Orientation.signs 23 0xb05221303210b2542153653250212130321042532153213032102153423121303210438521536032425121303210))).map Grid.toRows)
private def box18976_8_gram12_run0 : Option (Grid 12) := box18976_8_gram12_run0Rows.map Grid.ofRows
private theorem box18976_8_gram12_run0_eq : (box18976_8_gram0_right.bind (run row18976Orientation.signs 23 0xb05221303210b2542153653250212130321042532153213032102153423121303210438521536032425121303210)) = box18976_8_gram12_run0 := by decide +kernel

private theorem box18976_8_gram12_run : box18976_8_gram0_right.bind (run row18976Orientation.signs 23 0xb05221303210b2542153653250212130321042532153213032102153423121303210438521536032425121303210) = box18976_8_gram12_run0 :=
  box18976_8_gram12_run0_eq

private def box18976_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram12_run0 0 0 3 4 (143294061692430) false).map Grid.toRows)
private def box18976_8_gram12_left : Option (Grid 12) := box18976_8_gram12_leftRows.map Grid.ofRows
private theorem box18976_8_gram12_left_eq : splitChild? row18976Orientation.signs box18976_8_gram12_run0 0 0 3 4 (143294061692430) false = box18976_8_gram12_left := by decide +kernel

private def box18976_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram12_run0 0 0 3 4 (143294061692430) true).map Grid.toRows)
private def box18976_8_gram12_right : Option (Grid 12) := box18976_8_gram12_rightRows.map Grid.ofRows
private theorem box18976_8_gram12_right_eq : splitChild? row18976Orientation.signs box18976_8_gram12_run0 0 0 3 4 (143294061692430) true = box18976_8_gram12_right := by decide +kernel

private def box18976_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram12_left.bind (run row18976Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18976_8_gram13_run0 : Option (Grid 12) := box18976_8_gram13_run0Rows.map Grid.ofRows
private theorem box18976_8_gram13_run0_eq : (box18976_8_gram12_left.bind (run row18976Orientation.signs 1 0x8143)) = box18976_8_gram13_run0 := by decide +kernel

private theorem box18976_8_gram13_run : box18976_8_gram12_left.bind (run row18976Orientation.signs 1 0x8143) = box18976_8_gram13_run0 :=
  box18976_8_gram13_run0_eq

private def box18976_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram13_run0 0 0 4 5 (154451134905251) false).map Grid.toRows)
private def box18976_8_gram13_left : Option (Grid 12) := box18976_8_gram13_leftRows.map Grid.ofRows
private theorem box18976_8_gram13_left_eq : splitChild? row18976Orientation.signs box18976_8_gram13_run0 0 0 4 5 (154451134905251) false = box18976_8_gram13_left := by decide +kernel

private def box18976_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram13_run0 0 0 4 5 (154451134905251) true).map Grid.toRows)
private def box18976_8_gram13_right : Option (Grid 12) := box18976_8_gram13_rightRows.map Grid.ofRows
private theorem box18976_8_gram13_right_eq : splitChild? row18976Orientation.signs box18976_8_gram13_run0 0 0 4 5 (154451134905251) true = box18976_8_gram13_right := by decide +kernel

private def box18976_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram13_left.bind (run row18976Orientation.signs 7 0x6132612061846084815464534051))).map Grid.toRows)
private def box18976_8_gram14_run0 : Option (Grid 12) := box18976_8_gram14_run0Rows.map Grid.ofRows
private theorem box18976_8_gram14_run0_eq : (box18976_8_gram13_left.bind (run row18976Orientation.signs 7 0x6132612061846084815464534051)) = box18976_8_gram14_run0 := by decide +kernel

private theorem box18976_8_gram14_run : box18976_8_gram13_left.bind (run row18976Orientation.signs 7 0x6132612061846084815464534051) = box18976_8_gram14_run0 :=
  box18976_8_gram14_run0_eq

private def box18976_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram14_run0 0 0 3 4 (111384689388191) false).map Grid.toRows)
private def box18976_8_gram14_left : Option (Grid 12) := box18976_8_gram14_leftRows.map Grid.ofRows
private theorem box18976_8_gram14_left_eq : splitChild? row18976Orientation.signs box18976_8_gram14_run0 0 0 3 4 (111384689388191) false = box18976_8_gram14_left := by decide +kernel

private def box18976_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_8_gram14_run0 0 0 3 4 (111384689388191) true).map Grid.toRows)
private def box18976_8_gram14_right : Option (Grid 12) := box18976_8_gram14_rightRows.map Grid.ofRows
private theorem box18976_8_gram14_right_eq : splitChild? row18976Orientation.signs box18976_8_gram14_run0 0 0 3 4 (111384689388191) true = box18976_8_gram14_right := by decide +kernel

private def box18976_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram14_left.bind (run row18976Orientation.signs 31 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b6436532b3403240b0424231403143854263645342538543b0436532b3415341b340))).map Grid.toRows)
private def box18976_8_gram15_run0 : Option (Grid 12) := box18976_8_gram15_run0Rows.map Grid.ofRows
private theorem box18976_8_gram15_run0_eq : (box18976_8_gram14_left.bind (run row18976Orientation.signs 31 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b6436532b3403240b0424231403143854263645342538543b0436532b3415341b340)) = box18976_8_gram15_run0 := by decide +kernel

private theorem box18976_8_gram15_run : box18976_8_gram14_left.bind (run row18976Orientation.signs 31 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b6436532b3403240b0424231403143854263645342538543b0436532b3415341b340) = box18976_8_gram15_run0 :=
  box18976_8_gram15_run0_eq

def box18976_8_gram15 : Tree 12 := .close 31 0xa496a694a632a432643242313240213063b8a3b7b6854263ba536453b6436532b3403240b0424231403143854263645342538543b0436532b3415341b340
private theorem box18976_8_gram15_checked : box18976_8_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box18976_8_gram15_run (by decide +kernel)

private def box18976_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram14_right.bind (run row18976Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031))).map Grid.toRows)
private def box18976_8_gram16_run0 : Option (Grid 12) := box18976_8_gram16_run0Rows.map Grid.ofRows
private theorem box18976_8_gram16_run0_eq : (box18976_8_gram14_right.bind (run row18976Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031)) = box18976_8_gram16_run0 := by decide +kernel

private theorem box18976_8_gram16_run : box18976_8_gram14_right.bind (run row18976Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031) = box18976_8_gram16_run0 :=
  box18976_8_gram16_run0_eq

def box18976_8_gram16 : Tree 12 := .close 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031
private theorem box18976_8_gram16_checked : box18976_8_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box18976_8_gram16_run (by decide +kernel)

def box18976_8_gram14 : Tree 12 := .split 7 0x6132612061846084815464534051 3 4 (111384689388191) box18976_8_gram15 box18976_8_gram16
private theorem box18976_8_gram14_checked : box18976_8_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box18976_8_gram14_run box18976_8_gram14_left_eq box18976_8_gram14_right_eq box18976_8_gram15_checked box18976_8_gram16_checked

private def box18976_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram13_right.bind (run row18976Orientation.signs 9 0x43212130321042b54385b254548321535341))).map Grid.toRows)
private def box18976_8_gram17_run0 : Option (Grid 12) := box18976_8_gram17_run0Rows.map Grid.ofRows
private theorem box18976_8_gram17_run0_eq : (box18976_8_gram13_right.bind (run row18976Orientation.signs 9 0x43212130321042b54385b254548321535341)) = box18976_8_gram17_run0 := by decide +kernel

private theorem box18976_8_gram17_run : box18976_8_gram13_right.bind (run row18976Orientation.signs 9 0x43212130321042b54385b254548321535341) = box18976_8_gram17_run0 :=
  box18976_8_gram17_run0_eq

def box18976_8_gram17 : Tree 12 := .close 9 0x43212130321042b54385b254548321535341
private theorem box18976_8_gram17_checked : box18976_8_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box18976_8_gram17_run (by decide +kernel)

def box18976_8_gram13 : Tree 12 := .split 1 0x8143 4 5 (154451134905251) box18976_8_gram14 box18976_8_gram17
private theorem box18976_8_gram13_checked : box18976_8_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box18976_8_gram13_run box18976_8_gram13_left_eq box18976_8_gram13_right_eq box18976_8_gram14_checked box18976_8_gram17_checked

private def box18976_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_8_gram12_right.bind (run row18976Orientation.signs 32 0x4321426021306420321064a96084645342532153a452435253426532543260324051534142315031213043103210425321535432405153414253543242314031))).map Grid.toRows)
private def box18976_8_gram18_run0 : Option (Grid 12) := box18976_8_gram18_run0Rows.map Grid.ofRows
private theorem box18976_8_gram18_run0_eq : (box18976_8_gram12_right.bind (run row18976Orientation.signs 32 0x4321426021306420321064a96084645342532153a452435253426532543260324051534142315031213043103210425321535432405153414253543242314031)) = box18976_8_gram18_run0 := by decide +kernel

private theorem box18976_8_gram18_run : box18976_8_gram12_right.bind (run row18976Orientation.signs 32 0x4321426021306420321064a96084645342532153a452435253426532543260324051534142315031213043103210425321535432405153414253543242314031) = box18976_8_gram18_run0 :=
  box18976_8_gram18_run0_eq

def box18976_8_gram18 : Tree 12 := .close 32 0x4321426021306420321064a96084645342532153a452435253426532543260324051534142315031213043103210425321535432405153414253543242314031
private theorem box18976_8_gram18_checked : box18976_8_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_8_gram18_run (by decide +kernel)

def box18976_8_gram12 : Tree 12 := .split 23 0xb05221303210b2542153653250212130321042532153213032102153423121303210438521536032425121303210 3 4 (143294061692430) box18976_8_gram13 box18976_8_gram18
private theorem box18976_8_gram12_checked : box18976_8_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_8_gram12_run box18976_8_gram12_left_eq box18976_8_gram12_right_eq box18976_8_gram13_checked box18976_8_gram18_checked

def box18976_8_gram0 : Tree 12 := .split 4 0x2130321021533210 4 5 (116833522949415) box18976_8_gram1 box18976_8_gram12
private theorem box18976_8_gram0_checked : box18976_8_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_8_start = true :=
  Tree.checkToFrom_split_eq box18976_8_gram0_run box18976_8_gram0_left_eq box18976_8_gram0_right_eq box18976_8_gram1_checked box18976_8_gram12_checked

def box18976_8 : CoherenceTree 12 := .box box18976_8_gram0

theorem box18976_8_checked : box18976_8.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18976_8_gram0)
    box18976_8_start_eq box18976_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
