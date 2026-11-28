module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19788_2_start : Option (Grid 12) := box19788_2_startRows.map Grid.ofRows
private theorem box19788_2_start_eq : (some (angleStart row19788Pattern row19788Cuts (204526754952379, 204896190859312))) = box19788_2_start := by decide +kernel

private def box19788_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_start.bind (run row19788Orientation.signs 22 0x2130321021536571612032102153605260325021213032102153705150212130321063756175215321303210))).map Grid.toRows)
private def box19788_2_gram0_run0 : Option (Grid 12) := box19788_2_gram0_run0Rows.map Grid.ofRows
private theorem box19788_2_gram0_run0_eq : (box19788_2_start.bind (run row19788Orientation.signs 22 0x2130321021536571612032102153605260325021213032102153705150212130321063756175215321303210)) = box19788_2_gram0_run0 := by decide +kernel

private theorem box19788_2_gram0_run : box19788_2_start.bind (run row19788Orientation.signs 22 0x2130321021536571612032102153605260325021213032102153705150212130321063756175215321303210) = box19788_2_gram0_run0 :=
  box19788_2_gram0_run0_eq

private def box19788_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram0_run0 0 0 3 10 (-104912912225087) false).map Grid.toRows)
private def box19788_2_gram0_left : Option (Grid 12) := box19788_2_gram0_leftRows.map Grid.ofRows
private theorem box19788_2_gram0_left_eq : splitChild? row19788Orientation.signs box19788_2_gram0_run0 0 0 3 10 (-104912912225087) false = box19788_2_gram0_left := by decide +kernel

private def box19788_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram0_run0 0 0 3 10 (-104912912225087) true).map Grid.toRows)
private def box19788_2_gram0_right : Option (Grid 12) := box19788_2_gram0_rightRows.map Grid.ofRows
private theorem box19788_2_gram0_right_eq : splitChild? row19788Orientation.signs box19788_2_gram0_run0 0 0 3 10 (-104912912225087) true = box19788_2_gram0_right := by decide +kernel

private def box19788_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram0_left.bind (run row19788Orientation.signs 29 0x53626532632153212130321021535362213032102153536221303210215353626152653221306320321021a5a1322130321021a5a13221303210))).map Grid.toRows)
private def box19788_2_gram1_run0 : Option (Grid 12) := box19788_2_gram1_run0Rows.map Grid.ofRows
private theorem box19788_2_gram1_run0_eq : (box19788_2_gram0_left.bind (run row19788Orientation.signs 29 0x53626532632153212130321021535362213032102153536221303210215353626152653221306320321021a5a1322130321021a5a13221303210)) = box19788_2_gram1_run0 := by decide +kernel

private theorem box19788_2_gram1_run : box19788_2_gram0_left.bind (run row19788Orientation.signs 29 0x53626532632153212130321021535362213032102153536221303210215353626152653221306320321021a5a1322130321021a5a13221303210) = box19788_2_gram1_run0 :=
  box19788_2_gram1_run0_eq

def box19788_2_gram1 : Tree 12 := .close 29 0x53626532632153212130321021535362213032102153536221303210215353626152653221306320321021a5a1322130321021a5a13221303210
private theorem box19788_2_gram1_checked : box19788_2_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_2_gram1_run (by decide +kernel)

private theorem box19788_2_gram2_run : box19788_2_gram0_right.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram0_right :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram0_right

private def box19788_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram0_right 0 0 1 10 (127332089242079) false).map Grid.toRows)
private def box19788_2_gram2_left : Option (Grid 12) := box19788_2_gram2_leftRows.map Grid.ofRows
private theorem box19788_2_gram2_left_eq : splitChild? row19788Orientation.signs box19788_2_gram0_right 0 0 1 10 (127332089242079) false = box19788_2_gram2_left := by decide +kernel

private def box19788_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram0_right 0 0 1 10 (127332089242079) true).map Grid.toRows)
private def box19788_2_gram2_right : Option (Grid 12) := box19788_2_gram2_rightRows.map Grid.ofRows
private theorem box19788_2_gram2_right_eq : splitChild? row19788Orientation.signs box19788_2_gram0_right 0 0 1 10 (127332089242079) true = box19788_2_gram2_right := by decide +kernel

private def box19788_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram2_left.bind (run row19788Orientation.signs 11 0x312021535362321021535362653221306320321021a5))).map Grid.toRows)
private def box19788_2_gram3_run0 : Option (Grid 12) := box19788_2_gram3_run0Rows.map Grid.ofRows
private theorem box19788_2_gram3_run0_eq : (box19788_2_gram2_left.bind (run row19788Orientation.signs 11 0x312021535362321021535362653221306320321021a5)) = box19788_2_gram3_run0 := by decide +kernel

private theorem box19788_2_gram3_run : box19788_2_gram2_left.bind (run row19788Orientation.signs 11 0x312021535362321021535362653221306320321021a5) = box19788_2_gram3_run0 :=
  box19788_2_gram3_run0_eq

def box19788_2_gram3 : Tree 12 := .close 11 0x312021535362321021535362653221306320321021a5
private theorem box19788_2_gram3_checked : box19788_2_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_2_gram3_run (by decide +kernel)

private theorem box19788_2_gram4_run : box19788_2_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram2_right

private def box19788_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram2_right 0 0 3 10 (-60333221074487) false).map Grid.toRows)
private def box19788_2_gram4_left : Option (Grid 12) := box19788_2_gram4_leftRows.map Grid.ofRows
private theorem box19788_2_gram4_left_eq : splitChild? row19788Orientation.signs box19788_2_gram2_right 0 0 3 10 (-60333221074487) false = box19788_2_gram4_left := by decide +kernel

private def box19788_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram2_right 0 0 3 10 (-60333221074487) true).map Grid.toRows)
private def box19788_2_gram4_right : Option (Grid 12) := box19788_2_gram4_rightRows.map Grid.ofRows
private theorem box19788_2_gram4_right_eq : splitChild? row19788Orientation.signs box19788_2_gram2_right 0 0 3 10 (-60333221074487) true = box19788_2_gram4_right := by decide +kernel

private theorem box19788_2_gram5_run : box19788_2_gram4_left.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram4_left :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram4_left

private def box19788_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram4_left 0 0 1 10 (155276064364411) false).map Grid.toRows)
private def box19788_2_gram5_left : Option (Grid 12) := box19788_2_gram5_leftRows.map Grid.ofRows
private theorem box19788_2_gram5_left_eq : splitChild? row19788Orientation.signs box19788_2_gram4_left 0 0 1 10 (155276064364411) false = box19788_2_gram5_left := by decide +kernel

private def box19788_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram4_left 0 0 1 10 (155276064364411) true).map Grid.toRows)
private def box19788_2_gram5_right : Option (Grid 12) := box19788_2_gram5_rightRows.map Grid.ofRows
private theorem box19788_2_gram5_right_eq : splitChild? row19788Orientation.signs box19788_2_gram4_left 0 0 1 10 (155276064364411) true = box19788_2_gram5_right := by decide +kernel

private theorem box19788_2_gram6_run : box19788_2_gram5_left.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram5_left :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram5_left

private def box19788_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram5_left 0 0 3 10 (-82623066649787) false).map Grid.toRows)
private def box19788_2_gram6_left : Option (Grid 12) := box19788_2_gram6_leftRows.map Grid.ofRows
private theorem box19788_2_gram6_left_eq : splitChild? row19788Orientation.signs box19788_2_gram5_left 0 0 3 10 (-82623066649787) false = box19788_2_gram6_left := by decide +kernel

private def box19788_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram5_left 0 0 3 10 (-82623066649787) true).map Grid.toRows)
private def box19788_2_gram6_right : Option (Grid 12) := box19788_2_gram6_rightRows.map Grid.ofRows
private theorem box19788_2_gram6_right_eq : splitChild? row19788Orientation.signs box19788_2_gram5_left 0 0 3 10 (-82623066649787) true = box19788_2_gram6_right := by decide +kernel

private def box19788_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram6_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_2_gram7_run0 : Option (Grid 12) := box19788_2_gram7_run0Rows.map Grid.ofRows
private theorem box19788_2_gram7_run0_eq : (box19788_2_gram6_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_2_gram7_run0 := by decide +kernel

private theorem box19788_2_gram7_run : box19788_2_gram6_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_2_gram7_run0 :=
  box19788_2_gram7_run0_eq

def box19788_2_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_2_gram7_checked : box19788_2_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box19788_2_gram7_run (by decide +kernel)

private theorem box19788_2_gram8_run : box19788_2_gram6_right.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram6_right :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram6_right

private def box19788_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram6_right 0 0 1 10 (141304076803245) false).map Grid.toRows)
private def box19788_2_gram8_left : Option (Grid 12) := box19788_2_gram8_leftRows.map Grid.ofRows
private theorem box19788_2_gram8_left_eq : splitChild? row19788Orientation.signs box19788_2_gram6_right 0 0 1 10 (141304076803245) false = box19788_2_gram8_left := by decide +kernel

private def box19788_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram6_right 0 0 1 10 (141304076803245) true).map Grid.toRows)
private def box19788_2_gram8_right : Option (Grid 12) := box19788_2_gram8_rightRows.map Grid.ofRows
private theorem box19788_2_gram8_right_eq : splitChild? row19788Orientation.signs box19788_2_gram6_right 0 0 1 10 (141304076803245) true = box19788_2_gram8_right := by decide +kernel

private def box19788_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram8_left.bind (run row19788Orientation.signs 25 0x105353625021213032102153536221303210215353623210637521535362653221303210534121306320321021a554a143a1))).map Grid.toRows)
private def box19788_2_gram9_run0 : Option (Grid 12) := box19788_2_gram9_run0Rows.map Grid.ofRows
private theorem box19788_2_gram9_run0_eq : (box19788_2_gram8_left.bind (run row19788Orientation.signs 25 0x105353625021213032102153536221303210215353623210637521535362653221303210534121306320321021a554a143a1)) = box19788_2_gram9_run0 := by decide +kernel

private theorem box19788_2_gram9_run : box19788_2_gram8_left.bind (run row19788Orientation.signs 25 0x105353625021213032102153536221303210215353623210637521535362653221303210534121306320321021a554a143a1) = box19788_2_gram9_run0 :=
  box19788_2_gram9_run0_eq

def box19788_2_gram9 : Tree 12 := .close 25 0x105353625021213032102153536221303210215353623210637521535362653221303210534121306320321021a554a143a1
private theorem box19788_2_gram9_checked : box19788_2_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box19788_2_gram9_run (by decide +kernel)

private def box19788_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram8_right.bind (run row19788Orientation.signs 32 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8b4a5b3a56375b054425321535362b6526532603254b140b1b7a14351b251534132a0213063203210b4a5b1a56375b054605254a153a143a1b0a150a1a051a031))).map Grid.toRows)
private def box19788_2_gram10_run0 : Option (Grid 12) := box19788_2_gram10_run0Rows.map Grid.ofRows
private theorem box19788_2_gram10_run0_eq : (box19788_2_gram8_right.bind (run row19788Orientation.signs 32 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8b4a5b3a56375b054425321535362b6526532603254b140b1b7a14351b251534132a0213063203210b4a5b1a56375b054605254a153a143a1b0a150a1a051a031)) = box19788_2_gram10_run0 := by decide +kernel

private def box19788_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram10_run0.bind (run row19788Orientation.signs 22 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8))).map Grid.toRows)
private def box19788_2_gram10_run32 : Option (Grid 12) := box19788_2_gram10_run32Rows.map Grid.ofRows
private theorem box19788_2_gram10_run32_eq : (box19788_2_gram10_run0.bind (run row19788Orientation.signs 22 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8)) = box19788_2_gram10_run32 := by decide +kernel

private theorem box19788_2_gram10_run : box19788_2_gram8_right.bind (run row19788Orientation.signs 54 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8b4a5b3a56375b054425321535362b6526532603254b140b1b7a14351b251534132a0213063203210b4a5b1a56375b054605254a153a143a1b0a150a1a051a031) = box19788_2_gram10_run32 :=
  run_from_eq row19788Orientation.signs 32 22 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8b4a5b3a56375b054425321535362b6526532603254b140b1b7a14351b251534132a0213063203210b4a5b1a56375b054605254a153a143a1b0a150a1a051a031 box19788_2_gram10_run0_eq (box19788_2_gram10_run32_eq)

def box19788_2_gram10 : Tree 12 := .close 54 0x5362634064203210429660b442532153924353626052653264b140b1b6714351b051503121306120321093b8b4a5b3a56375b054425321535362b6526532603254b140b1b7a14351b251534132a0213063203210b4a5b1a56375b054605254a153a143a1b0a150a1a051a031
private theorem box19788_2_gram10_checked : box19788_2_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_2_gram10_run (by decide +kernel)

def box19788_2_gram8 : Tree 12 := .split 0 0x0 1 10 (141304076803245) box19788_2_gram9 box19788_2_gram10
private theorem box19788_2_gram8_checked : box19788_2_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box19788_2_gram8_run box19788_2_gram8_left_eq box19788_2_gram8_right_eq box19788_2_gram9_checked box19788_2_gram10_checked

def box19788_2_gram6 : Tree 12 := .split 0 0x0 3 10 (-82623066649787) box19788_2_gram7 box19788_2_gram8
private theorem box19788_2_gram6_checked : box19788_2_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box19788_2_gram6_run box19788_2_gram6_left_eq box19788_2_gram6_right_eq box19788_2_gram7_checked box19788_2_gram8_checked

private def box19788_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_2_gram11_run0 : Option (Grid 12) := box19788_2_gram11_run0Rows.map Grid.ofRows
private theorem box19788_2_gram11_run0_eq : (box19788_2_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_2_gram11_run0 := by decide +kernel

private theorem box19788_2_gram11_run : box19788_2_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_2_gram11_run0 :=
  box19788_2_gram11_run0_eq

def box19788_2_gram11 : Tree 12 := .close 1 0xa031
private theorem box19788_2_gram11_checked : box19788_2_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_2_gram11_run (by decide +kernel)

def box19788_2_gram5 : Tree 12 := .split 0 0x0 1 10 (155276064364411) box19788_2_gram6 box19788_2_gram11
private theorem box19788_2_gram5_checked : box19788_2_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_2_gram5_run box19788_2_gram5_left_eq box19788_2_gram5_right_eq box19788_2_gram6_checked box19788_2_gram11_checked

private theorem box19788_2_gram12_run : box19788_2_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram4_right

private def box19788_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram4_right 0 0 1 10 (166114140050695) false).map Grid.toRows)
private def box19788_2_gram12_left : Option (Grid 12) := box19788_2_gram12_leftRows.map Grid.ofRows
private theorem box19788_2_gram12_left_eq : splitChild? row19788Orientation.signs box19788_2_gram4_right 0 0 1 10 (166114140050695) false = box19788_2_gram12_left := by decide +kernel

private def box19788_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram4_right 0 0 1 10 (166114140050695) true).map Grid.toRows)
private def box19788_2_gram12_right : Option (Grid 12) := box19788_2_gram12_rightRows.map Grid.ofRows
private theorem box19788_2_gram12_right_eq : splitChild? row19788Orientation.signs box19788_2_gram4_right 0 0 1 10 (166114140050695) true = box19788_2_gram12_right := by decide +kernel

private def box19788_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram12_left.bind (run row19788Orientation.signs 1 0xa051))).map Grid.toRows)
private def box19788_2_gram13_run0 : Option (Grid 12) := box19788_2_gram13_run0Rows.map Grid.ofRows
private theorem box19788_2_gram13_run0_eq : (box19788_2_gram12_left.bind (run row19788Orientation.signs 1 0xa051)) = box19788_2_gram13_run0 := by decide +kernel

private theorem box19788_2_gram13_run : box19788_2_gram12_left.bind (run row19788Orientation.signs 1 0xa051) = box19788_2_gram13_run0 :=
  box19788_2_gram13_run0_eq

private def box19788_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram13_run0 0 0 3 10 (-38043375499187) false).map Grid.toRows)
private def box19788_2_gram13_left : Option (Grid 12) := box19788_2_gram13_leftRows.map Grid.ofRows
private theorem box19788_2_gram13_left_eq : splitChild? row19788Orientation.signs box19788_2_gram13_run0 0 0 3 10 (-38043375499187) false = box19788_2_gram13_left := by decide +kernel

private def box19788_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram13_run0 0 0 3 10 (-38043375499187) true).map Grid.toRows)
private def box19788_2_gram13_right : Option (Grid 12) := box19788_2_gram13_rightRows.map Grid.ofRows
private theorem box19788_2_gram13_right_eq : splitChild? row19788Orientation.signs box19788_2_gram13_run0 0 0 3 10 (-38043375499187) true = box19788_2_gram13_right := by decide +kernel

private def box19788_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram13_left.bind (run row19788Orientation.signs 8 0x6320a25360525021213032a0a073a253))).map Grid.toRows)
private def box19788_2_gram14_run0 : Option (Grid 12) := box19788_2_gram14_run0Rows.map Grid.ofRows
private theorem box19788_2_gram14_run0_eq : (box19788_2_gram13_left.bind (run row19788Orientation.signs 8 0x6320a25360525021213032a0a073a253)) = box19788_2_gram14_run0 := by decide +kernel

private theorem box19788_2_gram14_run : box19788_2_gram13_left.bind (run row19788Orientation.signs 8 0x6320a25360525021213032a0a073a253) = box19788_2_gram14_run0 :=
  box19788_2_gram14_run0_eq

private def box19788_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram14_run0 0 0 1 10 (146723114646387) false).map Grid.toRows)
private def box19788_2_gram14_left : Option (Grid 12) := box19788_2_gram14_leftRows.map Grid.ofRows
private theorem box19788_2_gram14_left_eq : splitChild? row19788Orientation.signs box19788_2_gram14_run0 0 0 1 10 (146723114646387) false = box19788_2_gram14_left := by decide +kernel

private def box19788_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram14_run0 0 0 1 10 (146723114646387) true).map Grid.toRows)
private def box19788_2_gram14_right : Option (Grid 12) := box19788_2_gram14_rightRows.map Grid.ofRows
private theorem box19788_2_gram14_right_eq : splitChild? row19788Orientation.signs box19788_2_gram14_run0 0 0 1 10 (146723114646387) true = box19788_2_gram14_right := by decide +kernel

private def box19788_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram14_left.bind (run row19788Orientation.signs 21 0x10535362502121303210637575a3215353622130321021535362321021a5a253536265322130321021a5))).map Grid.toRows)
private def box19788_2_gram15_run0 : Option (Grid 12) := box19788_2_gram15_run0Rows.map Grid.ofRows
private theorem box19788_2_gram15_run0_eq : (box19788_2_gram14_left.bind (run row19788Orientation.signs 21 0x10535362502121303210637575a3215353622130321021535362321021a5a253536265322130321021a5)) = box19788_2_gram15_run0 := by decide +kernel

private theorem box19788_2_gram15_run : box19788_2_gram14_left.bind (run row19788Orientation.signs 21 0x10535362502121303210637575a3215353622130321021535362321021a5a253536265322130321021a5) = box19788_2_gram15_run0 :=
  box19788_2_gram15_run0_eq

def box19788_2_gram15 : Tree 12 := .close 21 0x10535362502121303210637575a3215353622130321021535362321021a5a253536265322130321021a5
private theorem box19788_2_gram15_checked : box19788_2_gram15.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box19788_2_gram15_run (by decide +kernel)

private def box19788_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram14_right.bind (run row19788Orientation.signs 32 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3a25321535362b652b052605265326032b251a0514051b3415031502132a021306320b4a5b3a56375a25321535362653254b1534132a0b1a554a143a1a051a031))).map Grid.toRows)
private def box19788_2_gram16_run0 : Option (Grid 12) := box19788_2_gram16_run0Rows.map Grid.ofRows
private theorem box19788_2_gram16_run0_eq : (box19788_2_gram14_right.bind (run row19788Orientation.signs 32 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3a25321535362b652b052605265326032b251a0514051b3415031502132a021306320b4a5b3a56375a25321535362653254b1534132a0b1a554a143a1a051a031)) = box19788_2_gram16_run0 := by decide +kernel

private def box19788_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram16_run0.bind (run row19788Orientation.signs 32 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3))).map Grid.toRows)
private def box19788_2_gram16_run32 : Option (Grid 12) := box19788_2_gram16_run32Rows.map Grid.ofRows
private theorem box19788_2_gram16_run32_eq : (box19788_2_gram16_run0.bind (run row19788Orientation.signs 32 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3)) = box19788_2_gram16_run32 := by decide +kernel

private def box19788_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram16_run32.bind (run row19788Orientation.signs 19 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b054))).map Grid.toRows)
private def box19788_2_gram16_run64 : Option (Grid 12) := box19788_2_gram16_run64Rows.map Grid.ofRows
private theorem box19788_2_gram16_run64_eq : (box19788_2_gram16_run32.bind (run row19788Orientation.signs 19 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b054)) = box19788_2_gram16_run64 := by decide +kernel

private theorem box19788_2_gram16_run : box19788_2_gram14_right.bind (run row19788Orientation.signs 83 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3a25321535362b652b052605265326032b251a0514051b3415031502132a021306320b4a5b3a56375a25321535362653254b1534132a0b1a554a143a1a051a031) = box19788_2_gram16_run64 :=
  run_from_eq row19788Orientation.signs 32 51 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3a25321535362b652b052605265326032b251a0514051b3415031502132a021306320b4a5b3a56375a25321535362653254b1534132a0b1a554a143a1a051a031 box19788_2_gram16_run0_eq (run_from_eq row19788Orientation.signs 32 19 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3 box19788_2_gram16_run32_eq (box19788_2_gram16_run64_eq))

def box19788_2_gram16 : Tree 12 := .close 83 0x6498849686b5869485a35362b652653264b1b251b621a8b084b084a021303210637561b4b05421535362b6526152b052653264b140b1b251b051a0515031b621502121303210b2a5637561b4a25321535362653264b1b67132a02130612032106375b054b7a3a25321535362b652b052605265326032b251a0514051b3415031502132a021306320b4a5b3a56375a25321535362653254b1534132a0b1a554a143a1a051a031
private theorem box19788_2_gram16_checked : box19788_2_gram16.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box19788_2_gram16_run (by decide +kernel)

def box19788_2_gram14 : Tree 12 := .split 8 0x6320a25360525021213032a0a073a253 1 10 (146723114646387) box19788_2_gram15 box19788_2_gram16
private theorem box19788_2_gram14_checked : box19788_2_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box19788_2_gram14_run box19788_2_gram14_left_eq box19788_2_gram14_right_eq box19788_2_gram15_checked box19788_2_gram16_checked

private def box19788_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram13_right.bind (run row19788Orientation.signs 20 0x53626532635161203210637575a32153536265326032657132a075a3a253a05150316320321053a7))).map Grid.toRows)
private def box19788_2_gram17_run0 : Option (Grid 12) := box19788_2_gram17_run0Rows.map Grid.ofRows
private theorem box19788_2_gram17_run0_eq : (box19788_2_gram13_right.bind (run row19788Orientation.signs 20 0x53626532635161203210637575a32153536265326032657132a075a3a253a05150316320321053a7)) = box19788_2_gram17_run0 := by decide +kernel

private theorem box19788_2_gram17_run : box19788_2_gram13_right.bind (run row19788Orientation.signs 20 0x53626532635161203210637575a32153536265326032657132a075a3a253a05150316320321053a7) = box19788_2_gram17_run0 :=
  box19788_2_gram17_run0_eq

def box19788_2_gram17 : Tree 12 := .close 20 0x53626532635161203210637575a32153536265326032657132a075a3a253a05150316320321053a7
private theorem box19788_2_gram17_checked : box19788_2_gram17.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box19788_2_gram17_run (by decide +kernel)

def box19788_2_gram13 : Tree 12 := .split 1 0xa051 3 10 (-38043375499187) box19788_2_gram14 box19788_2_gram17
private theorem box19788_2_gram13_checked : box19788_2_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box19788_2_gram13_run box19788_2_gram13_left_eq box19788_2_gram13_right_eq box19788_2_gram14_checked box19788_2_gram17_checked

private theorem box19788_2_gram18_run : box19788_2_gram12_right.bind (run row19788Orientation.signs 0 0x0) = box19788_2_gram12_right :=
  run_from_zero row19788Orientation.signs 0 box19788_2_gram12_right

private def box19788_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram12_right 0 0 3 10 (-38043375499187) false).map Grid.toRows)
private def box19788_2_gram18_left : Option (Grid 12) := box19788_2_gram18_leftRows.map Grid.ofRows
private theorem box19788_2_gram18_left_eq : splitChild? row19788Orientation.signs box19788_2_gram12_right 0 0 3 10 (-38043375499187) false = box19788_2_gram18_left := by decide +kernel

private def box19788_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_2_gram12_right 0 0 3 10 (-38043375499187) true).map Grid.toRows)
private def box19788_2_gram18_right : Option (Grid 12) := box19788_2_gram18_rightRows.map Grid.ofRows
private theorem box19788_2_gram18_right_eq : splitChild? row19788Orientation.signs box19788_2_gram12_right 0 0 3 10 (-38043375499187) true = box19788_2_gram18_right := by decide +kernel

private def box19788_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram18_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_2_gram19_run0 : Option (Grid 12) := box19788_2_gram19_run0Rows.map Grid.ofRows
private theorem box19788_2_gram19_run0_eq : (box19788_2_gram18_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_2_gram19_run0 := by decide +kernel

private theorem box19788_2_gram19_run : box19788_2_gram18_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_2_gram19_run0 :=
  box19788_2_gram19_run0_eq

def box19788_2_gram19 : Tree 12 := .close 1 0xa031
private theorem box19788_2_gram19_checked : box19788_2_gram19.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box19788_2_gram19_run (by decide +kernel)

private def box19788_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_2_gram18_right.bind (run row19788Orientation.signs 26 0x536265323210637575a321535362653221303210637575a321535362653232a0632032106375a2536052a051503153a7a17575a3))).map Grid.toRows)
private def box19788_2_gram20_run0 : Option (Grid 12) := box19788_2_gram20_run0Rows.map Grid.ofRows
private theorem box19788_2_gram20_run0_eq : (box19788_2_gram18_right.bind (run row19788Orientation.signs 26 0x536265323210637575a321535362653221303210637575a321535362653232a0632032106375a2536052a051503153a7a17575a3)) = box19788_2_gram20_run0 := by decide +kernel

private theorem box19788_2_gram20_run : box19788_2_gram18_right.bind (run row19788Orientation.signs 26 0x536265323210637575a321535362653221303210637575a321535362653232a0632032106375a2536052a051503153a7a17575a3) = box19788_2_gram20_run0 :=
  box19788_2_gram20_run0_eq

def box19788_2_gram20 : Tree 12 := .close 26 0x536265323210637575a321535362653221303210637575a321535362653232a0632032106375a2536052a051503153a7a17575a3
private theorem box19788_2_gram20_checked : box19788_2_gram20.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box19788_2_gram20_run (by decide +kernel)

def box19788_2_gram18 : Tree 12 := .split 0 0x0 3 10 (-38043375499187) box19788_2_gram19 box19788_2_gram20
private theorem box19788_2_gram18_checked : box19788_2_gram18.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box19788_2_gram18_run box19788_2_gram18_left_eq box19788_2_gram18_right_eq box19788_2_gram19_checked box19788_2_gram20_checked

def box19788_2_gram12 : Tree 12 := .split 0 0x0 1 10 (166114140050695) box19788_2_gram13 box19788_2_gram18
private theorem box19788_2_gram12_checked : box19788_2_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_2_gram12_run box19788_2_gram12_left_eq box19788_2_gram12_right_eq box19788_2_gram13_checked box19788_2_gram18_checked

def box19788_2_gram4 : Tree 12 := .split 0 0x0 3 10 (-60333221074487) box19788_2_gram5 box19788_2_gram12
private theorem box19788_2_gram4_checked : box19788_2_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_2_gram4_run box19788_2_gram4_left_eq box19788_2_gram4_right_eq box19788_2_gram5_checked box19788_2_gram12_checked

def box19788_2_gram2 : Tree 12 := .split 0 0x0 1 10 (127332089242079) box19788_2_gram3 box19788_2_gram4
private theorem box19788_2_gram2_checked : box19788_2_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_2_gram2_run box19788_2_gram2_left_eq box19788_2_gram2_right_eq box19788_2_gram3_checked box19788_2_gram4_checked

def box19788_2_gram0 : Tree 12 := .split 22 0x2130321021536571612032102153605260325021213032102153705150212130321063756175215321303210 3 10 (-104912912225087) box19788_2_gram1 box19788_2_gram2
private theorem box19788_2_gram0_checked : box19788_2_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_2_start = true :=
  Tree.checkToFrom_split_eq box19788_2_gram0_run box19788_2_gram0_left_eq box19788_2_gram0_right_eq box19788_2_gram1_checked box19788_2_gram2_checked

def box19788_2 : CoherenceTree 12 := .box box19788_2_gram0

theorem box19788_2_checked : box19788_2.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19788_2_gram0)
    box19788_2_start_eq box19788_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
