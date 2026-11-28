module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11156_4_start : Option (Grid 12) := box11156_4_startRows.map Grid.ofRows
private theorem box11156_4_start_eq : (some (angleStart row11156Pattern row11156Cuts (205265626766245, 205635062673177))) = box11156_4_start := by decide +kernel

private def box11156_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_start.bind (run row11156Orientation.signs 5 0x3210214087a9a0427261))).map Grid.toRows)
private def box11156_4_gram0_run0 : Option (Grid 12) := box11156_4_gram0_run0Rows.map Grid.ofRows
private theorem box11156_4_gram0_run0_eq : (box11156_4_start.bind (run row11156Orientation.signs 5 0x3210214087a9a0427261)) = box11156_4_gram0_run0 := by decide +kernel

private theorem box11156_4_gram0_run : box11156_4_start.bind (run row11156Orientation.signs 5 0x3210214087a9a0427261) = box11156_4_gram0_run0 :=
  box11156_4_gram0_run0_eq

private def box11156_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram0_run0 0 0 3 6 (111770001300543) false).map Grid.toRows)
private def box11156_4_gram0_left : Option (Grid 12) := box11156_4_gram0_leftRows.map Grid.ofRows
private theorem box11156_4_gram0_left_eq : splitChild? row11156Orientation.signs box11156_4_gram0_run0 0 0 3 6 (111770001300543) false = box11156_4_gram0_left := by decide +kernel

private def box11156_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram0_run0 0 0 3 6 (111770001300543) true).map Grid.toRows)
private def box11156_4_gram0_right : Option (Grid 12) := box11156_4_gram0_rightRows.map Grid.ofRows
private theorem box11156_4_gram0_right_eq : splitChild? row11156Orientation.signs box11156_4_gram0_run0 0 0 3 6 (111770001300543) true = box11156_4_gram0_right := by decide +kernel

private theorem box11156_4_gram1_run : box11156_4_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram0_left

private def box11156_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram0_left 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11156_4_gram1_left : Option (Grid 12) := box11156_4_gram1_leftRows.map Grid.ofRows
private theorem box11156_4_gram1_left_eq : splitChild? row11156Orientation.signs box11156_4_gram0_left 0 0 3 4 (100681131799397) false = box11156_4_gram1_left := by decide +kernel

private def box11156_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram0_left 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11156_4_gram1_right : Option (Grid 12) := box11156_4_gram1_rightRows.map Grid.ofRows
private theorem box11156_4_gram1_right_eq : splitChild? row11156Orientation.signs box11156_4_gram0_left 0 0 3 4 (100681131799397) true = box11156_4_gram1_right := by decide +kernel

private theorem box11156_4_gram2_run : box11156_4_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram1_left

private def box11156_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram1_left 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box11156_4_gram2_left : Option (Grid 12) := box11156_4_gram2_leftRows.map Grid.ofRows
private theorem box11156_4_gram2_left_eq : splitChild? row11156Orientation.signs box11156_4_gram1_left 0 0 3 6 (64837470614226) false = box11156_4_gram2_left := by decide +kernel

private def box11156_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram1_left 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box11156_4_gram2_right : Option (Grid 12) := box11156_4_gram2_rightRows.map Grid.ofRows
private theorem box11156_4_gram2_right_eq : splitChild? row11156Orientation.signs box11156_4_gram1_left 0 0 3 6 (64837470614226) true = box11156_4_gram2_right := by decide +kernel

private theorem box11156_4_gram3_run : box11156_4_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram2_left

private def box11156_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram2_left 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11156_4_gram3_left : Option (Grid 12) := box11156_4_gram3_leftRows.map Grid.ofRows
private theorem box11156_4_gram3_left_eq : splitChild? row11156Orientation.signs box11156_4_gram2_left 0 0 3 4 (59293035863653) false = box11156_4_gram3_left := by decide +kernel

private def box11156_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram2_left 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11156_4_gram3_right : Option (Grid 12) := box11156_4_gram3_rightRows.map Grid.ofRows
private theorem box11156_4_gram3_right_eq : splitChild? row11156Orientation.signs box11156_4_gram2_left 0 0 3 4 (59293035863653) true = box11156_4_gram3_right := by decide +kernel

private def box11156_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram3_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_4_gram4_run0 : Option (Grid 12) := box11156_4_gram4_run0Rows.map Grid.ofRows
private theorem box11156_4_gram4_run0_eq : (box11156_4_gram3_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_4_gram4_run0 := by decide +kernel

private theorem box11156_4_gram4_run : box11156_4_gram3_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_4_gram4_run0 :=
  box11156_4_gram4_run0_eq

private def box11156_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram4_run0 0 0 3 6 (41371205271068) false).map Grid.toRows)
private def box11156_4_gram4_left : Option (Grid 12) := box11156_4_gram4_leftRows.map Grid.ofRows
private theorem box11156_4_gram4_left_eq : splitChild? row11156Orientation.signs box11156_4_gram4_run0 0 0 3 6 (41371205271068) false = box11156_4_gram4_left := by decide +kernel

private def box11156_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram4_run0 0 0 3 6 (41371205271068) true).map Grid.toRows)
private def box11156_4_gram4_right : Option (Grid 12) := box11156_4_gram4_rightRows.map Grid.ofRows
private theorem box11156_4_gram4_right_eq : splitChild? row11156Orientation.signs box11156_4_gram4_run0 0 0 3 6 (41371205271068) true = box11156_4_gram4_right := by decide +kernel

private def box11156_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram4_left.bind (run row11156Orientation.signs 18 0x439884b5b4a5b873b34254bab4a5321054bab43221303210426321632130321093642163))).map Grid.toRows)
private def box11156_4_gram5_run0 : Option (Grid 12) := box11156_4_gram5_run0Rows.map Grid.ofRows
private theorem box11156_4_gram5_run0_eq : (box11156_4_gram4_left.bind (run row11156Orientation.signs 18 0x439884b5b4a5b873b34254bab4a5321054bab43221303210426321632130321093642163)) = box11156_4_gram5_run0 := by decide +kernel

private theorem box11156_4_gram5_run : box11156_4_gram4_left.bind (run row11156Orientation.signs 18 0x439884b5b4a5b873b34254bab4a5321054bab43221303210426321632130321093642163) = box11156_4_gram5_run0 :=
  box11156_4_gram5_run0_eq

def box11156_4_gram5 : Tree 12 := .close 18 0x439884b5b4a5b873b34254bab4a5321054bab43221303210426321632130321093642163
private theorem box11156_4_gram5_checked : box11156_4_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram5_run (by decide +kernel)

private def box11156_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram4_right.bind (run row11156Orientation.signs 3 0x914393646031))).map Grid.toRows)
private def box11156_4_gram6_run0 : Option (Grid 12) := box11156_4_gram6_run0Rows.map Grid.ofRows
private theorem box11156_4_gram6_run0_eq : (box11156_4_gram4_right.bind (run row11156Orientation.signs 3 0x914393646031)) = box11156_4_gram6_run0 := by decide +kernel

private theorem box11156_4_gram6_run : box11156_4_gram4_right.bind (run row11156Orientation.signs 3 0x914393646031) = box11156_4_gram6_run0 :=
  box11156_4_gram6_run0_eq

private def box11156_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram6_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11156_4_gram6_left : Option (Grid 12) := box11156_4_gram6_leftRows.map Grid.ofRows
private theorem box11156_4_gram6_left_eq : splitChild? row11156Orientation.signs box11156_4_gram6_run0 0 0 3 4 (38598987895781) false = box11156_4_gram6_left := by decide +kernel

private def box11156_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram6_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11156_4_gram6_right : Option (Grid 12) := box11156_4_gram6_rightRows.map Grid.ofRows
private theorem box11156_4_gram6_right_eq : splitChild? row11156Orientation.signs box11156_4_gram6_run0 0 0 3 4 (38598987895781) true = box11156_4_gram6_right := by decide +kernel

private def box11156_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram6_left.bind (run row11156Orientation.signs 24 0xa062a631a2313240a1302130a398a1988193426340636031a3803260a098a39493649164814361439043604390414031))).map Grid.toRows)
private def box11156_4_gram7_run0 : Option (Grid 12) := box11156_4_gram7_run0Rows.map Grid.ofRows
private theorem box11156_4_gram7_run0_eq : (box11156_4_gram6_left.bind (run row11156Orientation.signs 24 0xa062a631a2313240a1302130a398a1988193426340636031a3803260a098a39493649164814361439043604390414031)) = box11156_4_gram7_run0 := by decide +kernel

private theorem box11156_4_gram7_run : box11156_4_gram6_left.bind (run row11156Orientation.signs 24 0xa062a631a2313240a1302130a398a1988193426340636031a3803260a098a39493649164814361439043604390414031) = box11156_4_gram7_run0 :=
  box11156_4_gram7_run0_eq

def box11156_4_gram7 : Tree 12 := .close 24 0xa062a631a2313240a1302130a398a1988193426340636031a3803260a098a39493649164814361439043604390414031
private theorem box11156_4_gram7_checked : box11156_4_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram7_run (by decide +kernel)

private def box11156_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram6_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_4_gram8_run0 : Option (Grid 12) := box11156_4_gram8_run0Rows.map Grid.ofRows
private theorem box11156_4_gram8_run0_eq : (box11156_4_gram6_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031)) = box11156_4_gram8_run0 := by decide +kernel

private theorem box11156_4_gram8_run : box11156_4_gram6_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031) = box11156_4_gram8_run0 :=
  box11156_4_gram8_run0_eq

def box11156_4_gram8 : Tree 12 := .close 9 0xa398a341a340a140a0989364904390414031
private theorem box11156_4_gram8_checked : box11156_4_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram8_run (by decide +kernel)

def box11156_4_gram6 : Tree 12 := .split 3 0x914393646031 3 4 (38598987895781) box11156_4_gram7 box11156_4_gram8
private theorem box11156_4_gram6_checked : box11156_4_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_4_gram6_run box11156_4_gram6_left_eq box11156_4_gram6_right_eq box11156_4_gram7_checked box11156_4_gram8_checked

def box11156_4_gram4 : Tree 12 := .split 2 0x32404031 3 6 (41371205271068) box11156_4_gram5 box11156_4_gram6
private theorem box11156_4_gram4_checked : box11156_4_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram4_run box11156_4_gram4_left_eq box11156_4_gram4_right_eq box11156_4_gram5_checked box11156_4_gram6_checked

private def box11156_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram3_right.bind (run row11156Orientation.signs 17 0xb4a5b34254bab4a554bab4a5a34154bab4a5213054ba2143a142b432324093644031))).map Grid.toRows)
private def box11156_4_gram9_run0 : Option (Grid 12) := box11156_4_gram9_run0Rows.map Grid.ofRows
private theorem box11156_4_gram9_run0_eq : (box11156_4_gram3_right.bind (run row11156Orientation.signs 17 0xb4a5b34254bab4a554bab4a5a34154bab4a5213054ba2143a142b432324093644031)) = box11156_4_gram9_run0 := by decide +kernel

private theorem box11156_4_gram9_run : box11156_4_gram3_right.bind (run row11156Orientation.signs 17 0xb4a5b34254bab4a554bab4a5a34154bab4a5213054ba2143a142b432324093644031) = box11156_4_gram9_run0 :=
  box11156_4_gram9_run0_eq

private def box11156_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram9_run0 0 0 3 6 (41371205271068) false).map Grid.toRows)
private def box11156_4_gram9_left : Option (Grid 12) := box11156_4_gram9_leftRows.map Grid.ofRows
private theorem box11156_4_gram9_left_eq : splitChild? row11156Orientation.signs box11156_4_gram9_run0 0 0 3 6 (41371205271068) false = box11156_4_gram9_left := by decide +kernel

private def box11156_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram9_run0 0 0 3 6 (41371205271068) true).map Grid.toRows)
private def box11156_4_gram9_right : Option (Grid 12) := box11156_4_gram9_rightRows.map Grid.ofRows
private theorem box11156_4_gram9_right_eq : splitChild? row11156Orientation.signs box11156_4_gram9_run0 0 0 3 6 (41371205271068) true = box11156_4_gram9_right := by decide +kernel

private def box11156_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram9_left.bind (run row11156Orientation.signs 3 0xa14293642163))).map Grid.toRows)
private def box11156_4_gram10_run0 : Option (Grid 12) := box11156_4_gram10_run0Rows.map Grid.ofRows
private theorem box11156_4_gram10_run0_eq : (box11156_4_gram9_left.bind (run row11156Orientation.signs 3 0xa14293642163)) = box11156_4_gram10_run0 := by decide +kernel

private theorem box11156_4_gram10_run : box11156_4_gram9_left.bind (run row11156Orientation.signs 3 0xa14293642163) = box11156_4_gram10_run0 :=
  box11156_4_gram10_run0_eq

private def box11156_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram10_run0 0 0 3 4 (79987083831525) false).map Grid.toRows)
private def box11156_4_gram10_left : Option (Grid 12) := box11156_4_gram10_leftRows.map Grid.ofRows
private theorem box11156_4_gram10_left_eq : splitChild? row11156Orientation.signs box11156_4_gram10_run0 0 0 3 4 (79987083831525) false = box11156_4_gram10_left := by decide +kernel

private def box11156_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram10_run0 0 0 3 4 (79987083831525) true).map Grid.toRows)
private def box11156_4_gram10_right : Option (Grid 12) := box11156_4_gram10_rightRows.map Grid.ofRows
private theorem box11156_4_gram10_right_eq : splitChild? row11156Orientation.signs box11156_4_gram10_run0 0 0 3 4 (79987083831525) true = box11156_4_gram10_right := by decide +kernel

private def box11156_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram10_left.bind (run row11156Orientation.signs 14 0x30a993a890a8a398a098a3b5936490435342a341a041904140313240))).map Grid.toRows)
private def box11156_4_gram11_run0 : Option (Grid 12) := box11156_4_gram11_run0Rows.map Grid.ofRows
private theorem box11156_4_gram11_run0_eq : (box11156_4_gram10_left.bind (run row11156Orientation.signs 14 0x30a993a890a8a398a098a3b5936490435342a341a041904140313240)) = box11156_4_gram11_run0 := by decide +kernel

private theorem box11156_4_gram11_run : box11156_4_gram10_left.bind (run row11156Orientation.signs 14 0x30a993a890a8a398a098a3b5936490435342a341a041904140313240) = box11156_4_gram11_run0 :=
  box11156_4_gram11_run0_eq

def box11156_4_gram11 : Tree 12 := .close 14 0x30a993a890a8a398a098a3b5936490435342a341a041904140313240
private theorem box11156_4_gram11_checked : box11156_4_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram11_run (by decide +kernel)

private def box11156_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram10_right.bind (run row11156Orientation.signs 13 0x30a993a890a8a398a09893649043a342a042a341a04190414231))).map Grid.toRows)
private def box11156_4_gram12_run0 : Option (Grid 12) := box11156_4_gram12_run0Rows.map Grid.ofRows
private theorem box11156_4_gram12_run0_eq : (box11156_4_gram10_right.bind (run row11156Orientation.signs 13 0x30a993a890a8a398a09893649043a342a042a341a04190414231)) = box11156_4_gram12_run0 := by decide +kernel

private theorem box11156_4_gram12_run : box11156_4_gram10_right.bind (run row11156Orientation.signs 13 0x30a993a890a8a398a09893649043a342a042a341a04190414231) = box11156_4_gram12_run0 :=
  box11156_4_gram12_run0_eq

def box11156_4_gram12 : Tree 12 := .close 13 0x30a993a890a8a398a09893649043a342a042a341a04190414231
private theorem box11156_4_gram12_checked : box11156_4_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram12_run (by decide +kernel)

def box11156_4_gram10 : Tree 12 := .split 3 0xa14293642163 3 4 (79987083831525) box11156_4_gram11 box11156_4_gram12
private theorem box11156_4_gram10_checked : box11156_4_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram10_run box11156_4_gram10_left_eq box11156_4_gram10_right_eq box11156_4_gram11_checked box11156_4_gram12_checked

private def box11156_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram9_right.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b13054baa398b376a3b5b4a5a2549362b3425342b042b632b43254bab376b4a5b632b43254bab376b673b632b432b376b673b0737263706392439362b342b6326031))).map Grid.toRows)
private def box11156_4_gram13_run0 : Option (Grid 12) := box11156_4_gram13_run0Rows.map Grid.ofRows
private theorem box11156_4_gram13_run0_eq : (box11156_4_gram9_right.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b13054baa398b376a3b5b4a5a2549362b3425342b042b632b43254bab376b4a5b632b43254bab376b673b632b432b376b673b0737263706392439362b342b6326031)) = box11156_4_gram13_run0 := by decide +kernel

private def box11156_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram13_run0.bind (run row11156Orientation.signs 13 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b130))).map Grid.toRows)
private def box11156_4_gram13_run32 : Option (Grid 12) := box11156_4_gram13_run32Rows.map Grid.ofRows
private theorem box11156_4_gram13_run32_eq : (box11156_4_gram13_run0.bind (run row11156Orientation.signs 13 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b130)) = box11156_4_gram13_run32 := by decide +kernel

private theorem box11156_4_gram13_run : box11156_4_gram9_right.bind (run row11156Orientation.signs 45 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b13054baa398b376a3b5b4a5a2549362b3425342b042b632b43254bab376b4a5b632b43254bab376b673b632b432b376b673b0737263706392439362b342b6326031) = box11156_4_gram13_run32 :=
  run_from_eq row11156Orientation.signs 32 13 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b13054baa398b376a3b5b4a5a2549362b3425342b042b632b43254bab376b4a5b632b43254bab376b673b632b432b376b673b0737263706392439362b342b6326031 box11156_4_gram13_run0_eq (box11156_4_gram13_run32_eq)

def box11156_4_gram13 : Tree 12 := .close 45 0x21b7b176b2a5b1a4a254b673a243b342b142b632b432a132b13054baa398b376a3b5b4a5a2549362b3425342b042b632b43254bab376b4a5b632b43254bab376b673b632b432b376b673b0737263706392439362b342b6326031
private theorem box11156_4_gram13_checked : box11156_4_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram13_run (by decide +kernel)

def box11156_4_gram9 : Tree 12 := .split 17 0xb4a5b34254bab4a554bab4a5a34154bab4a5213054ba2143a142b432324093644031 3 6 (41371205271068) box11156_4_gram10 box11156_4_gram13
private theorem box11156_4_gram9_checked : box11156_4_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_4_gram9_run box11156_4_gram9_left_eq box11156_4_gram9_right_eq box11156_4_gram10_checked box11156_4_gram13_checked

def box11156_4_gram3 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11156_4_gram4 box11156_4_gram9
private theorem box11156_4_gram3_checked : box11156_4_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram3_run box11156_4_gram3_left_eq box11156_4_gram3_right_eq box11156_4_gram4_checked box11156_4_gram9_checked

private theorem box11156_4_gram14_run : box11156_4_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram2_right

private def box11156_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram2_right 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11156_4_gram14_left : Option (Grid 12) := box11156_4_gram14_leftRows.map Grid.ofRows
private theorem box11156_4_gram14_left_eq : splitChild? row11156Orientation.signs box11156_4_gram2_right 0 0 3 4 (59293035863653) false = box11156_4_gram14_left := by decide +kernel

private def box11156_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram2_right 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11156_4_gram14_right : Option (Grid 12) := box11156_4_gram14_rightRows.map Grid.ofRows
private theorem box11156_4_gram14_right_eq : splitChild? row11156Orientation.signs box11156_4_gram2_right 0 0 3 4 (59293035863653) true = box11156_4_gram14_right := by decide +kernel

private theorem box11156_4_gram15_run : box11156_4_gram14_left.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram14_left :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram14_left

private def box11156_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram14_left 0 0 3 6 (88303735957384) false).map Grid.toRows)
private def box11156_4_gram15_left : Option (Grid 12) := box11156_4_gram15_leftRows.map Grid.ofRows
private theorem box11156_4_gram15_left_eq : splitChild? row11156Orientation.signs box11156_4_gram14_left 0 0 3 6 (88303735957384) false = box11156_4_gram15_left := by decide +kernel

private def box11156_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram14_left 0 0 3 6 (88303735957384) true).map Grid.toRows)
private def box11156_4_gram15_right : Option (Grid 12) := box11156_4_gram15_rightRows.map Grid.ofRows
private theorem box11156_4_gram15_right_eq : splitChild? row11156Orientation.signs box11156_4_gram14_left 0 0 3 6 (88303735957384) true = box11156_4_gram15_right := by decide +kernel

private def box11156_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram15_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_4_gram16_run0 : Option (Grid 12) := box11156_4_gram16_run0Rows.map Grid.ofRows
private theorem box11156_4_gram16_run0_eq : (box11156_4_gram15_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_4_gram16_run0 := by decide +kernel

private theorem box11156_4_gram16_run : box11156_4_gram15_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_4_gram16_run0 :=
  box11156_4_gram16_run0_eq

private def box11156_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram16_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11156_4_gram16_left : Option (Grid 12) := box11156_4_gram16_leftRows.map Grid.ofRows
private theorem box11156_4_gram16_left_eq : splitChild? row11156Orientation.signs box11156_4_gram16_run0 0 0 3 4 (38598987895781) false = box11156_4_gram16_left := by decide +kernel

private def box11156_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram16_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11156_4_gram16_right : Option (Grid 12) := box11156_4_gram16_rightRows.map Grid.ofRows
private theorem box11156_4_gram16_right_eq : splitChild? row11156Orientation.signs box11156_4_gram16_run0 0 0 3 4 (38598987895781) true = box11156_4_gram16_right := by decide +kernel

private def box11156_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram16_left.bind (run row11156Orientation.signs 32 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5b2a542a5a254a7638463a263a643a36154ba86a9a643b432a130a620b3a461948493a943a243a1439143a043a3986031a380a098904332409364a34190414031))).map Grid.toRows)
private def box11156_4_gram17_run0 : Option (Grid 12) := box11156_4_gram17_run0Rows.map Grid.ofRows
private theorem box11156_4_gram17_run0_eq : (box11156_4_gram16_left.bind (run row11156Orientation.signs 32 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5b2a542a5a254a7638463a263a643a36154ba86a9a643b432a130a620b3a461948493a943a243a1439143a043a3986031a380a098904332409364a34190414031)) = box11156_4_gram17_run0 := by decide +kernel

private def box11156_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram17_run0.bind (run row11156Orientation.signs 16 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5))).map Grid.toRows)
private def box11156_4_gram17_run32 : Option (Grid 12) := box11156_4_gram17_run32Rows.map Grid.ofRows
private theorem box11156_4_gram17_run32_eq : (box11156_4_gram17_run0.bind (run row11156Orientation.signs 16 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5)) = box11156_4_gram17_run32 := by decide +kernel

private theorem box11156_4_gram17_run : box11156_4_gram16_left.bind (run row11156Orientation.signs 48 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5b2a542a5a254a7638463a263a643a36154ba86a9a643b432a130a620b3a461948493a943a243a1439143a043a3986031a380a098904332409364a34190414031) = box11156_4_gram17_run32 :=
  run_from_eq row11156Orientation.signs 32 16 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5b2a542a5a254a7638463a263a643a36154ba86a9a643b432a130a620b3a461948493a943a243a1439143a043a3986031a380a098904332409364a34190414031 box11156_4_gram17_run0_eq (box11156_4_gram17_run32_eq)

def box11156_4_gram17 : Tree 12 := .close 48 0x32b6b386b2858254b683b873b673876384638243b342324054ba86a987a6b4a5b2a542a5a254a7638463a263a643a36154ba86a9a643b432a130a620b3a461948493a943a243a1439143a043a3986031a380a098904332409364a34190414031
private theorem box11156_4_gram17_checked : box11156_4_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram17_run (by decide +kernel)

private def box11156_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram16_right.bind (run row11156Orientation.signs 23 0xb2a3b2737263a243b372b342a341a140a39832b7a08484937263b342a3403240a098b4a593645463904390414031))).map Grid.toRows)
private def box11156_4_gram18_run0 : Option (Grid 12) := box11156_4_gram18_run0Rows.map Grid.ofRows
private theorem box11156_4_gram18_run0_eq : (box11156_4_gram16_right.bind (run row11156Orientation.signs 23 0xb2a3b2737263a243b372b342a341a140a39832b7a08484937263b342a3403240a098b4a593645463904390414031)) = box11156_4_gram18_run0 := by decide +kernel

private theorem box11156_4_gram18_run : box11156_4_gram16_right.bind (run row11156Orientation.signs 23 0xb2a3b2737263a243b372b342a341a140a39832b7a08484937263b342a3403240a098b4a593645463904390414031) = box11156_4_gram18_run0 :=
  box11156_4_gram18_run0_eq

def box11156_4_gram18 : Tree 12 := .close 23 0xb2a3b2737263a243b372b342a341a140a39832b7a08484937263b342a3403240a098b4a593645463904390414031
private theorem box11156_4_gram18_checked : box11156_4_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram18_run (by decide +kernel)

def box11156_4_gram16 : Tree 12 := .split 1 0x9364 3 4 (38598987895781) box11156_4_gram17 box11156_4_gram18
private theorem box11156_4_gram16_checked : box11156_4_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram16_run box11156_4_gram16_left_eq box11156_4_gram16_right_eq box11156_4_gram17_checked box11156_4_gram18_checked

private theorem box11156_4_gram19_run : box11156_4_gram15_right.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram15_right :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram15_right

private def box11156_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram15_right 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11156_4_gram19_left : Option (Grid 12) := box11156_4_gram19_leftRows.map Grid.ofRows
private theorem box11156_4_gram19_left_eq : splitChild? row11156Orientation.signs box11156_4_gram15_right 0 0 3 4 (38598987895781) false = box11156_4_gram19_left := by decide +kernel

private def box11156_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram15_right 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11156_4_gram19_right : Option (Grid 12) := box11156_4_gram19_rightRows.map Grid.ofRows
private theorem box11156_4_gram19_right_eq : splitChild? row11156Orientation.signs box11156_4_gram15_right 0 0 3 4 (38598987895781) true = box11156_4_gram19_right := by decide +kernel

private def box11156_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram19_left.bind (run row11156Orientation.signs 9 0x7432a0987263904332409364a34190414031))).map Grid.toRows)
private def box11156_4_gram20_run0 : Option (Grid 12) := box11156_4_gram20_run0Rows.map Grid.ofRows
private theorem box11156_4_gram20_run0_eq : (box11156_4_gram19_left.bind (run row11156Orientation.signs 9 0x7432a0987263904332409364a34190414031)) = box11156_4_gram20_run0 := by decide +kernel

private theorem box11156_4_gram20_run : box11156_4_gram19_left.bind (run row11156Orientation.signs 9 0x7432a0987263904332409364a34190414031) = box11156_4_gram20_run0 :=
  box11156_4_gram20_run0_eq

private def box11156_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram20_run0 0 0 3 6 (100036868628963) false).map Grid.toRows)
private def box11156_4_gram20_left : Option (Grid 12) := box11156_4_gram20_leftRows.map Grid.ofRows
private theorem box11156_4_gram20_left_eq : splitChild? row11156Orientation.signs box11156_4_gram20_run0 0 0 3 6 (100036868628963) false = box11156_4_gram20_left := by decide +kernel

private def box11156_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram20_run0 0 0 3 6 (100036868628963) true).map Grid.toRows)
private def box11156_4_gram20_right : Option (Grid 12) := box11156_4_gram20_rightRows.map Grid.ofRows
private theorem box11156_4_gram20_right_eq : splitChild? row11156Orientation.signs box11156_4_gram20_run0 0 0 3 6 (100036868628963) true = box11156_4_gram20_right := by decide +kernel

private def box11156_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram20_left.bind (run row11156Orientation.signs 32 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5b2a5b3a4a254b43254ba87a986a9b4a6b3a4a763a163a643a243a1432170a398a3406194a0848493b6739143b342b4a5a6749364746354637263706360436031))).map Grid.toRows)
private def box11156_4_gram21_run0 : Option (Grid 12) := box11156_4_gram21_run0Rows.map Grid.ofRows
private theorem box11156_4_gram21_run0_eq : (box11156_4_gram20_left.bind (run row11156Orientation.signs 32 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5b2a5b3a4a254b43254ba87a986a9b4a6b3a4a763a163a643a243a1432170a398a3406194a0848493b6739143b342b4a5a6749364746354637263706360436031)) = box11156_4_gram21_run0 := by decide +kernel

private def box11156_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram21_run0.bind (run row11156Orientation.signs 23 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5))).map Grid.toRows)
private def box11156_4_gram21_run32 : Option (Grid 12) := box11156_4_gram21_run32Rows.map Grid.ofRows
private theorem box11156_4_gram21_run32_eq : (box11156_4_gram21_run0.bind (run row11156Orientation.signs 23 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5)) = box11156_4_gram21_run32 := by decide +kernel

private theorem box11156_4_gram21_run : box11156_4_gram20_left.bind (run row11156Orientation.signs 55 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5b2a5b3a4a254b43254ba87a986a9b4a6b3a4a763a163a643a243a1432170a398a3406194a0848493b6739143b342b4a5a6749364746354637263706360436031) = box11156_4_gram21_run32 :=
  run_from_eq row11156Orientation.signs 32 23 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5b2a5b3a4a254b43254ba87a986a9b4a6b3a4a763a163a643a243a1432170a398a3406194a0848493b6739143b342b4a5a6749364746354637263706360436031 box11156_4_gram21_run0_eq (box11156_4_gram21_run32_eq)

def box11156_4_gram21 : Tree 12 := .close 55 0xb873b372b36272b1b671b1a6b2a5b3a4a254b1837183b873b67387638163a643a243b342b432a36154ba81a6b4a5b2a5b3a4a254b43254ba87a986a9b4a6b3a4a763a163a643a243a1432170a398a3406194a0848493b6739143b342b4a5a6749364746354637263706360436031
private theorem box11156_4_gram21_checked : box11156_4_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram21_run (by decide +kernel)

private def box11156_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram20_right.bind (run row11156Orientation.signs 6 0xa380a0848493b4a593645463))).map Grid.toRows)
private def box11156_4_gram22_run0 : Option (Grid 12) := box11156_4_gram22_run0Rows.map Grid.ofRows
private theorem box11156_4_gram22_run0_eq : (box11156_4_gram20_right.bind (run row11156Orientation.signs 6 0xa380a0848493b4a593645463)) = box11156_4_gram22_run0 := by decide +kernel

private theorem box11156_4_gram22_run : box11156_4_gram20_right.bind (run row11156Orientation.signs 6 0xa380a0848493b4a593645463) = box11156_4_gram22_run0 :=
  box11156_4_gram22_run0_eq

private def box11156_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram22_run0 0 0 3 4 (28251963911845) false).map Grid.toRows)
private def box11156_4_gram22_left : Option (Grid 12) := box11156_4_gram22_leftRows.map Grid.ofRows
private theorem box11156_4_gram22_left_eq : splitChild? row11156Orientation.signs box11156_4_gram22_run0 0 0 3 4 (28251963911845) false = box11156_4_gram22_left := by decide +kernel

private def box11156_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram22_run0 0 0 3 4 (28251963911845) true).map Grid.toRows)
private def box11156_4_gram22_right : Option (Grid 12) := box11156_4_gram22_rightRows.map Grid.ofRows
private theorem box11156_4_gram22_right_eq : splitChild? row11156Orientation.signs box11156_4_gram22_run0 0 0 3 4 (28251963911845) true = box11156_4_gram22_right := by decide +kernel

private def box11156_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram22_left.bind (run row11156Orientation.signs 32 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba86a9b1a65186b3a4b1a451a4a1648493b6737263a643b342b4327261324086a9a398a684a674a7649364849374637163706386436543814361436043a3414031))).map Grid.toRows)
private def box11156_4_gram23_run0 : Option (Grid 12) := box11156_4_gram23_run0Rows.map Grid.ofRows
private theorem box11156_4_gram23_run0_eq : (box11156_4_gram22_left.bind (run row11156Orientation.signs 32 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba86a9b1a65186b3a4b1a451a4a1648493b6737263a643b342b4327261324086a9a398a684a674a7649364849374637163706386436543814361436043a3414031)) = box11156_4_gram23_run0 := by decide +kernel

private def box11156_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram23_run0.bind (run row11156Orientation.signs 16 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba))).map Grid.toRows)
private def box11156_4_gram23_run32 : Option (Grid 12) := box11156_4_gram23_run32Rows.map Grid.ofRows
private theorem box11156_4_gram23_run32_eq : (box11156_4_gram23_run0.bind (run row11156Orientation.signs 16 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba)) = box11156_4_gram23_run32 := by decide +kernel

private theorem box11156_4_gram23_run : box11156_4_gram22_left.bind (run row11156Orientation.signs 48 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba86a9b1a65186b3a4b1a451a4a1648493b6737263a643b342b4327261324086a9a398a684a674a7649364849374637163706386436543814361436043a3414031) = box11156_4_gram23_run32 :=
  run_from_eq row11156Orientation.signs 32 16 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba86a9b1a65186b3a4b1a451a4a1648493b6737263a643b342b4327261324086a9a398a684a674a7649364849374637163706386436543814361436043a3414031 box11156_4_gram23_run0_eq (box11156_4_gram23_run32_eq)

def box11156_4_gram23 : Tree 12 := .close 48 0x32b6b376b685b2858265b873b67387638243b362b632b67187616521217065ba86a9b1a65186b3a4b1a451a4a1648493b6737263a643b342b4327261324086a9a398a684a674a7649364849374637163706386436543814361436043a3414031
private theorem box11156_4_gram23_checked : box11156_4_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram23_run (by decide +kernel)

private def box11156_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram22_right.bind (run row11156Orientation.signs 5 0xb2737263b34232404031))).map Grid.toRows)
private def box11156_4_gram24_run0 : Option (Grid 12) := box11156_4_gram24_run0Rows.map Grid.ofRows
private theorem box11156_4_gram24_run0_eq : (box11156_4_gram22_right.bind (run row11156Orientation.signs 5 0xb2737263b34232404031)) = box11156_4_gram24_run0 := by decide +kernel

private theorem box11156_4_gram24_run : box11156_4_gram22_right.bind (run row11156Orientation.signs 5 0xb2737263b34232404031) = box11156_4_gram24_run0 :=
  box11156_4_gram24_run0_eq

def box11156_4_gram24 : Tree 12 := .close 5 0xb2737263b34232404031
private theorem box11156_4_gram24_checked : box11156_4_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram24_run (by decide +kernel)

def box11156_4_gram22 : Tree 12 := .split 6 0xa380a0848493b4a593645463 3 4 (28251963911845) box11156_4_gram23 box11156_4_gram24
private theorem box11156_4_gram22_checked : box11156_4_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box11156_4_gram22_run box11156_4_gram22_left_eq box11156_4_gram22_right_eq box11156_4_gram23_checked box11156_4_gram24_checked

def box11156_4_gram20 : Tree 12 := .split 9 0x7432a0987263904332409364a34190414031 3 6 (100036868628963) box11156_4_gram21 box11156_4_gram22
private theorem box11156_4_gram20_checked : box11156_4_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram20_run box11156_4_gram20_left_eq box11156_4_gram20_right_eq box11156_4_gram21_checked box11156_4_gram22_checked

private def box11156_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram19_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_4_gram25_run0 : Option (Grid 12) := box11156_4_gram25_run0Rows.map Grid.ofRows
private theorem box11156_4_gram25_run0_eq : (box11156_4_gram19_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_4_gram25_run0 := by decide +kernel

private theorem box11156_4_gram25_run : box11156_4_gram19_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_4_gram25_run0 :=
  box11156_4_gram25_run0_eq

def box11156_4_gram25 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_4_gram25_checked : box11156_4_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram25_run (by decide +kernel)

def box11156_4_gram19 : Tree 12 := .split 0 0x0 3 4 (38598987895781) box11156_4_gram20 box11156_4_gram25
private theorem box11156_4_gram19_checked : box11156_4_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box11156_4_gram19_run box11156_4_gram19_left_eq box11156_4_gram19_right_eq box11156_4_gram20_checked box11156_4_gram25_checked

def box11156_4_gram15 : Tree 12 := .split 0 0x0 3 6 (88303735957384) box11156_4_gram16 box11156_4_gram19
private theorem box11156_4_gram15_checked : box11156_4_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram15_run box11156_4_gram15_left_eq box11156_4_gram15_right_eq box11156_4_gram16_checked box11156_4_gram19_checked

private def box11156_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram14_right.bind (run row11156Orientation.signs 32 0x42baa2b5a254b27372634263b342b43254ba63b7b376b4a5b673b342b63254bab376b4a5b673b342b63254bab4a5b342b432324054ba4263b4323240b4a554634031))).map Grid.toRows)
private def box11156_4_gram26_run0 : Option (Grid 12) := box11156_4_gram26_run0Rows.map Grid.ofRows
private theorem box11156_4_gram26_run0_eq : (box11156_4_gram14_right.bind (run row11156Orientation.signs 32 0x42baa2b5a254b27372634263b342b43254ba63b7b376b4a5b673b342b63254bab376b4a5b673b342b63254bab4a5b342b432324054ba4263b4323240b4a554634031)) = box11156_4_gram26_run0 := by decide +kernel

private def box11156_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram26_run0.bind (run row11156Orientation.signs 1 0x42ba))).map Grid.toRows)
private def box11156_4_gram26_run32 : Option (Grid 12) := box11156_4_gram26_run32Rows.map Grid.ofRows
private theorem box11156_4_gram26_run32_eq : (box11156_4_gram26_run0.bind (run row11156Orientation.signs 1 0x42ba)) = box11156_4_gram26_run32 := by decide +kernel

private theorem box11156_4_gram26_run : box11156_4_gram14_right.bind (run row11156Orientation.signs 33 0x42baa2b5a254b27372634263b342b43254ba63b7b376b4a5b673b342b63254bab376b4a5b673b342b63254bab4a5b342b432324054ba4263b4323240b4a554634031) = box11156_4_gram26_run32 :=
  run_from_eq row11156Orientation.signs 32 1 0x42baa2b5a254b27372634263b342b43254ba63b7b376b4a5b673b342b63254bab376b4a5b673b342b63254bab4a5b342b432324054ba4263b4323240b4a554634031 box11156_4_gram26_run0_eq (box11156_4_gram26_run32_eq)

def box11156_4_gram26 : Tree 12 := .close 33 0x42baa2b5a254b27372634263b342b43254ba63b7b376b4a5b673b342b63254bab376b4a5b673b342b63254bab4a5b342b432324054ba4263b4323240b4a554634031
private theorem box11156_4_gram26_checked : box11156_4_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram26_run (by decide +kernel)

def box11156_4_gram14 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11156_4_gram15 box11156_4_gram26
private theorem box11156_4_gram14_checked : box11156_4_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_4_gram14_run box11156_4_gram14_left_eq box11156_4_gram14_right_eq box11156_4_gram15_checked box11156_4_gram26_checked

def box11156_4_gram2 : Tree 12 := .split 0 0x0 3 6 (64837470614226) box11156_4_gram3 box11156_4_gram14
private theorem box11156_4_gram2_checked : box11156_4_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram2_run box11156_4_gram2_left_eq box11156_4_gram2_right_eq box11156_4_gram3_checked box11156_4_gram14_checked

private def box11156_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_4_gram27_run0 : Option (Grid 12) := box11156_4_gram27_run0Rows.map Grid.ofRows
private theorem box11156_4_gram27_run0_eq : (box11156_4_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_4_gram27_run0 := by decide +kernel

private theorem box11156_4_gram27_run : box11156_4_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_4_gram27_run0 :=
  box11156_4_gram27_run0_eq

def box11156_4_gram27 : Tree 12 := .close 1 0x3041
private theorem box11156_4_gram27_checked : box11156_4_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram27_run (by decide +kernel)

def box11156_4_gram1 : Tree 12 := .split 0 0x0 3 4 (100681131799397) box11156_4_gram2 box11156_4_gram27
private theorem box11156_4_gram1_checked : box11156_4_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram1_run box11156_4_gram1_left_eq box11156_4_gram1_right_eq box11156_4_gram2_checked box11156_4_gram27_checked

private def box11156_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram0_right.bind (run row11156Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11156_4_gram28_run0 : Option (Grid 12) := box11156_4_gram28_run0Rows.map Grid.ofRows
private theorem box11156_4_gram28_run0_eq : (box11156_4_gram0_right.bind (run row11156Orientation.signs 1 0x4362)) = box11156_4_gram28_run0 := by decide +kernel

private theorem box11156_4_gram28_run : box11156_4_gram0_right.bind (run row11156Orientation.signs 1 0x4362) = box11156_4_gram28_run0 :=
  box11156_4_gram28_run0_eq

private def box11156_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram28_run0 0 0 3 4 (73597145592400) false).map Grid.toRows)
private def box11156_4_gram28_left : Option (Grid 12) := box11156_4_gram28_leftRows.map Grid.ofRows
private theorem box11156_4_gram28_left_eq : splitChild? row11156Orientation.signs box11156_4_gram28_run0 0 0 3 4 (73597145592400) false = box11156_4_gram28_left := by decide +kernel

private def box11156_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram28_run0 0 0 3 4 (73597145592400) true).map Grid.toRows)
private def box11156_4_gram28_right : Option (Grid 12) := box11156_4_gram28_rightRows.map Grid.ofRows
private theorem box11156_4_gram28_right_eq : splitChild? row11156Orientation.signs box11156_4_gram28_run0 0 0 3 4 (73597145592400) true = box11156_4_gram28_right := by decide +kernel

private theorem box11156_4_gram29_run : box11156_4_gram28_left.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram28_left :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram28_left

private def box11156_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram28_left 0 0 3 6 (144680911785258) false).map Grid.toRows)
private def box11156_4_gram29_left : Option (Grid 12) := box11156_4_gram29_leftRows.map Grid.ofRows
private theorem box11156_4_gram29_left_eq : splitChild? row11156Orientation.signs box11156_4_gram28_left 0 0 3 6 (144680911785258) false = box11156_4_gram29_left := by decide +kernel

private def box11156_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram28_left 0 0 3 6 (144680911785258) true).map Grid.toRows)
private def box11156_4_gram29_right : Option (Grid 12) := box11156_4_gram29_rightRows.map Grid.ofRows
private theorem box11156_4_gram29_right_eq : splitChild? row11156Orientation.signs box11156_4_gram28_left 0 0 3 6 (144680911785258) true = box11156_4_gram29_right := by decide +kernel

private theorem box11156_4_gram30_run : box11156_4_gram29_left.bind (run row11156Orientation.signs 0 0x0) = box11156_4_gram29_left :=
  run_from_zero row11156Orientation.signs 0 box11156_4_gram29_left

private def box11156_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram29_left 0 0 3 4 (45751042760155) false).map Grid.toRows)
private def box11156_4_gram30_left : Option (Grid 12) := box11156_4_gram30_leftRows.map Grid.ofRows
private theorem box11156_4_gram30_left_eq : splitChild? row11156Orientation.signs box11156_4_gram29_left 0 0 3 4 (45751042760155) false = box11156_4_gram30_left := by decide +kernel

private def box11156_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram29_left 0 0 3 4 (45751042760155) true).map Grid.toRows)
private def box11156_4_gram30_right : Option (Grid 12) := box11156_4_gram30_rightRows.map Grid.ofRows
private theorem box11156_4_gram30_right_eq : splitChild? row11156Orientation.signs box11156_4_gram29_left 0 0 3 4 (45751042760155) true = box11156_4_gram30_right := by decide +kernel

private def box11156_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram30_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_4_gram31_run0 : Option (Grid 12) := box11156_4_gram31_run0Rows.map Grid.ofRows
private theorem box11156_4_gram31_run0_eq : (box11156_4_gram30_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_4_gram31_run0 := by decide +kernel

private theorem box11156_4_gram31_run : box11156_4_gram30_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_4_gram31_run0 :=
  box11156_4_gram31_run0_eq

private def box11156_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram31_run0 0 0 3 6 (128225456542900) false).map Grid.toRows)
private def box11156_4_gram31_left : Option (Grid 12) := box11156_4_gram31_leftRows.map Grid.ofRows
private theorem box11156_4_gram31_left_eq : splitChild? row11156Orientation.signs box11156_4_gram31_run0 0 0 3 6 (128225456542900) false = box11156_4_gram31_left := by decide +kernel

private def box11156_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram31_run0 0 0 3 6 (128225456542900) true).map Grid.toRows)
private def box11156_4_gram31_right : Option (Grid 12) := box11156_4_gram31_rightRows.map Grid.ofRows
private theorem box11156_4_gram31_right_eq : splitChild? row11156Orientation.signs box11156_4_gram31_run0 0 0 3 6 (128225456542900) true = box11156_4_gram31_right := by decide +kernel

private def box11156_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram31_left.bind (run row11156Orientation.signs 2 0xb4a55463))).map Grid.toRows)
private def box11156_4_gram32_run0 : Option (Grid 12) := box11156_4_gram32_run0Rows.map Grid.ofRows
private theorem box11156_4_gram32_run0_eq : (box11156_4_gram31_left.bind (run row11156Orientation.signs 2 0xb4a55463)) = box11156_4_gram32_run0 := by decide +kernel

private theorem box11156_4_gram32_run : box11156_4_gram31_left.bind (run row11156Orientation.signs 2 0xb4a55463) = box11156_4_gram32_run0 :=
  box11156_4_gram32_run0_eq

private def box11156_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram32_run0 0 0 3 4 (31827991344032) false).map Grid.toRows)
private def box11156_4_gram32_left : Option (Grid 12) := box11156_4_gram32_leftRows.map Grid.ofRows
private theorem box11156_4_gram32_left_eq : splitChild? row11156Orientation.signs box11156_4_gram32_run0 0 0 3 4 (31827991344032) false = box11156_4_gram32_left := by decide +kernel

private def box11156_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_4_gram32_run0 0 0 3 4 (31827991344032) true).map Grid.toRows)
private def box11156_4_gram32_right : Option (Grid 12) := box11156_4_gram32_rightRows.map Grid.ofRows
private theorem box11156_4_gram32_right_eq : splitChild? row11156Orientation.signs box11156_4_gram32_run0 0 0 3 4 (31827991344032) true = box11156_4_gram32_right := by decide +kernel

private def box11156_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram32_left.bind (run row11156Orientation.signs 22 0x21b7b183b8737263b372b362b162213032b7b673b143b342b4a554bab4a554ba7263b4323240326481434031))).map Grid.toRows)
private def box11156_4_gram33_run0 : Option (Grid 12) := box11156_4_gram33_run0Rows.map Grid.ofRows
private theorem box11156_4_gram33_run0_eq : (box11156_4_gram32_left.bind (run row11156Orientation.signs 22 0x21b7b183b8737263b372b362b162213032b7b673b143b342b4a554bab4a554ba7263b4323240326481434031)) = box11156_4_gram33_run0 := by decide +kernel

private theorem box11156_4_gram33_run : box11156_4_gram32_left.bind (run row11156Orientation.signs 22 0x21b7b183b8737263b372b362b162213032b7b673b143b342b4a554bab4a554ba7263b4323240326481434031) = box11156_4_gram33_run0 :=
  box11156_4_gram33_run0_eq

def box11156_4_gram33 : Tree 12 := .close 22 0x21b7b183b8737263b372b362b162213032b7b673b143b342b4a554bab4a554ba7263b4323240326481434031
private theorem box11156_4_gram33_checked : box11156_4_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box11156_4_gram33_run (by decide +kernel)

private def box11156_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram32_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_4_gram34_run0 : Option (Grid 12) := box11156_4_gram34_run0Rows.map Grid.ofRows
private theorem box11156_4_gram34_run0_eq : (box11156_4_gram32_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_4_gram34_run0 := by decide +kernel

private theorem box11156_4_gram34_run : box11156_4_gram32_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_4_gram34_run0 :=
  box11156_4_gram34_run0_eq

def box11156_4_gram34 : Tree 12 := .close 3 0x432032644031
private theorem box11156_4_gram34_checked : box11156_4_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram34_run (by decide +kernel)

def box11156_4_gram32 : Tree 12 := .split 2 0xb4a55463 3 4 (31827991344032) box11156_4_gram33 box11156_4_gram34
private theorem box11156_4_gram32_checked : box11156_4_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram32_run box11156_4_gram32_left_eq box11156_4_gram32_right_eq box11156_4_gram33_checked box11156_4_gram34_checked

private def box11156_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram31_right.bind (run row11156Orientation.signs 16 0xb2737263b372321032b77263b3422130321032b77263b3422130b4a532645463))).map Grid.toRows)
private def box11156_4_gram35_run0 : Option (Grid 12) := box11156_4_gram35_run0Rows.map Grid.ofRows
private theorem box11156_4_gram35_run0_eq : (box11156_4_gram31_right.bind (run row11156Orientation.signs 16 0xb2737263b372321032b77263b3422130321032b77263b3422130b4a532645463)) = box11156_4_gram35_run0 := by decide +kernel

private theorem box11156_4_gram35_run : box11156_4_gram31_right.bind (run row11156Orientation.signs 16 0xb2737263b372321032b77263b3422130321032b77263b3422130b4a532645463) = box11156_4_gram35_run0 :=
  box11156_4_gram35_run0_eq

def box11156_4_gram35 : Tree 12 := .close 16 0xb2737263b372321032b77263b3422130321032b77263b3422130b4a532645463
private theorem box11156_4_gram35_checked : box11156_4_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram35_run (by decide +kernel)

def box11156_4_gram31 : Tree 12 := .split 2 0x32404031 3 6 (128225456542900) box11156_4_gram32 box11156_4_gram35
private theorem box11156_4_gram31_checked : box11156_4_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram31_run box11156_4_gram31_left_eq box11156_4_gram31_right_eq box11156_4_gram32_checked box11156_4_gram35_checked

private def box11156_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram30_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_4_gram36_run0 : Option (Grid 12) := box11156_4_gram36_run0Rows.map Grid.ofRows
private theorem box11156_4_gram36_run0_eq : (box11156_4_gram30_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_4_gram36_run0 := by decide +kernel

private theorem box11156_4_gram36_run : box11156_4_gram30_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_4_gram36_run0 :=
  box11156_4_gram36_run0_eq

def box11156_4_gram36 : Tree 12 := .close 3 0x432032644031
private theorem box11156_4_gram36_checked : box11156_4_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram36_run (by decide +kernel)

def box11156_4_gram30 : Tree 12 := .split 0 0x0 3 4 (45751042760155) box11156_4_gram31 box11156_4_gram36
private theorem box11156_4_gram30_checked : box11156_4_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram30_run box11156_4_gram30_left_eq box11156_4_gram30_right_eq box11156_4_gram31_checked box11156_4_gram36_checked

private def box11156_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram29_right.bind (run row11156Orientation.signs 14 0xb2737263b372b34263427261432121303210b4a55463213063943264))).map Grid.toRows)
private def box11156_4_gram37_run0 : Option (Grid 12) := box11156_4_gram37_run0Rows.map Grid.ofRows
private theorem box11156_4_gram37_run0_eq : (box11156_4_gram29_right.bind (run row11156Orientation.signs 14 0xb2737263b372b34263427261432121303210b4a55463213063943264)) = box11156_4_gram37_run0 := by decide +kernel

private theorem box11156_4_gram37_run : box11156_4_gram29_right.bind (run row11156Orientation.signs 14 0xb2737263b372b34263427261432121303210b4a55463213063943264) = box11156_4_gram37_run0 :=
  box11156_4_gram37_run0_eq

def box11156_4_gram37 : Tree 12 := .close 14 0xb2737263b372b34263427261432121303210b4a55463213063943264
private theorem box11156_4_gram37_checked : box11156_4_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram37_run (by decide +kernel)

def box11156_4_gram29 : Tree 12 := .split 0 0x0 3 6 (144680911785258) box11156_4_gram30 box11156_4_gram37
private theorem box11156_4_gram29_checked : box11156_4_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box11156_4_gram29_run box11156_4_gram29_left_eq box11156_4_gram29_right_eq box11156_4_gram30_checked box11156_4_gram37_checked

private def box11156_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_4_gram28_right.bind (run row11156Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11156_4_gram38_run0 : Option (Grid 12) := box11156_4_gram38_run0Rows.map Grid.ofRows
private theorem box11156_4_gram38_run0_eq : (box11156_4_gram28_right.bind (run row11156Orientation.signs 2 0x31203264)) = box11156_4_gram38_run0 := by decide +kernel

private theorem box11156_4_gram38_run : box11156_4_gram28_right.bind (run row11156Orientation.signs 2 0x31203264) = box11156_4_gram38_run0 :=
  box11156_4_gram38_run0_eq

def box11156_4_gram38 : Tree 12 := .close 2 0x31203264
private theorem box11156_4_gram38_checked : box11156_4_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box11156_4_gram38_run (by decide +kernel)

def box11156_4_gram28 : Tree 12 := .split 1 0x4362 3 4 (73597145592400) box11156_4_gram29 box11156_4_gram38
private theorem box11156_4_gram28_checked : box11156_4_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_4_gram28_run box11156_4_gram28_left_eq box11156_4_gram28_right_eq box11156_4_gram29_checked box11156_4_gram38_checked

def box11156_4_gram0 : Tree 12 := .split 5 0x3210214087a9a0427261 3 6 (111770001300543) box11156_4_gram1 box11156_4_gram28
private theorem box11156_4_gram0_checked : box11156_4_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_4_start = true :=
  Tree.checkToFrom_split_eq box11156_4_gram0_run box11156_4_gram0_left_eq box11156_4_gram0_right_eq box11156_4_gram1_checked box11156_4_gram28_checked

def box11156_4 : CoherenceTree 12 := .box box11156_4_gram0

theorem box11156_4_checked : box11156_4.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11156_4_gram0)
    box11156_4_start_eq box11156_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
