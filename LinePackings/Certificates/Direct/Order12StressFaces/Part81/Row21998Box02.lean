module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21998_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box21998_2_start : Option (Grid 12) := box21998_2_startRows.map Grid.ofRows
private theorem box21998_2_start_eq : (some (angleStart row21998Pattern row21998Cuts (204526754952379, 204896190859312))) = box21998_2_start := by decide +kernel

private def box21998_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_start.bind (run row21998Orientation.signs 31 0x92b32153b132803221303210b253825321532130321021533210213032102153213032102153213032102153213032108496b09321538531946021303210))).map Grid.toRows)
private def box21998_2_gram0_run0 : Option (Grid 12) := box21998_2_gram0_run0Rows.map Grid.ofRows
private theorem box21998_2_gram0_run0_eq : (box21998_2_start.bind (run row21998Orientation.signs 31 0x92b32153b132803221303210b253825321532130321021533210213032102153213032102153213032102153213032108496b09321538531946021303210)) = box21998_2_gram0_run0 := by decide +kernel

private theorem box21998_2_gram0_run : box21998_2_start.bind (run row21998Orientation.signs 31 0x92b32153b132803221303210b253825321532130321021533210213032102153213032102153213032102153213032108496b09321538531946021303210) = box21998_2_gram0_run0 :=
  box21998_2_gram0_run0_eq

private def box21998_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram0_run0 0 0 0 8 (114482883637020) false).map Grid.toRows)
private def box21998_2_gram0_left : Option (Grid 12) := box21998_2_gram0_leftRows.map Grid.ofRows
private theorem box21998_2_gram0_left_eq : splitChild? row21998Orientation.signs box21998_2_gram0_run0 0 0 0 8 (114482883637020) false = box21998_2_gram0_left := by decide +kernel

private def box21998_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram0_run0 0 0 0 8 (114482883637020) true).map Grid.toRows)
private def box21998_2_gram0_right : Option (Grid 12) := box21998_2_gram0_rightRows.map Grid.ofRows
private theorem box21998_2_gram0_right_eq : splitChild? row21998Orientation.signs box21998_2_gram0_run0 0 0 0 8 (114482883637020) true = box21998_2_gram0_right := by decide +kernel

private def box21998_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram0_left.bind (run row21998Orientation.signs 18 0x51b0b150b198b0988193908391b2b832b13280323251b051923150219180218082303210))).map Grid.toRows)
private def box21998_2_gram1_run0 : Option (Grid 12) := box21998_2_gram1_run0Rows.map Grid.ofRows
private theorem box21998_2_gram1_run0_eq : (box21998_2_gram0_left.bind (run row21998Orientation.signs 18 0x51b0b150b198b0988193908391b2b832b13280323251b051923150219180218082303210)) = box21998_2_gram1_run0 := by decide +kernel

private theorem box21998_2_gram1_run : box21998_2_gram0_left.bind (run row21998Orientation.signs 18 0x51b0b150b198b0988193908391b2b832b13280323251b051923150219180218082303210) = box21998_2_gram1_run0 :=
  box21998_2_gram1_run0_eq

def box21998_2_gram1 : Tree 12 := .close 18 0x51b0b150b198b0988193908391b2b832b13280323251b051923150219180218082303210
private theorem box21998_2_gram1_checked : box21998_2_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21998_2_gram1_run (by decide +kernel)

private def box21998_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram0_right.bind (run row21998Orientation.signs 3 0xb05150217120))).map Grid.toRows)
private def box21998_2_gram2_run0 : Option (Grid 12) := box21998_2_gram2_run0Rows.map Grid.ofRows
private theorem box21998_2_gram2_run0_eq : (box21998_2_gram0_right.bind (run row21998Orientation.signs 3 0xb05150217120)) = box21998_2_gram2_run0 := by decide +kernel

private theorem box21998_2_gram2_run : box21998_2_gram0_right.bind (run row21998Orientation.signs 3 0xb05150217120) = box21998_2_gram2_run0 :=
  box21998_2_gram2_run0_eq

private def box21998_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram2_run0 0 0 2 8 (106086976550620) false).map Grid.toRows)
private def box21998_2_gram2_left : Option (Grid 12) := box21998_2_gram2_leftRows.map Grid.ofRows
private theorem box21998_2_gram2_left_eq : splitChild? row21998Orientation.signs box21998_2_gram2_run0 0 0 2 8 (106086976550620) false = box21998_2_gram2_left := by decide +kernel

private def box21998_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram2_run0 0 0 2 8 (106086976550620) true).map Grid.toRows)
private def box21998_2_gram2_right : Option (Grid 12) := box21998_2_gram2_rightRows.map Grid.ofRows
private theorem box21998_2_gram2_right_eq : splitChild? row21998Orientation.signs box21998_2_gram2_run0 0 0 2 8 (106086976550620) true = box21998_2_gram2_right := by decide +kernel

private def box21998_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram2_left.bind (run row21998Orientation.signs 3 0x91b29283b832))).map Grid.toRows)
private def box21998_2_gram3_run0 : Option (Grid 12) := box21998_2_gram3_run0Rows.map Grid.ofRows
private theorem box21998_2_gram3_run0_eq : (box21998_2_gram2_left.bind (run row21998Orientation.signs 3 0x91b29283b832)) = box21998_2_gram3_run0 := by decide +kernel

private theorem box21998_2_gram3_run : box21998_2_gram2_left.bind (run row21998Orientation.signs 3 0x91b29283b832) = box21998_2_gram3_run0 :=
  box21998_2_gram3_run0_eq

private def box21998_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram3_run0 0 0 0 8 (159689537248166) false).map Grid.toRows)
private def box21998_2_gram3_left : Option (Grid 12) := box21998_2_gram3_leftRows.map Grid.ofRows
private theorem box21998_2_gram3_left_eq : splitChild? row21998Orientation.signs box21998_2_gram3_run0 0 0 0 8 (159689537248166) false = box21998_2_gram3_left := by decide +kernel

private def box21998_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram3_run0 0 0 0 8 (159689537248166) true).map Grid.toRows)
private def box21998_2_gram3_right : Option (Grid 12) := box21998_2_gram3_rightRows.map Grid.ofRows
private theorem box21998_2_gram3_right_eq : splitChild? row21998Orientation.signs box21998_2_gram3_run0 0 0 0 8 (159689537248166) true = box21998_2_gram3_right := by decide +kernel

private def box21998_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram3_left.bind (run row21998Orientation.signs 24 0x97837390974074ba739870949783b7327398974074bab7537082b49073987385b051946097208510b198b09390838130))).map Grid.toRows)
private def box21998_2_gram4_run0 : Option (Grid 12) := box21998_2_gram4_run0Rows.map Grid.ofRows
private theorem box21998_2_gram4_run0_eq : (box21998_2_gram3_left.bind (run row21998Orientation.signs 24 0x97837390974074ba739870949783b7327398974074bab7537082b49073987385b051946097208510b198b09390838130)) = box21998_2_gram4_run0 := by decide +kernel

private theorem box21998_2_gram4_run : box21998_2_gram3_left.bind (run row21998Orientation.signs 24 0x97837390974074ba739870949783b7327398974074bab7537082b49073987385b051946097208510b198b09390838130) = box21998_2_gram4_run0 :=
  box21998_2_gram4_run0_eq

def box21998_2_gram4 : Tree 12 := .close 24 0x97837390974074ba739870949783b7327398974074bab7537082b49073987385b051946097208510b198b09390838130
private theorem box21998_2_gram4_checked : box21998_2_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box21998_2_gram4_run (by decide +kernel)

private def box21998_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram3_right.bind (run row21998Orientation.signs 10 0x4091946073984091913097209083846082308130))).map Grid.toRows)
private def box21998_2_gram5_run0 : Option (Grid 12) := box21998_2_gram5_run0Rows.map Grid.ofRows
private theorem box21998_2_gram5_run0_eq : (box21998_2_gram3_right.bind (run row21998Orientation.signs 10 0x4091946073984091913097209083846082308130)) = box21998_2_gram5_run0 := by decide +kernel

private theorem box21998_2_gram5_run : box21998_2_gram3_right.bind (run row21998Orientation.signs 10 0x4091946073984091913097209083846082308130) = box21998_2_gram5_run0 :=
  box21998_2_gram5_run0_eq

private def box21998_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram5_run0 0 0 2 8 (66268933498775) false).map Grid.toRows)
private def box21998_2_gram5_left : Option (Grid 12) := box21998_2_gram5_leftRows.map Grid.ofRows
private theorem box21998_2_gram5_left_eq : splitChild? row21998Orientation.signs box21998_2_gram5_run0 0 0 2 8 (66268933498775) false = box21998_2_gram5_left := by decide +kernel

private def box21998_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram5_run0 0 0 2 8 (66268933498775) true).map Grid.toRows)
private def box21998_2_gram5_right : Option (Grid 12) := box21998_2_gram5_rightRows.map Grid.ofRows
private theorem box21998_2_gram5_right_eq : splitChild? row21998Orientation.signs box21998_2_gram5_run0 0 0 2 8 (66268933498775) true = box21998_2_gram5_right := by decide +kernel

private def box21998_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram5_left.bind (run row21998Orientation.signs 32 0x9074409197817190946074ba7194b73240919781b4907190946074ba7398b753b482849140919781b0517190946091308130b3987398b1984296b09397839283908373827082b832803240919460))).map Grid.toRows)
private def box21998_2_gram6_run0 : Option (Grid 12) := box21998_2_gram6_run0Rows.map Grid.ofRows
private theorem box21998_2_gram6_run0_eq : (box21998_2_gram5_left.bind (run row21998Orientation.signs 32 0x9074409197817190946074ba7194b73240919781b4907190946074ba7398b753b482849140919781b0517190946091308130b3987398b1984296b09397839283908373827082b832803240919460)) = box21998_2_gram6_run0 := by decide +kernel

private def box21998_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram6_run0.bind (run row21998Orientation.signs 7 0x9074409197817190946074ba7194))).map Grid.toRows)
private def box21998_2_gram6_run32 : Option (Grid 12) := box21998_2_gram6_run32Rows.map Grid.ofRows
private theorem box21998_2_gram6_run32_eq : (box21998_2_gram6_run0.bind (run row21998Orientation.signs 7 0x9074409197817190946074ba7194)) = box21998_2_gram6_run32 := by decide +kernel

private theorem box21998_2_gram6_run : box21998_2_gram5_left.bind (run row21998Orientation.signs 39 0x9074409197817190946074ba7194b73240919781b4907190946074ba7398b753b482849140919781b0517190946091308130b3987398b1984296b09397839283908373827082b832803240919460) = box21998_2_gram6_run32 :=
  run_from_eq row21998Orientation.signs 32 7 0x9074409197817190946074ba7194b73240919781b4907190946074ba7398b753b482849140919781b0517190946091308130b3987398b1984296b09397839283908373827082b832803240919460 box21998_2_gram6_run0_eq (box21998_2_gram6_run32_eq)

def box21998_2_gram6 : Tree 12 := .close 39 0x9074409197817190946074ba7194b73240919781b4907190946074ba7398b753b482849140919781b0517190946091308130b3987398b1984296b09397839283908373827082b832803240919460
private theorem box21998_2_gram6_checked : box21998_2_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_2_gram6_run (by decide +kernel)

private def box21998_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram5_right.bind (run row21998Orientation.signs 8 0xb7324091946097837153738240919460))).map Grid.toRows)
private def box21998_2_gram7_run0 : Option (Grid 12) := box21998_2_gram7_run0Rows.map Grid.ofRows
private theorem box21998_2_gram7_run0_eq : (box21998_2_gram5_right.bind (run row21998Orientation.signs 8 0xb7324091946097837153738240919460)) = box21998_2_gram7_run0 := by decide +kernel

private theorem box21998_2_gram7_run : box21998_2_gram5_right.bind (run row21998Orientation.signs 8 0xb7324091946097837153738240919460) = box21998_2_gram7_run0 :=
  box21998_2_gram7_run0_eq

private def box21998_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram7_run0 0 0 0 8 (182292864053739) false).map Grid.toRows)
private def box21998_2_gram7_left : Option (Grid 12) := box21998_2_gram7_leftRows.map Grid.ofRows
private theorem box21998_2_gram7_left_eq : splitChild? row21998Orientation.signs box21998_2_gram7_run0 0 0 0 8 (182292864053739) false = box21998_2_gram7_left := by decide +kernel

private def box21998_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram7_run0 0 0 0 8 (182292864053739) true).map Grid.toRows)
private def box21998_2_gram7_right : Option (Grid 12) := box21998_2_gram7_rightRows.map Grid.ofRows
private theorem box21998_2_gram7_right_eq : splitChild? row21998Orientation.signs box21998_2_gram7_run0 0 0 0 8 (182292864053739) true = box21998_2_gram7_right := by decide +kernel

private def box21998_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram7_left.bind (run row21998Orientation.signs 30 0x80747064769363b27392847284914091423142b0b690b4907490439094709460974074ba439140919781b490719076809460b0939083708297818130))).map Grid.toRows)
private def box21998_2_gram8_run0 : Option (Grid 12) := box21998_2_gram8_run0Rows.map Grid.ofRows
private theorem box21998_2_gram8_run0_eq : (box21998_2_gram7_left.bind (run row21998Orientation.signs 30 0x80747064769363b27392847284914091423142b0b690b4907490439094709460974074ba439140919781b490719076809460b0939083708297818130)) = box21998_2_gram8_run0 := by decide +kernel

private theorem box21998_2_gram8_run : box21998_2_gram7_left.bind (run row21998Orientation.signs 30 0x80747064769363b27392847284914091423142b0b690b4907490439094709460974074ba439140919781b490719076809460b0939083708297818130) = box21998_2_gram8_run0 :=
  box21998_2_gram8_run0_eq

def box21998_2_gram8 : Tree 12 := .close 30 0x80747064769363b27392847284914091423142b0b690b4907490439094709460974074ba439140919781b490719076809460b0939083708297818130
private theorem box21998_2_gram8_checked : box21998_2_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box21998_2_gram8_run (by decide +kernel)

private def box21998_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram7_right.bind (run row21998Orientation.signs 25 0x9781974174ba719871949781b490749071909460974074ba40919781b49094604091b05194609130b1989183908370828130))).map Grid.toRows)
private def box21998_2_gram9_run0 : Option (Grid 12) := box21998_2_gram9_run0Rows.map Grid.ofRows
private theorem box21998_2_gram9_run0_eq : (box21998_2_gram7_right.bind (run row21998Orientation.signs 25 0x9781974174ba719871949781b490749071909460974074ba40919781b49094604091b05194609130b1989183908370828130)) = box21998_2_gram9_run0 := by decide +kernel

private theorem box21998_2_gram9_run : box21998_2_gram7_right.bind (run row21998Orientation.signs 25 0x9781974174ba719871949781b490749071909460974074ba40919781b49094604091b05194609130b1989183908370828130) = box21998_2_gram9_run0 :=
  box21998_2_gram9_run0_eq

def box21998_2_gram9 : Tree 12 := .close 25 0x9781974174ba719871949781b490749071909460974074ba40919781b49094604091b05194609130b1989183908370828130
private theorem box21998_2_gram9_checked : box21998_2_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box21998_2_gram9_run (by decide +kernel)

def box21998_2_gram7 : Tree 12 := .split 8 0xb7324091946097837153738240919460 0 8 (182292864053739) box21998_2_gram8 box21998_2_gram9
private theorem box21998_2_gram7_checked : box21998_2_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box21998_2_gram7_run box21998_2_gram7_left_eq box21998_2_gram7_right_eq box21998_2_gram8_checked box21998_2_gram9_checked

def box21998_2_gram5 : Tree 12 := .split 10 0x4091946073984091913097209083846082308130 2 8 (66268933498775) box21998_2_gram6 box21998_2_gram7
private theorem box21998_2_gram5_checked : box21998_2_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_2_gram5_run box21998_2_gram5_left_eq box21998_2_gram5_right_eq box21998_2_gram6_checked box21998_2_gram7_checked

def box21998_2_gram3 : Tree 12 := .split 3 0x91b29283b832 0 8 (159689537248166) box21998_2_gram4 box21998_2_gram5
private theorem box21998_2_gram3_checked : box21998_2_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_2_gram3_run box21998_2_gram3_left_eq box21998_2_gram3_right_eq box21998_2_gram4_checked box21998_2_gram5_checked

private def box21998_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram2_right.bind (run row21998Orientation.signs 1 0x91b2))).map Grid.toRows)
private def box21998_2_gram10_run0 : Option (Grid 12) := box21998_2_gram10_run0Rows.map Grid.ofRows
private theorem box21998_2_gram10_run0_eq : (box21998_2_gram2_right.bind (run row21998Orientation.signs 1 0x91b2)) = box21998_2_gram10_run0 := by decide +kernel

private theorem box21998_2_gram10_run : box21998_2_gram2_right.bind (run row21998Orientation.signs 1 0x91b2) = box21998_2_gram10_run0 :=
  box21998_2_gram10_run0_eq

private def box21998_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram10_run0 0 0 0 8 (159689537248166) false).map Grid.toRows)
private def box21998_2_gram10_left : Option (Grid 12) := box21998_2_gram10_leftRows.map Grid.ofRows
private theorem box21998_2_gram10_left_eq : splitChild? row21998Orientation.signs box21998_2_gram10_run0 0 0 0 8 (159689537248166) false = box21998_2_gram10_left := by decide +kernel

private def box21998_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram10_run0 0 0 0 8 (159689537248166) true).map Grid.toRows)
private def box21998_2_gram10_right : Option (Grid 12) := box21998_2_gram10_rightRows.map Grid.ofRows
private theorem box21998_2_gram10_right_eq : splitChild? row21998Orientation.signs box21998_2_gram10_run0 0 0 0 8 (159689537248166) true = box21998_2_gram10_right := by decide +kernel

private def box21998_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram10_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251532121808230))).map Grid.toRows)
private def box21998_2_gram11_run0 : Option (Grid 12) := box21998_2_gram11_run0Rows.map Grid.ofRows
private theorem box21998_2_gram11_run0_eq : (box21998_2_gram10_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251532121808230)) = box21998_2_gram11_run0 := by decide +kernel

private theorem box21998_2_gram11_run : box21998_2_gram10_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251532121808230) = box21998_2_gram11_run0 :=
  box21998_2_gram11_run0_eq

def box21998_2_gram11 : Tree 12 := .close 10 0x8531852121808120821021533251532121808230
private theorem box21998_2_gram11_checked : box21998_2_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box21998_2_gram11_run (by decide +kernel)

private def box21998_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram10_right.bind (run row21998Orientation.signs 2 0x90838130))).map Grid.toRows)
private def box21998_2_gram12_run0 : Option (Grid 12) := box21998_2_gram12_run0Rows.map Grid.ofRows
private theorem box21998_2_gram12_run0_eq : (box21998_2_gram10_right.bind (run row21998Orientation.signs 2 0x90838130)) = box21998_2_gram12_run0 := by decide +kernel

private theorem box21998_2_gram12_run : box21998_2_gram10_right.bind (run row21998Orientation.signs 2 0x90838130) = box21998_2_gram12_run0 :=
  box21998_2_gram12_run0_eq

private def box21998_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram12_run0 0 0 2 8 (151253699863987) false).map Grid.toRows)
private def box21998_2_gram12_left : Option (Grid 12) := box21998_2_gram12_leftRows.map Grid.ofRows
private theorem box21998_2_gram12_left_eq : splitChild? row21998Orientation.signs box21998_2_gram12_run0 0 0 2 8 (151253699863987) false = box21998_2_gram12_left := by decide +kernel

private def box21998_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram12_run0 0 0 2 8 (151253699863987) true).map Grid.toRows)
private def box21998_2_gram12_right : Option (Grid 12) := box21998_2_gram12_rightRows.map Grid.ofRows
private theorem box21998_2_gram12_right_eq : splitChild? row21998Orientation.signs box21998_2_gram12_run0 0 0 2 8 (151253699863987) true = box21998_2_gram12_right := by decide +kernel

private def box21998_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram12_left.bind (run row21998Orientation.signs 5 0x9783b75371537382b832))).map Grid.toRows)
private def box21998_2_gram13_run0 : Option (Grid 12) := box21998_2_gram13_run0Rows.map Grid.ofRows
private theorem box21998_2_gram13_run0_eq : (box21998_2_gram12_left.bind (run row21998Orientation.signs 5 0x9783b75371537382b832)) = box21998_2_gram13_run0 := by decide +kernel

private theorem box21998_2_gram13_run : box21998_2_gram12_left.bind (run row21998Orientation.signs 5 0x9783b75371537382b832) = box21998_2_gram13_run0 :=
  box21998_2_gram13_run0_eq

private def box21998_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram13_run0 0 0 0 8 (182292864053739) false).map Grid.toRows)
private def box21998_2_gram13_left : Option (Grid 12) := box21998_2_gram13_leftRows.map Grid.ofRows
private theorem box21998_2_gram13_left_eq : splitChild? row21998Orientation.signs box21998_2_gram13_run0 0 0 0 8 (182292864053739) false = box21998_2_gram13_left := by decide +kernel

private def box21998_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_2_gram13_run0 0 0 0 8 (182292864053739) true).map Grid.toRows)
private def box21998_2_gram13_right : Option (Grid 12) := box21998_2_gram13_rightRows.map Grid.ofRows
private theorem box21998_2_gram13_right_eq : splitChild? row21998Orientation.signs box21998_2_gram13_run0 0 0 0 8 (182292864053739) true = box21998_2_gram13_right := by decide +kernel

private def box21998_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram13_left.bind (run row21998Orientation.signs 13 0x974074bab73240919781b49094609130b0939083708291808130))).map Grid.toRows)
private def box21998_2_gram14_run0 : Option (Grid 12) := box21998_2_gram14_run0Rows.map Grid.ofRows
private theorem box21998_2_gram14_run0_eq : (box21998_2_gram13_left.bind (run row21998Orientation.signs 13 0x974074bab73240919781b49094609130b0939083708291808130)) = box21998_2_gram14_run0 := by decide +kernel

private theorem box21998_2_gram14_run : box21998_2_gram13_left.bind (run row21998Orientation.signs 13 0x974074bab73240919781b49094609130b0939083708291808130) = box21998_2_gram14_run0 :=
  box21998_2_gram14_run0_eq

def box21998_2_gram14 : Tree 12 := .close 13 0x974074bab73240919781b49094609130b0939083708291808130
private theorem box21998_2_gram14_checked : box21998_2_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box21998_2_gram14_run (by decide +kernel)

private def box21998_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram13_right.bind (run row21998Orientation.signs 31 0x2187719497817190946074ba7194b73240919781b490749071902190946074ba409197819281b051b4909460b1984091b0519130b1989183908370828130))).map Grid.toRows)
private def box21998_2_gram15_run0 : Option (Grid 12) := box21998_2_gram15_run0Rows.map Grid.ofRows
private theorem box21998_2_gram15_run0_eq : (box21998_2_gram13_right.bind (run row21998Orientation.signs 31 0x2187719497817190946074ba7194b73240919781b490749071902190946074ba409197819281b051b4909460b1984091b0519130b1989183908370828130)) = box21998_2_gram15_run0 := by decide +kernel

private theorem box21998_2_gram15_run : box21998_2_gram13_right.bind (run row21998Orientation.signs 31 0x2187719497817190946074ba7194b73240919781b490749071902190946074ba409197819281b051b4909460b1984091b0519130b1989183908370828130) = box21998_2_gram15_run0 :=
  box21998_2_gram15_run0_eq

def box21998_2_gram15 : Tree 12 := .close 31 0x2187719497817190946074ba7194b73240919781b490749071902190946074ba409197819281b051b4909460b1984091b0519130b1989183908370828130
private theorem box21998_2_gram15_checked : box21998_2_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box21998_2_gram15_run (by decide +kernel)

def box21998_2_gram13 : Tree 12 := .split 5 0x9783b75371537382b832 0 8 (182292864053739) box21998_2_gram14 box21998_2_gram15
private theorem box21998_2_gram13_checked : box21998_2_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box21998_2_gram13_run box21998_2_gram13_left_eq box21998_2_gram13_right_eq box21998_2_gram14_checked box21998_2_gram15_checked

private def box21998_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_2_gram12_right.bind (run row21998Orientation.signs 16 0x2185218381535382815285328291325153212190912092102185853291329281))).map Grid.toRows)
private def box21998_2_gram16_run0 : Option (Grid 12) := box21998_2_gram16_run0Rows.map Grid.ofRows
private theorem box21998_2_gram16_run0_eq : (box21998_2_gram12_right.bind (run row21998Orientation.signs 16 0x2185218381535382815285328291325153212190912092102185853291329281)) = box21998_2_gram16_run0 := by decide +kernel

private theorem box21998_2_gram16_run : box21998_2_gram12_right.bind (run row21998Orientation.signs 16 0x2185218381535382815285328291325153212190912092102185853291329281) = box21998_2_gram16_run0 :=
  box21998_2_gram16_run0_eq

def box21998_2_gram16 : Tree 12 := .close 16 0x2185218381535382815285328291325153212190912092102185853291329281
private theorem box21998_2_gram16_checked : box21998_2_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box21998_2_gram16_run (by decide +kernel)

def box21998_2_gram12 : Tree 12 := .split 2 0x90838130 2 8 (151253699863987) box21998_2_gram13 box21998_2_gram16
private theorem box21998_2_gram12_checked : box21998_2_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box21998_2_gram12_run box21998_2_gram12_left_eq box21998_2_gram12_right_eq box21998_2_gram13_checked box21998_2_gram16_checked

def box21998_2_gram10 : Tree 12 := .split 1 0x91b2 0 8 (159689537248166) box21998_2_gram11 box21998_2_gram12
private theorem box21998_2_gram10_checked : box21998_2_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_2_gram10_run box21998_2_gram10_left_eq box21998_2_gram10_right_eq box21998_2_gram11_checked box21998_2_gram12_checked

def box21998_2_gram2 : Tree 12 := .split 3 0xb05150217120 2 8 (106086976550620) box21998_2_gram3 box21998_2_gram10
private theorem box21998_2_gram2_checked : box21998_2_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_2_gram2_run box21998_2_gram2_left_eq box21998_2_gram2_right_eq box21998_2_gram3_checked box21998_2_gram10_checked

def box21998_2_gram0 : Tree 12 := .split 31 0x92b32153b132803221303210b253825321532130321021533210213032102153213032102153213032102153213032108496b09321538531946021303210 0 8 (114482883637020) box21998_2_gram1 box21998_2_gram2
private theorem box21998_2_gram0_checked : box21998_2_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_2_start = true :=
  Tree.checkToFrom_split_eq box21998_2_gram0_run box21998_2_gram0_left_eq box21998_2_gram0_right_eq box21998_2_gram1_checked box21998_2_gram2_checked

def box21998_2 : CoherenceTree 12 := .box box21998_2_gram0

theorem box21998_2_checked : box21998_2.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21998_2_gram0)
    box21998_2_start_eq box21998_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
