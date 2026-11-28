module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12107_10_start : Option (Grid 12) := box12107_10_startRows.map Grid.ofRows
private theorem box12107_10_start_eq : (some (angleStart row12107Pattern row12107Cuts (207482242207841, 207851678114774))) = box12107_10_start := by decide +kernel

private def box12107_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_start.bind (run row12107Orientation.signs 27 0x21303210b3a792b6b29621303210a3b7b3a792b6b2962130321092b6b29621303210a3b792b6b2964391937192b682b561949174b083))).map Grid.toRows)
private def box12107_10_gram0_run0 : Option (Grid 12) := box12107_10_gram0_run0Rows.map Grid.ofRows
private theorem box12107_10_gram0_run0_eq : (box12107_10_start.bind (run row12107Orientation.signs 27 0x21303210b3a792b6b29621303210a3b7b3a792b6b2962130321092b6b29621303210a3b792b6b2964391937192b682b561949174b083)) = box12107_10_gram0_run0 := by decide +kernel

private theorem box12107_10_gram0_run : box12107_10_start.bind (run row12107Orientation.signs 27 0x21303210b3a792b6b29621303210a3b7b3a792b6b2962130321092b6b29621303210a3b792b6b2964391937192b682b561949174b083) = box12107_10_gram0_run0 :=
  box12107_10_gram0_run0_eq

private def box12107_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram0_run0 0 0 4 8 (118224929257558) false).map Grid.toRows)
private def box12107_10_gram0_left : Option (Grid 12) := box12107_10_gram0_leftRows.map Grid.ofRows
private theorem box12107_10_gram0_left_eq : splitChild? row12107Orientation.signs box12107_10_gram0_run0 0 0 4 8 (118224929257558) false = box12107_10_gram0_left := by decide +kernel

private def box12107_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram0_run0 0 0 4 8 (118224929257558) true).map Grid.toRows)
private def box12107_10_gram0_right : Option (Grid 12) := box12107_10_gram0_rightRows.map Grid.ofRows
private theorem box12107_10_gram0_right_eq : splitChild? row12107Orientation.signs box12107_10_gram0_run0 0 0 4 8 (118224929257558) true = box12107_10_gram0_right := by decide +kernel

private def box12107_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram0_left.bind (run row12107Orientation.signs 4 0x70814081b4988194))).map Grid.toRows)
private def box12107_10_gram1_run0 : Option (Grid 12) := box12107_10_gram1_run0Rows.map Grid.ofRows
private theorem box12107_10_gram1_run0_eq : (box12107_10_gram0_left.bind (run row12107Orientation.signs 4 0x70814081b4988194)) = box12107_10_gram1_run0 := by decide +kernel

private theorem box12107_10_gram1_run : box12107_10_gram0_left.bind (run row12107Orientation.signs 4 0x70814081b4988194) = box12107_10_gram1_run0 :=
  box12107_10_gram1_run0_eq

private def box12107_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram1_run0 0 0 4 11 (-129593686365699) false).map Grid.toRows)
private def box12107_10_gram1_left : Option (Grid 12) := box12107_10_gram1_leftRows.map Grid.ofRows
private theorem box12107_10_gram1_left_eq : splitChild? row12107Orientation.signs box12107_10_gram1_run0 0 0 4 11 (-129593686365699) false = box12107_10_gram1_left := by decide +kernel

private def box12107_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram1_run0 0 0 4 11 (-129593686365699) true).map Grid.toRows)
private def box12107_10_gram1_right : Option (Grid 12) := box12107_10_gram1_rightRows.map Grid.ofRows
private theorem box12107_10_gram1_right_eq : splitChild? row12107Orientation.signs box12107_10_gram1_run0 0 0 4 11 (-129593686365699) true = box12107_10_gram1_right := by decide +kernel

private theorem box12107_10_gram2_run : box12107_10_gram1_left.bind (run row12107Orientation.signs 0 0x0) = box12107_10_gram1_left :=
  run_from_zero row12107Orientation.signs 0 box12107_10_gram1_left

private def box12107_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram1_left 0 0 4 8 (74863296521839) false).map Grid.toRows)
private def box12107_10_gram2_left : Option (Grid 12) := box12107_10_gram2_leftRows.map Grid.ofRows
private theorem box12107_10_gram2_left_eq : splitChild? row12107Orientation.signs box12107_10_gram1_left 0 0 4 8 (74863296521839) false = box12107_10_gram2_left := by decide +kernel

private def box12107_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram1_left 0 0 4 8 (74863296521839) true).map Grid.toRows)
private def box12107_10_gram2_right : Option (Grid 12) := box12107_10_gram2_rightRows.map Grid.ofRows
private theorem box12107_10_gram2_right_eq : splitChild? row12107Orientation.signs box12107_10_gram1_left 0 0 4 8 (74863296521839) true = box12107_10_gram2_right := by decide +kernel

private def box12107_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram2_left.bind (run row12107Orientation.signs 30 0x972172b02190b23072302130321021b88194719470949784b184b08490849174907484917481b3814081804187319031b1808794b19481949184b084))).map Grid.toRows)
private def box12107_10_gram3_run0 : Option (Grid 12) := box12107_10_gram3_run0Rows.map Grid.ofRows
private theorem box12107_10_gram3_run0_eq : (box12107_10_gram2_left.bind (run row12107Orientation.signs 30 0x972172b02190b23072302130321021b88194719470949784b184b08490849174907484917481b3814081804187319031b1808794b19481949184b084)) = box12107_10_gram3_run0 := by decide +kernel

private theorem box12107_10_gram3_run : box12107_10_gram2_left.bind (run row12107Orientation.signs 30 0x972172b02190b23072302130321021b88194719470949784b184b08490849174907484917481b3814081804187319031b1808794b19481949184b084) = box12107_10_gram3_run0 :=
  box12107_10_gram3_run0_eq

def box12107_10_gram3 : Tree 12 := .close 30 0x972172b02190b23072302130321021b88194719470949784b184b08490849174907484917481b3814081804187319031b1808794b19481949184b084
private theorem box12107_10_gram3_checked : box12107_10_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_10_gram3_run (by decide +kernel)

private theorem box12107_10_gram4_run : box12107_10_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_10_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_10_gram2_right

private def box12107_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram2_right 0 0 4 11 (-168722682240237) false).map Grid.toRows)
private def box12107_10_gram4_left : Option (Grid 12) := box12107_10_gram4_leftRows.map Grid.ofRows
private theorem box12107_10_gram4_left_eq : splitChild? row12107Orientation.signs box12107_10_gram2_right 0 0 4 11 (-168722682240237) false = box12107_10_gram4_left := by decide +kernel

private def box12107_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram2_right 0 0 4 11 (-168722682240237) true).map Grid.toRows)
private def box12107_10_gram4_right : Option (Grid 12) := box12107_10_gram4_rightRows.map Grid.ofRows
private theorem box12107_10_gram4_right_eq : splitChild? row12107Orientation.signs box12107_10_gram2_right 0 0 4 11 (-168722682240237) true = box12107_10_gram4_right := by decide +kernel

private def box12107_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram4_left.bind (run row12107Orientation.signs 6 0x408181945194917474ba64b9))).map Grid.toRows)
private def box12107_10_gram5_run0 : Option (Grid 12) := box12107_10_gram5_run0Rows.map Grid.ofRows
private theorem box12107_10_gram5_run0_eq : (box12107_10_gram4_left.bind (run row12107Orientation.signs 6 0x408181945194917474ba64b9)) = box12107_10_gram5_run0 := by decide +kernel

private theorem box12107_10_gram5_run : box12107_10_gram4_left.bind (run row12107Orientation.signs 6 0x408181945194917474ba64b9) = box12107_10_gram5_run0 :=
  box12107_10_gram5_run0_eq

private def box12107_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram5_run0 0 0 4 8 (96544112889698) false).map Grid.toRows)
private def box12107_10_gram5_left : Option (Grid 12) := box12107_10_gram5_leftRows.map Grid.ofRows
private theorem box12107_10_gram5_left_eq : splitChild? row12107Orientation.signs box12107_10_gram5_run0 0 0 4 8 (96544112889698) false = box12107_10_gram5_left := by decide +kernel

private def box12107_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram5_run0 0 0 4 8 (96544112889698) true).map Grid.toRows)
private def box12107_10_gram5_right : Option (Grid 12) := box12107_10_gram5_rightRows.map Grid.ofRows
private theorem box12107_10_gram5_right_eq : splitChild? row12107Orientation.signs box12107_10_gram5_run0 0 0 4 8 (96544112889698) true = box12107_10_gram5_right := by decide +kernel

private def box12107_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram5_left.bind (run row12107Orientation.signs 32 0x72919271972172b02160b23072306130b3a7b09661a4b0849084708460846032a39193419041804140313260864063406310431061b9a1b793846384b1846084438140818741804161204310879486948194))).map Grid.toRows)
private def box12107_10_gram6_run0 : Option (Grid 12) := box12107_10_gram6_run0Rows.map Grid.ofRows
private theorem box12107_10_gram6_run0_eq : (box12107_10_gram5_left.bind (run row12107Orientation.signs 32 0x72919271972172b02160b23072306130b3a7b09661a4b0849084708460846032a39193419041804140313260864063406310431061b9a1b793846384b1846084438140818741804161204310879486948194)) = box12107_10_gram6_run0 := by decide +kernel

private def box12107_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram6_run0.bind (run row12107Orientation.signs 9 0x72919271972172b02160b23072306130b3a7))).map Grid.toRows)
private def box12107_10_gram6_run32 : Option (Grid 12) := box12107_10_gram6_run32Rows.map Grid.ofRows
private theorem box12107_10_gram6_run32_eq : (box12107_10_gram6_run0.bind (run row12107Orientation.signs 9 0x72919271972172b02160b23072306130b3a7)) = box12107_10_gram6_run32 := by decide +kernel

private theorem box12107_10_gram6_run : box12107_10_gram5_left.bind (run row12107Orientation.signs 41 0x72919271972172b02160b23072306130b3a7b09661a4b0849084708460846032a39193419041804140313260864063406310431061b9a1b793846384b1846084438140818741804161204310879486948194) = box12107_10_gram6_run32 :=
  run_from_eq row12107Orientation.signs 32 9 0x72919271972172b02160b23072306130b3a7b09661a4b0849084708460846032a39193419041804140313260864063406310431061b9a1b793846384b1846084438140818741804161204310879486948194 box12107_10_gram6_run0_eq (box12107_10_gram6_run32_eq)

def box12107_10_gram6 : Tree 12 := .close 41 0x72919271972172b02160b23072306130b3a7b09661a4b0849084708460846032a39193419041804140313260864063406310431061b9a1b793846384b1846084438140818741804161204310879486948194
private theorem box12107_10_gram6_checked : box12107_10_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12107_10_gram6_run (by decide +kernel)

private def box12107_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram5_right.bind (run row12107Orientation.signs 1 0x8694))).map Grid.toRows)
private def box12107_10_gram7_run0 : Option (Grid 12) := box12107_10_gram7_run0Rows.map Grid.ofRows
private theorem box12107_10_gram7_run0_eq : (box12107_10_gram5_right.bind (run row12107Orientation.signs 1 0x8694)) = box12107_10_gram7_run0 := by decide +kernel

private theorem box12107_10_gram7_run : box12107_10_gram5_right.bind (run row12107Orientation.signs 1 0x8694) = box12107_10_gram7_run0 :=
  box12107_10_gram7_run0_eq

private def box12107_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram7_run0 0 0 4 11 (-188287180177506) false).map Grid.toRows)
private def box12107_10_gram7_left : Option (Grid 12) := box12107_10_gram7_leftRows.map Grid.ofRows
private theorem box12107_10_gram7_left_eq : splitChild? row12107Orientation.signs box12107_10_gram7_run0 0 0 4 11 (-188287180177506) false = box12107_10_gram7_left := by decide +kernel

private def box12107_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram7_run0 0 0 4 11 (-188287180177506) true).map Grid.toRows)
private def box12107_10_gram7_right : Option (Grid 12) := box12107_10_gram7_rightRows.map Grid.ofRows
private theorem box12107_10_gram7_right_eq : splitChild? row12107Orientation.signs box12107_10_gram7_run0 0 0 4 11 (-188287180177506) true = box12107_10_gram7_right := by decide +kernel

private def box12107_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram7_left.bind (run row12107Orientation.signs 21 0x612021b9b296b1a4927121606130631097ba72b661a4769463846084a1749174a96474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_10_gram8_run0 : Option (Grid 12) := box12107_10_gram8_run0Rows.map Grid.ofRows
private theorem box12107_10_gram8_run0_eq : (box12107_10_gram7_left.bind (run row12107Orientation.signs 21 0x612021b9b296b1a4927121606130631097ba72b661a4769463846084a1749174a96474ba64b9a197a9b4)) = box12107_10_gram8_run0 := by decide +kernel

private theorem box12107_10_gram8_run : box12107_10_gram7_left.bind (run row12107Orientation.signs 21 0x612021b9b296b1a4927121606130631097ba72b661a4769463846084a1749174a96474ba64b9a197a9b4) = box12107_10_gram8_run0 :=
  box12107_10_gram8_run0_eq

def box12107_10_gram8 : Tree 12 := .close 21 0x612021b9b296b1a4927121606130631097ba72b661a4769463846084a1749174a96474ba64b9a197a9b4
private theorem box12107_10_gram8_checked : box12107_10_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_10_gram8_run (by decide +kernel)

private def box12107_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram7_right.bind (run row12107Orientation.signs 24 0xa174a1647164615221606130631065b851b876b461a48694a194819463846084a1749174864074ba64b9a9b4b894b184))).map Grid.toRows)
private def box12107_10_gram9_run0 : Option (Grid 12) := box12107_10_gram9_run0Rows.map Grid.ofRows
private theorem box12107_10_gram9_run0_eq : (box12107_10_gram7_right.bind (run row12107Orientation.signs 24 0xa174a1647164615221606130631065b851b876b461a48694a194819463846084a1749174864074ba64b9a9b4b894b184)) = box12107_10_gram9_run0 := by decide +kernel

private theorem box12107_10_gram9_run : box12107_10_gram7_right.bind (run row12107Orientation.signs 24 0xa174a1647164615221606130631065b851b876b461a48694a194819463846084a1749174864074ba64b9a9b4b894b184) = box12107_10_gram9_run0 :=
  box12107_10_gram9_run0_eq

def box12107_10_gram9 : Tree 12 := .close 24 0xa174a1647164615221606130631065b851b876b461a48694a194819463846084a1749174864074ba64b9a9b4b894b184
private theorem box12107_10_gram9_checked : box12107_10_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram9_run (by decide +kernel)

def box12107_10_gram7 : Tree 12 := .split 1 0x8694 4 11 (-188287180177506) box12107_10_gram8 box12107_10_gram9
private theorem box12107_10_gram7_checked : box12107_10_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12107_10_gram7_run box12107_10_gram7_left_eq box12107_10_gram7_right_eq box12107_10_gram8_checked box12107_10_gram9_checked

def box12107_10_gram5 : Tree 12 := .split 6 0x408181945194917474ba64b9 4 8 (96544112889698) box12107_10_gram6 box12107_10_gram7
private theorem box12107_10_gram5_checked : box12107_10_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_10_gram5_run box12107_10_gram5_left_eq box12107_10_gram5_right_eq box12107_10_gram6_checked box12107_10_gram7_checked

private def box12107_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram4_right.bind (run row12107Orientation.signs 25 0x705275b17291927172b0b180b2307230b08470644081804151b876b4769481945194b1846084b17491748174874174ba64b9))).map Grid.toRows)
private def box12107_10_gram10_run0 : Option (Grid 12) := box12107_10_gram10_run0Rows.map Grid.ofRows
private theorem box12107_10_gram10_run0_eq : (box12107_10_gram4_right.bind (run row12107Orientation.signs 25 0x705275b17291927172b0b180b2307230b08470644081804151b876b4769481945194b1846084b17491748174874174ba64b9)) = box12107_10_gram10_run0 := by decide +kernel

private theorem box12107_10_gram10_run : box12107_10_gram4_right.bind (run row12107Orientation.signs 25 0x705275b17291927172b0b180b2307230b08470644081804151b876b4769481945194b1846084b17491748174874174ba64b9) = box12107_10_gram10_run0 :=
  box12107_10_gram10_run0_eq

def box12107_10_gram10 : Tree 12 := .close 25 0x705275b17291927172b0b180b2307230b08470644081804151b876b4769481945194b1846084b17491748174874174ba64b9
private theorem box12107_10_gram10_checked : box12107_10_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram10_run (by decide +kernel)

def box12107_10_gram4 : Tree 12 := .split 0 0x0 4 11 (-168722682240237) box12107_10_gram5 box12107_10_gram10
private theorem box12107_10_gram4_checked : box12107_10_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_10_gram4_run box12107_10_gram4_left_eq box12107_10_gram4_right_eq box12107_10_gram5_checked box12107_10_gram10_checked

def box12107_10_gram2 : Tree 12 := .split 0 0x0 4 8 (74863296521839) box12107_10_gram3 box12107_10_gram4
private theorem box12107_10_gram2_checked : box12107_10_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_10_gram2_run box12107_10_gram2_left_eq box12107_10_gram2_right_eq box12107_10_gram3_checked box12107_10_gram4_checked

private def box12107_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram1_right.bind (run row12107Orientation.signs 10 0x923121303210219792b672b672b0b230b08484b9))).map Grid.toRows)
private def box12107_10_gram11_run0 : Option (Grid 12) := box12107_10_gram11_run0Rows.map Grid.ofRows
private theorem box12107_10_gram11_run0_eq : (box12107_10_gram1_right.bind (run row12107Orientation.signs 10 0x923121303210219792b672b672b0b230b08484b9)) = box12107_10_gram11_run0 := by decide +kernel

private theorem box12107_10_gram11_run : box12107_10_gram1_right.bind (run row12107Orientation.signs 10 0x923121303210219792b672b672b0b230b08484b9) = box12107_10_gram11_run0 :=
  box12107_10_gram11_run0_eq

def box12107_10_gram11 : Tree 12 := .close 10 0x923121303210219792b672b672b0b230b08484b9
private theorem box12107_10_gram11_checked : box12107_10_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram11_run (by decide +kernel)

def box12107_10_gram1 : Tree 12 := .split 4 0x70814081b4988194 4 11 (-129593686365699) box12107_10_gram2 box12107_10_gram11
private theorem box12107_10_gram1_checked : box12107_10_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_10_gram1_run box12107_10_gram1_left_eq box12107_10_gram1_right_eq box12107_10_gram2_checked box12107_10_gram11_checked

private def box12107_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8))).map Grid.toRows)
private def box12107_10_gram12_run0 : Option (Grid 12) := box12107_10_gram12_run0Rows.map Grid.ofRows
private theorem box12107_10_gram12_run0_eq : (box12107_10_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8)) = box12107_10_gram12_run0 := by decide +kernel

private theorem box12107_10_gram12_run : box12107_10_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8) = box12107_10_gram12_run0 :=
  box12107_10_gram12_run0_eq

private def box12107_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram12_run0 0 0 4 11 (-147187709998776) false).map Grid.toRows)
private def box12107_10_gram12_left : Option (Grid 12) := box12107_10_gram12_leftRows.map Grid.ofRows
private theorem box12107_10_gram12_left_eq : splitChild? row12107Orientation.signs box12107_10_gram12_run0 0 0 4 11 (-147187709998776) false = box12107_10_gram12_left := by decide +kernel

private def box12107_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram12_run0 0 0 4 11 (-147187709998776) true).map Grid.toRows)
private def box12107_10_gram12_right : Option (Grid 12) := box12107_10_gram12_rightRows.map Grid.ofRows
private theorem box12107_10_gram12_right_eq : splitChild? row12107Orientation.signs box12107_10_gram12_run0 0 0 4 11 (-147187709998776) true = box12107_10_gram12_right := by decide +kernel

private def box12107_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram12_left.bind (run row12107Orientation.signs 3 0x4391917474ba))).map Grid.toRows)
private def box12107_10_gram13_run0 : Option (Grid 12) := box12107_10_gram13_run0Rows.map Grid.ofRows
private theorem box12107_10_gram13_run0_eq : (box12107_10_gram12_left.bind (run row12107Orientation.signs 3 0x4391917474ba)) = box12107_10_gram13_run0 := by decide +kernel

private theorem box12107_10_gram13_run : box12107_10_gram12_left.bind (run row12107Orientation.signs 3 0x4391917474ba) = box12107_10_gram13_run0 :=
  box12107_10_gram13_run0_eq

private def box12107_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram13_run0 0 0 4 8 (163038303686166) false).map Grid.toRows)
private def box12107_10_gram13_left : Option (Grid 12) := box12107_10_gram13_leftRows.map Grid.ofRows
private theorem box12107_10_gram13_left_eq : splitChild? row12107Orientation.signs box12107_10_gram13_run0 0 0 4 8 (163038303686166) false = box12107_10_gram13_left := by decide +kernel

private def box12107_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram13_run0 0 0 4 8 (163038303686166) true).map Grid.toRows)
private def box12107_10_gram13_right : Option (Grid 12) := box12107_10_gram13_rightRows.map Grid.ofRows
private theorem box12107_10_gram13_right_eq : splitChild? row12107Orientation.signs box12107_10_gram13_run0 0 0 4 8 (163038303686166) true = box12107_10_gram13_right := by decide +kernel

private def box12107_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram13_left.bind (run row12107Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12107_10_gram14_run0 : Option (Grid 12) := box12107_10_gram14_run0Rows.map Grid.ofRows
private theorem box12107_10_gram14_run0_eq : (box12107_10_gram13_left.bind (run row12107Orientation.signs 2 0x43104031)) = box12107_10_gram14_run0 := by decide +kernel

private theorem box12107_10_gram14_run : box12107_10_gram13_left.bind (run row12107Orientation.signs 2 0x43104031) = box12107_10_gram14_run0 :=
  box12107_10_gram14_run0_eq

private def box12107_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram14_run0 0 0 4 11 (-177519694056775) false).map Grid.toRows)
private def box12107_10_gram14_left : Option (Grid 12) := box12107_10_gram14_leftRows.map Grid.ofRows
private theorem box12107_10_gram14_left_eq : splitChild? row12107Orientation.signs box12107_10_gram14_run0 0 0 4 11 (-177519694056775) false = box12107_10_gram14_left := by decide +kernel

private def box12107_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram14_run0 0 0 4 11 (-177519694056775) true).map Grid.toRows)
private def box12107_10_gram14_right : Option (Grid 12) := box12107_10_gram14_rightRows.map Grid.ofRows
private theorem box12107_10_gram14_right_eq : splitChild? row12107Orientation.signs box12107_10_gram14_run0 0 0 4 11 (-177519694056775) true = box12107_10_gram14_right := by decide +kernel

private def box12107_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram14_left.bind (run row12107Orientation.signs 23 0x40314310403143104031431040314310403143104031b1a461a44391a19772b67694a1749174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_10_gram15_run0 : Option (Grid 12) := box12107_10_gram15_run0Rows.map Grid.ofRows
private theorem box12107_10_gram15_run0_eq : (box12107_10_gram14_left.bind (run row12107Orientation.signs 23 0x40314310403143104031431040314310403143104031b1a461a44391a19772b67694a1749174a96474ba64b9a9b4)) = box12107_10_gram15_run0 := by decide +kernel

private theorem box12107_10_gram15_run : box12107_10_gram14_left.bind (run row12107Orientation.signs 23 0x40314310403143104031431040314310403143104031b1a461a44391a19772b67694a1749174a96474ba64b9a9b4) = box12107_10_gram15_run0 :=
  box12107_10_gram15_run0_eq

private def box12107_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram15_run0 0 0 4 8 (140631616471862) false).map Grid.toRows)
private def box12107_10_gram15_left : Option (Grid 12) := box12107_10_gram15_leftRows.map Grid.ofRows
private theorem box12107_10_gram15_left_eq : splitChild? row12107Orientation.signs box12107_10_gram15_run0 0 0 4 8 (140631616471862) false = box12107_10_gram15_left := by decide +kernel

private def box12107_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram15_run0 0 0 4 8 (140631616471862) true).map Grid.toRows)
private def box12107_10_gram15_right : Option (Grid 12) := box12107_10_gram15_rightRows.map Grid.ofRows
private theorem box12107_10_gram15_right_eq : splitChild? row12107Orientation.signs box12107_10_gram15_run0 0 0 4 8 (140631616471862) true = box12107_10_gram15_right := by decide +kernel

private def box12107_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram15_left.bind (run row12107Orientation.signs 28 0x921021b992b6b296906292b1927190312160612021b992b6b296938460849271216086406120608440318640431086946084403186404310))).map Grid.toRows)
private def box12107_10_gram16_run0 : Option (Grid 12) := box12107_10_gram16_run0Rows.map Grid.ofRows
private theorem box12107_10_gram16_run0_eq : (box12107_10_gram15_left.bind (run row12107Orientation.signs 28 0x921021b992b6b296906292b1927190312160612021b992b6b296938460849271216086406120608440318640431086946084403186404310)) = box12107_10_gram16_run0 := by decide +kernel

private theorem box12107_10_gram16_run : box12107_10_gram15_left.bind (run row12107Orientation.signs 28 0x921021b992b6b296906292b1927190312160612021b992b6b296938460849271216086406120608440318640431086946084403186404310) = box12107_10_gram16_run0 :=
  box12107_10_gram16_run0_eq

def box12107_10_gram16 : Tree 12 := .close 28 0x921021b992b6b296906292b1927190312160612021b992b6b296938460849271216086406120608440318640431086946084403186404310
private theorem box12107_10_gram16_checked : box12107_10_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box12107_10_gram16_run (by decide +kernel)

private def box12107_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram15_right.bind (run row12107Orientation.signs 2 0x6084a864))).map Grid.toRows)
private def box12107_10_gram17_run0 : Option (Grid 12) := box12107_10_gram17_run0Rows.map Grid.ofRows
private theorem box12107_10_gram17_run0_eq : (box12107_10_gram15_right.bind (run row12107Orientation.signs 2 0x6084a864)) = box12107_10_gram17_run0 := by decide +kernel

private theorem box12107_10_gram17_run : box12107_10_gram15_right.bind (run row12107Orientation.signs 2 0x6084a864) = box12107_10_gram17_run0 :=
  box12107_10_gram17_run0_eq

private def box12107_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram17_run0 0 0 4 11 (-192685686085775) false).map Grid.toRows)
private def box12107_10_gram17_left : Option (Grid 12) := box12107_10_gram17_leftRows.map Grid.ofRows
private theorem box12107_10_gram17_left_eq : splitChild? row12107Orientation.signs box12107_10_gram17_run0 0 0 4 11 (-192685686085775) false = box12107_10_gram17_left := by decide +kernel

private def box12107_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram17_run0 0 0 4 11 (-192685686085775) true).map Grid.toRows)
private def box12107_10_gram17_right : Option (Grid 12) := box12107_10_gram17_rightRows.map Grid.ofRows
private theorem box12107_10_gram17_right_eq : splitChild? row12107Orientation.signs box12107_10_gram17_run0 0 0 4 11 (-192685686085775) true = box12107_10_gram17_right := by decide +kernel

private def box12107_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram17_left.bind (run row12107Orientation.signs 17 0x621021b992b6b2969286b1a461a486946084a1749174864074ba64b986a9a9b486b4))).map Grid.toRows)
private def box12107_10_gram18_run0 : Option (Grid 12) := box12107_10_gram18_run0Rows.map Grid.ofRows
private theorem box12107_10_gram18_run0_eq : (box12107_10_gram17_left.bind (run row12107Orientation.signs 17 0x621021b992b6b2969286b1a461a486946084a1749174864074ba64b986a9a9b486b4)) = box12107_10_gram18_run0 := by decide +kernel

private theorem box12107_10_gram18_run : box12107_10_gram17_left.bind (run row12107Orientation.signs 17 0x621021b992b6b2969286b1a461a486946084a1749174864074ba64b986a9a9b486b4) = box12107_10_gram18_run0 :=
  box12107_10_gram18_run0_eq

def box12107_10_gram18 : Tree 12 := .close 17 0x621021b992b6b2969286b1a461a486946084a1749174864074ba64b986a9a9b486b4
private theorem box12107_10_gram18_checked : box12107_10_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12107_10_gram18_run (by decide +kernel)

private def box12107_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram17_right.bind (run row12107Orientation.signs 15 0x312021b992b6b286b1a48694a1749174864074ba64b9a197a9b486b4b894))).map Grid.toRows)
private def box12107_10_gram19_run0 : Option (Grid 12) := box12107_10_gram19_run0Rows.map Grid.ofRows
private theorem box12107_10_gram19_run0_eq : (box12107_10_gram17_right.bind (run row12107Orientation.signs 15 0x312021b992b6b286b1a48694a1749174864074ba64b9a197a9b486b4b894)) = box12107_10_gram19_run0 := by decide +kernel

private theorem box12107_10_gram19_run : box12107_10_gram17_right.bind (run row12107Orientation.signs 15 0x312021b992b6b286b1a48694a1749174864074ba64b9a197a9b486b4b894) = box12107_10_gram19_run0 :=
  box12107_10_gram19_run0_eq

def box12107_10_gram19 : Tree 12 := .close 15 0x312021b992b6b286b1a48694a1749174864074ba64b9a197a9b486b4b894
private theorem box12107_10_gram19_checked : box12107_10_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram19_run (by decide +kernel)

def box12107_10_gram17 : Tree 12 := .split 2 0x6084a864 4 11 (-192685686085775) box12107_10_gram18 box12107_10_gram19
private theorem box12107_10_gram17_checked : box12107_10_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box12107_10_gram17_run box12107_10_gram17_left_eq box12107_10_gram17_right_eq box12107_10_gram18_checked box12107_10_gram19_checked

def box12107_10_gram15 : Tree 12 := .split 23 0x40314310403143104031431040314310403143104031b1a461a44391a19772b67694a1749174a96474ba64b9a9b4 4 8 (140631616471862) box12107_10_gram16 box12107_10_gram17
private theorem box12107_10_gram15_checked : box12107_10_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12107_10_gram15_run box12107_10_gram15_left_eq box12107_10_gram15_right_eq box12107_10_gram16_checked box12107_10_gram17_checked

private def box12107_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram14_right.bind (run row12107Orientation.signs 29 0x72919271972172b02160b2307230612060b9b3a790b6b096b0846174607470649041903140314391a38776b48794769460849174a86474ba64b9))).map Grid.toRows)
private def box12107_10_gram20_run0 : Option (Grid 12) := box12107_10_gram20_run0Rows.map Grid.ofRows
private theorem box12107_10_gram20_run0_eq : (box12107_10_gram14_right.bind (run row12107Orientation.signs 29 0x72919271972172b02160b2307230612060b9b3a790b6b096b0846174607470649041903140314391a38776b48794769460849174a86474ba64b9)) = box12107_10_gram20_run0 := by decide +kernel

private theorem box12107_10_gram20_run : box12107_10_gram14_right.bind (run row12107Orientation.signs 29 0x72919271972172b02160b2307230612060b9b3a790b6b096b0846174607470649041903140314391a38776b48794769460849174a86474ba64b9) = box12107_10_gram20_run0 :=
  box12107_10_gram20_run0_eq

def box12107_10_gram20 : Tree 12 := .close 29 0x72919271972172b02160b2307230612060b9b3a790b6b096b0846174607470649041903140314391a38776b48794769460849174a86474ba64b9
private theorem box12107_10_gram20_checked : box12107_10_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram20_run (by decide +kernel)

def box12107_10_gram14 : Tree 12 := .split 2 0x43104031 4 11 (-177519694056775) box12107_10_gram15 box12107_10_gram20
private theorem box12107_10_gram14_checked : box12107_10_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box12107_10_gram14_run box12107_10_gram14_left_eq box12107_10_gram14_right_eq box12107_10_gram15_checked box12107_10_gram20_checked

private def box12107_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram13_right.bind (run row12107Orientation.signs 7 0x75a8428587baa86454a886a4a864))).map Grid.toRows)
private def box12107_10_gram21_run0 : Option (Grid 12) := box12107_10_gram21_run0Rows.map Grid.ofRows
private theorem box12107_10_gram21_run0_eq : (box12107_10_gram13_right.bind (run row12107Orientation.signs 7 0x75a8428587baa86454a886a4a864)) = box12107_10_gram21_run0 := by decide +kernel

private theorem box12107_10_gram21_run : box12107_10_gram13_right.bind (run row12107Orientation.signs 7 0x75a8428587baa86454a886a4a864) = box12107_10_gram21_run0 :=
  box12107_10_gram21_run0_eq

private def box12107_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram21_run0 0 0 4 11 (-177519694056775) false).map Grid.toRows)
private def box12107_10_gram21_left : Option (Grid 12) := box12107_10_gram21_leftRows.map Grid.ofRows
private theorem box12107_10_gram21_left_eq : splitChild? row12107Orientation.signs box12107_10_gram21_run0 0 0 4 11 (-177519694056775) false = box12107_10_gram21_left := by decide +kernel

private def box12107_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_10_gram21_run0 0 0 4 11 (-177519694056775) true).map Grid.toRows)
private def box12107_10_gram21_right : Option (Grid 12) := box12107_10_gram21_rightRows.map Grid.ofRows
private theorem box12107_10_gram21_right_eq : splitChild? row12107Orientation.signs box12107_10_gram21_run0 0 0 4 11 (-177519694056775) true = box12107_10_gram21_right := by decide +kernel

private def box12107_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram21_left.bind (run row12107Orientation.signs 19 0x312021b992b6b296b1a4927121303210a197219772b676949174a964725474ba64b942b5a9b4))).map Grid.toRows)
private def box12107_10_gram22_run0 : Option (Grid 12) := box12107_10_gram22_run0Rows.map Grid.ofRows
private theorem box12107_10_gram22_run0_eq : (box12107_10_gram21_left.bind (run row12107Orientation.signs 19 0x312021b992b6b296b1a4927121303210a197219772b676949174a964725474ba64b942b5a9b4)) = box12107_10_gram22_run0 := by decide +kernel

private theorem box12107_10_gram22_run : box12107_10_gram21_left.bind (run row12107Orientation.signs 19 0x312021b992b6b296b1a4927121303210a197219772b676949174a964725474ba64b942b5a9b4) = box12107_10_gram22_run0 :=
  box12107_10_gram22_run0_eq

def box12107_10_gram22 : Tree 12 := .close 19 0x312021b992b6b296b1a4927121303210a197219772b676949174a964725474ba64b942b5a9b4
private theorem box12107_10_gram22_checked : box12107_10_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box12107_10_gram22_run (by decide +kernel)

private def box12107_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram21_right.bind (run row12107Orientation.signs 18 0x7641612060a8219772b67285a08576b486a475a461a47694a194a9849174a07474ba64b9))).map Grid.toRows)
private def box12107_10_gram23_run0 : Option (Grid 12) := box12107_10_gram23_run0Rows.map Grid.ofRows
private theorem box12107_10_gram23_run0_eq : (box12107_10_gram21_right.bind (run row12107Orientation.signs 18 0x7641612060a8219772b67285a08576b486a475a461a47694a194a9849174a07474ba64b9)) = box12107_10_gram23_run0 := by decide +kernel

private theorem box12107_10_gram23_run : box12107_10_gram21_right.bind (run row12107Orientation.signs 18 0x7641612060a8219772b67285a08576b486a475a461a47694a194a9849174a07474ba64b9) = box12107_10_gram23_run0 :=
  box12107_10_gram23_run0_eq

def box12107_10_gram23 : Tree 12 := .close 18 0x7641612060a8219772b67285a08576b486a475a461a47694a194a9849174a07474ba64b9
private theorem box12107_10_gram23_checked : box12107_10_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram23_run (by decide +kernel)

def box12107_10_gram21 : Tree 12 := .split 7 0x75a8428587baa86454a886a4a864 4 11 (-177519694056775) box12107_10_gram22 box12107_10_gram23
private theorem box12107_10_gram21_checked : box12107_10_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box12107_10_gram21_run box12107_10_gram21_left_eq box12107_10_gram21_right_eq box12107_10_gram22_checked box12107_10_gram23_checked

def box12107_10_gram13 : Tree 12 := .split 3 0x4391917474ba 4 8 (163038303686166) box12107_10_gram14 box12107_10_gram21
private theorem box12107_10_gram13_checked : box12107_10_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box12107_10_gram13_run box12107_10_gram13_left_eq box12107_10_gram13_right_eq box12107_10_gram14_checked box12107_10_gram21_checked

private def box12107_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_10_gram12_right.bind (run row12107Orientation.signs 17 0x923121303210219792b672b69341b2304310b0844031431040314391917484ba74ba))).map Grid.toRows)
private def box12107_10_gram24_run0 : Option (Grid 12) := box12107_10_gram24_run0Rows.map Grid.ofRows
private theorem box12107_10_gram24_run0_eq : (box12107_10_gram12_right.bind (run row12107Orientation.signs 17 0x923121303210219792b672b69341b2304310b0844031431040314391917484ba74ba)) = box12107_10_gram24_run0 := by decide +kernel

private theorem box12107_10_gram24_run : box12107_10_gram12_right.bind (run row12107Orientation.signs 17 0x923121303210219792b672b69341b2304310b0844031431040314391917484ba74ba) = box12107_10_gram24_run0 :=
  box12107_10_gram24_run0_eq

def box12107_10_gram24 : Tree 12 := .close 17 0x923121303210219792b672b69341b2304310b0844031431040314391917484ba74ba
private theorem box12107_10_gram24_checked : box12107_10_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_10_gram24_run (by decide +kernel)

def box12107_10_gram12 : Tree 12 := .split 7 0x431040314310403143104031b4a8 4 11 (-147187709998776) box12107_10_gram13 box12107_10_gram24
private theorem box12107_10_gram12_checked : box12107_10_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_10_gram12_run box12107_10_gram12_left_eq box12107_10_gram12_right_eq box12107_10_gram13_checked box12107_10_gram24_checked

def box12107_10_gram0 : Tree 12 := .split 27 0x21303210b3a792b6b29621303210a3b7b3a792b6b2962130321092b6b29621303210a3b792b6b2964391937192b682b561949174b083 4 8 (118224929257558) box12107_10_gram1 box12107_10_gram12
private theorem box12107_10_gram0_checked : box12107_10_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_10_start = true :=
  Tree.checkToFrom_split_eq box12107_10_gram0_run box12107_10_gram0_left_eq box12107_10_gram0_right_eq box12107_10_gram1_checked box12107_10_gram12_checked

def box12107_10 : CoherenceTree 12 := .box box12107_10_gram0

theorem box12107_10_checked : box12107_10.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12107_10_gram0)
    box12107_10_start_eq box12107_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
