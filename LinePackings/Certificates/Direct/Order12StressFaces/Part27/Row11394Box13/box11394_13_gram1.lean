module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.Bounds

/-! # Gram checks for row 11394 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11394_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram0_left.bind (run row11394Orientation.signs 3 0x425353b8b085))).map Grid.toRows)
private def box11394_13_gram1_run0 : Option (Grid 12) := box11394_13_gram1_run0Rows.map Grid.ofRows
private theorem box11394_13_gram1_run0_eq : (box11394_13_gram0_left.bind (run row11394Orientation.signs 3 0x425353b8b085)) = box11394_13_gram1_run0 := by decide +kernel

private theorem box11394_13_gram1_run : box11394_13_gram0_left.bind (run row11394Orientation.signs 3 0x425353b8b085) = box11394_13_gram1_run0 :=
  box11394_13_gram1_run0_eq

private def box11394_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram1_run0 0 0 5 10 (87304417929287) false).map Grid.toRows)
private def box11394_13_gram1_left : Option (Grid 12) := box11394_13_gram1_leftRows.map Grid.ofRows
private theorem box11394_13_gram1_left_eq : splitChild? row11394Orientation.signs box11394_13_gram1_run0 0 0 5 10 (87304417929287) false = box11394_13_gram1_left := by decide +kernel

private def box11394_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram1_run0 0 0 5 10 (87304417929287) true).map Grid.toRows)
private def box11394_13_gram1_right : Option (Grid 12) := box11394_13_gram1_rightRows.map Grid.ofRows
private theorem box11394_13_gram1_right_eq : splitChild? row11394Orientation.signs box11394_13_gram1_run0 0 0 5 10 (87304417929287) true = box11394_13_gram1_right := by decide +kernel

private def box11394_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram1_left.bind (run row11394Orientation.signs 1 0xb084))).map Grid.toRows)
private def box11394_13_gram2_run0 : Option (Grid 12) := box11394_13_gram2_run0Rows.map Grid.ofRows
private theorem box11394_13_gram2_run0_eq : (box11394_13_gram1_left.bind (run row11394Orientation.signs 1 0xb084)) = box11394_13_gram2_run0 := by decide +kernel

private theorem box11394_13_gram2_run : box11394_13_gram1_left.bind (run row11394Orientation.signs 1 0xb084) = box11394_13_gram2_run0 :=
  box11394_13_gram2_run0_eq

private def box11394_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram2_run0 0 0 5 11 (-132067360807005) false).map Grid.toRows)
private def box11394_13_gram2_left : Option (Grid 12) := box11394_13_gram2_leftRows.map Grid.ofRows
private theorem box11394_13_gram2_left_eq : splitChild? row11394Orientation.signs box11394_13_gram2_run0 0 0 5 11 (-132067360807005) false = box11394_13_gram2_left := by decide +kernel

private def box11394_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram2_run0 0 0 5 11 (-132067360807005) true).map Grid.toRows)
private def box11394_13_gram2_right : Option (Grid 12) := box11394_13_gram2_rightRows.map Grid.ofRows
private theorem box11394_13_gram2_right_eq : splitChild? row11394Orientation.signs box11394_13_gram2_run0 0 0 5 11 (-132067360807005) true = box11394_13_gram2_right := by decide +kernel

private def box11394_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram2_left.bind (run row11394Orientation.signs 3 0x53b853b7b580))).map Grid.toRows)
private def box11394_13_gram3_run0 : Option (Grid 12) := box11394_13_gram3_run0Rows.map Grid.ofRows
private theorem box11394_13_gram3_run0_eq : (box11394_13_gram2_left.bind (run row11394Orientation.signs 3 0x53b853b7b580)) = box11394_13_gram3_run0 := by decide +kernel

private theorem box11394_13_gram3_run : box11394_13_gram2_left.bind (run row11394Orientation.signs 3 0x53b853b7b580) = box11394_13_gram3_run0 :=
  box11394_13_gram3_run0_eq

def box11394_13_gram3 : Tree 12 := .close 3 0x53b853b7b580
private theorem box11394_13_gram3_checked : box11394_13_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram3_run (by decide +kernel)

private def box11394_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram2_right.bind (run row11394Orientation.signs 26 0x6072708132414031b13021304320403143203241403121304320b084324140312130432087b574b582b5b3753241403121304320))).map Grid.toRows)
private def box11394_13_gram4_run0 : Option (Grid 12) := box11394_13_gram4_run0Rows.map Grid.ofRows
private theorem box11394_13_gram4_run0_eq : (box11394_13_gram2_right.bind (run row11394Orientation.signs 26 0x6072708132414031b13021304320403143203241403121304320b084324140312130432087b574b582b5b3753241403121304320)) = box11394_13_gram4_run0 := by decide +kernel

private theorem box11394_13_gram4_run : box11394_13_gram2_right.bind (run row11394Orientation.signs 26 0x6072708132414031b13021304320403143203241403121304320b084324140312130432087b574b582b5b3753241403121304320) = box11394_13_gram4_run0 :=
  box11394_13_gram4_run0_eq

private def box11394_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram4_run0 0 0 5 10 (57493355015807) false).map Grid.toRows)
private def box11394_13_gram4_left : Option (Grid 12) := box11394_13_gram4_leftRows.map Grid.ofRows
private theorem box11394_13_gram4_left_eq : splitChild? row11394Orientation.signs box11394_13_gram4_run0 0 0 5 10 (57493355015807) false = box11394_13_gram4_left := by decide +kernel

private def box11394_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram4_run0 0 0 5 10 (57493355015807) true).map Grid.toRows)
private def box11394_13_gram4_right : Option (Grid 12) := box11394_13_gram4_rightRows.map Grid.ofRows
private theorem box11394_13_gram4_right_eq : splitChild? row11394Orientation.signs box11394_13_gram4_run0 0 0 5 10 (57493355015807) true = box11394_13_gram4_right := by decide +kernel

private theorem box11394_13_gram5_run : box11394_13_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram4_left

private def box11394_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram4_left 0 0 5 11 (-115181101750785) false).map Grid.toRows)
private def box11394_13_gram5_left : Option (Grid 12) := box11394_13_gram5_leftRows.map Grid.ofRows
private theorem box11394_13_gram5_left_eq : splitChild? row11394Orientation.signs box11394_13_gram4_left 0 0 5 11 (-115181101750785) false = box11394_13_gram5_left := by decide +kernel

private def box11394_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram4_left 0 0 5 11 (-115181101750785) true).map Grid.toRows)
private def box11394_13_gram5_right : Option (Grid 12) := box11394_13_gram5_rightRows.map Grid.ofRows
private theorem box11394_13_gram5_right_eq : splitChild? row11394Orientation.signs box11394_13_gram4_left 0 0 5 11 (-115181101750785) true = box11394_13_gram5_right := by decide +kernel

private def box11394_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram5_left.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485))).map Grid.toRows)
private def box11394_13_gram6_run0 : Option (Grid 12) := box11394_13_gram6_run0Rows.map Grid.ofRows
private theorem box11394_13_gram6_run0_eq : (box11394_13_gram5_left.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485)) = box11394_13_gram6_run0 := by decide +kernel

private theorem box11394_13_gram6_run : box11394_13_gram5_left.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485) = box11394_13_gram6_run0 :=
  box11394_13_gram6_run0_eq

def box11394_13_gram6 : Tree 12 := .close 15 0xa2b6b2a6a296a2549254425395ba92baa4b953b8a2b692b6b2a6a2b5b485
private theorem box11394_13_gram6_checked : box11394_13_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram6_run (by decide +kernel)

private def box11394_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram5_right.bind (run row11394Orientation.signs 3 0xb4a9a47574b5))).map Grid.toRows)
private def box11394_13_gram7_run0 : Option (Grid 12) := box11394_13_gram7_run0Rows.map Grid.ofRows
private theorem box11394_13_gram7_run0_eq : (box11394_13_gram5_right.bind (run row11394Orientation.signs 3 0xb4a9a47574b5)) = box11394_13_gram7_run0 := by decide +kernel

private theorem box11394_13_gram7_run : box11394_13_gram5_right.bind (run row11394Orientation.signs 3 0xb4a9a47574b5) = box11394_13_gram7_run0 :=
  box11394_13_gram7_run0_eq

private def box11394_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram7_run0 0 0 5 10 (42587823559067) false).map Grid.toRows)
private def box11394_13_gram7_left : Option (Grid 12) := box11394_13_gram7_leftRows.map Grid.ofRows
private theorem box11394_13_gram7_left_eq : splitChild? row11394Orientation.signs box11394_13_gram7_run0 0 0 5 10 (42587823559067) false = box11394_13_gram7_left := by decide +kernel

private def box11394_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram7_run0 0 0 5 10 (42587823559067) true).map Grid.toRows)
private def box11394_13_gram7_right : Option (Grid 12) := box11394_13_gram7_rightRows.map Grid.ofRows
private theorem box11394_13_gram7_right_eq : splitChild? row11394Orientation.signs box11394_13_gram7_run0 0 0 5 10 (42587823559067) true = box11394_13_gram7_right := by decide +kernel

private def box11394_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram7_left.bind (run row11394Orientation.signs 10 0x50b990b850b8b09898a59085905495ba50b8b084))).map Grid.toRows)
private def box11394_13_gram8_run0 : Option (Grid 12) := box11394_13_gram8_run0Rows.map Grid.ofRows
private theorem box11394_13_gram8_run0_eq : (box11394_13_gram7_left.bind (run row11394Orientation.signs 10 0x50b990b850b8b09898a59085905495ba50b8b084)) = box11394_13_gram8_run0 := by decide +kernel

private theorem box11394_13_gram8_run : box11394_13_gram7_left.bind (run row11394Orientation.signs 10 0x50b990b850b8b09898a59085905495ba50b8b084) = box11394_13_gram8_run0 :=
  box11394_13_gram8_run0_eq

def box11394_13_gram8 : Tree 12 := .close 10 0x50b990b850b8b09898a59085905495ba50b8b084
private theorem box11394_13_gram8_checked : box11394_13_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram8_run (by decide +kernel)

private def box11394_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram7_right.bind (run row11394Orientation.signs 12 0xa29792a6a29697b5925495ba92baa2b692b6b2a6a7b5a2b5))).map Grid.toRows)
private def box11394_13_gram9_run0 : Option (Grid 12) := box11394_13_gram9_run0Rows.map Grid.ofRows
private theorem box11394_13_gram9_run0_eq : (box11394_13_gram7_right.bind (run row11394Orientation.signs 12 0xa29792a6a29697b5925495ba92baa2b692b6b2a6a7b5a2b5)) = box11394_13_gram9_run0 := by decide +kernel

private theorem box11394_13_gram9_run : box11394_13_gram7_right.bind (run row11394Orientation.signs 12 0xa29792a6a29697b5925495ba92baa2b692b6b2a6a7b5a2b5) = box11394_13_gram9_run0 :=
  box11394_13_gram9_run0_eq

def box11394_13_gram9 : Tree 12 := .close 12 0xa29792a6a29697b5925495ba92baa2b692b6b2a6a7b5a2b5
private theorem box11394_13_gram9_checked : box11394_13_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram9_run (by decide +kernel)

def box11394_13_gram7 : Tree 12 := .split 3 0xb4a9a47574b5 5 10 (42587823559067) box11394_13_gram8 box11394_13_gram9
private theorem box11394_13_gram7_checked : box11394_13_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram7_run box11394_13_gram7_left_eq box11394_13_gram7_right_eq box11394_13_gram8_checked box11394_13_gram9_checked

def box11394_13_gram5 : Tree 12 := .split 0 0x0 5 11 (-115181101750785) box11394_13_gram6 box11394_13_gram7
private theorem box11394_13_gram5_checked : box11394_13_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram5_run box11394_13_gram5_left_eq box11394_13_gram5_right_eq box11394_13_gram6_checked box11394_13_gram7_checked

private def box11394_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram4_right.bind (run row11394Orientation.signs 32 0x40314021214021304320321021b840a7b2a674b582a542a570a4a084a254b1548143a062b1325132703232414031432042baa4b9b4a9a2b6b2a6a2b5a0b5b4a574a5a475))).map Grid.toRows)
private def box11394_13_gram10_run0 : Option (Grid 12) := box11394_13_gram10_run0Rows.map Grid.ofRows
private theorem box11394_13_gram10_run0_eq : (box11394_13_gram4_right.bind (run row11394Orientation.signs 32 0x40314021214021304320321021b840a7b2a674b582a542a570a4a084a254b1548143a062b1325132703232414031432042baa4b9b4a9a2b6b2a6a2b5a0b5b4a574a5a475)) = box11394_13_gram10_run0 := by decide +kernel

private def box11394_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram10_run0.bind (run row11394Orientation.signs 2 0x40314021))).map Grid.toRows)
private def box11394_13_gram10_run32 : Option (Grid 12) := box11394_13_gram10_run32Rows.map Grid.ofRows
private theorem box11394_13_gram10_run32_eq : (box11394_13_gram10_run0.bind (run row11394Orientation.signs 2 0x40314021)) = box11394_13_gram10_run32 := by decide +kernel

private theorem box11394_13_gram10_run : box11394_13_gram4_right.bind (run row11394Orientation.signs 34 0x40314021214021304320321021b840a7b2a674b582a542a570a4a084a254b1548143a062b1325132703232414031432042baa4b9b4a9a2b6b2a6a2b5a0b5b4a574a5a475) = box11394_13_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x40314021214021304320321021b840a7b2a674b582a542a570a4a084a254b1548143a062b1325132703232414031432042baa4b9b4a9a2b6b2a6a2b5a0b5b4a574a5a475 box11394_13_gram10_run0_eq (box11394_13_gram10_run32_eq)

def box11394_13_gram10 : Tree 12 := .close 34 0x40314021214021304320321021b840a7b2a674b582a542a570a4a084a254b1548143a062b1325132703232414031432042baa4b9b4a9a2b6b2a6a2b5a0b5b4a574a5a475
private theorem box11394_13_gram10_checked : box11394_13_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram10_run (by decide +kernel)

def box11394_13_gram4 : Tree 12 := .split 26 0x6072708132414031b13021304320403143203241403121304320b084324140312130432087b574b582b5b3753241403121304320 5 10 (57493355015807) box11394_13_gram5 box11394_13_gram10
private theorem box11394_13_gram4_checked : box11394_13_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram4_run box11394_13_gram4_left_eq box11394_13_gram4_right_eq box11394_13_gram5_checked box11394_13_gram10_checked

def box11394_13_gram2 : Tree 12 := .split 1 0xb084 5 11 (-132067360807005) box11394_13_gram3 box11394_13_gram4
private theorem box11394_13_gram2_checked : box11394_13_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram2_run box11394_13_gram2_left_eq box11394_13_gram2_right_eq box11394_13_gram3_checked box11394_13_gram4_checked

private def box11394_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5))).map Grid.toRows)
private def box11394_13_gram11_run0 : Option (Grid 12) := box11394_13_gram11_run0Rows.map Grid.ofRows
private theorem box11394_13_gram11_run0_eq : (box11394_13_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5)) = box11394_13_gram11_run0 := by decide +kernel

private theorem box11394_13_gram11_run : box11394_13_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5) = box11394_13_gram11_run0 :=
  box11394_13_gram11_run0_eq

def box11394_13_gram11 : Tree 12 := .close 3 0xa2b6b2a6a2b5
private theorem box11394_13_gram11_checked : box11394_13_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram11_run (by decide +kernel)

def box11394_13_gram1 : Tree 12 := .split 3 0x425353b8b085 5 10 (87304417929287) box11394_13_gram2 box11394_13_gram11
theorem box11394_13_gram1_checked : box11394_13_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram1_run box11394_13_gram1_left_eq box11394_13_gram1_right_eq box11394_13_gram2_checked box11394_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
