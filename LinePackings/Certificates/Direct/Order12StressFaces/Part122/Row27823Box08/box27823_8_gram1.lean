module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.Bounds

/-! # Gram checks for row 27823 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram0_left.bind (run row27823Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27823_8_gram1_run0 : Option (Grid 12) := box27823_8_gram1_run0Rows.map Grid.ofRows
private theorem box27823_8_gram1_run0_eq : (box27823_8_gram0_left.bind (run row27823Orientation.signs 1 0xb253)) = box27823_8_gram1_run0 := by decide +kernel

private theorem box27823_8_gram1_run : box27823_8_gram0_left.bind (run row27823Orientation.signs 1 0xb253) = box27823_8_gram1_run0 :=
  box27823_8_gram1_run0_eq

private def box27823_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram1_run0 0 0 1 11 (98096912331752) false).map Grid.toRows)
private def box27823_8_gram1_left : Option (Grid 12) := box27823_8_gram1_leftRows.map Grid.ofRows
private theorem box27823_8_gram1_left_eq : splitChild? row27823Orientation.signs box27823_8_gram1_run0 0 0 1 11 (98096912331752) false = box27823_8_gram1_left := by decide +kernel

private def box27823_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram1_run0 0 0 1 11 (98096912331752) true).map Grid.toRows)
private def box27823_8_gram1_right : Option (Grid 12) := box27823_8_gram1_rightRows.map Grid.ofRows
private theorem box27823_8_gram1_right_eq : splitChild? row27823Orientation.signs box27823_8_gram1_run0 0 0 1 11 (98096912331752) true = box27823_8_gram1_right := by decide +kernel

private theorem box27823_8_gram2_run : box27823_8_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_8_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_8_gram1_left

private def box27823_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram1_left 0 0 3 11 (-137558979173343) false).map Grid.toRows)
private def box27823_8_gram2_left : Option (Grid 12) := box27823_8_gram2_leftRows.map Grid.ofRows
private theorem box27823_8_gram2_left_eq : splitChild? row27823Orientation.signs box27823_8_gram1_left 0 0 3 11 (-137558979173343) false = box27823_8_gram2_left := by decide +kernel

private def box27823_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram1_left 0 0 3 11 (-137558979173343) true).map Grid.toRows)
private def box27823_8_gram2_right : Option (Grid 12) := box27823_8_gram2_rightRows.map Grid.ofRows
private theorem box27823_8_gram2_right_eq : splitChild? row27823Orientation.signs box27823_8_gram1_left 0 0 3 11 (-137558979173343) true = box27823_8_gram2_right := by decide +kernel

private def box27823_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b4937493b0739753b25353b2ba72b3524231213032b973b842a792b6749352739753b253925353b24210a2b7b7839783b041403143b973b832b598b3b753b25343b1))).map Grid.toRows)
private def box27823_8_gram3_run0 : Option (Grid 12) := box27823_8_gram3_run0Rows.map Grid.ofRows
private theorem box27823_8_gram3_run0_eq : (box27823_8_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b4937493b0739753b25353b2ba72b3524231213032b973b842a792b6749352739753b253925353b24210a2b7b7839783b041403143b973b832b598b3b753b25343b1)) = box27823_8_gram3_run0 := by decide +kernel

private def box27823_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram3_run0.bind (run row27823Orientation.signs 4 0xb42042a7a2b4b493))).map Grid.toRows)
private def box27823_8_gram3_run32 : Option (Grid 12) := box27823_8_gram3_run32Rows.map Grid.ofRows
private theorem box27823_8_gram3_run32_eq : (box27823_8_gram3_run0.bind (run row27823Orientation.signs 4 0xb42042a7a2b4b493)) = box27823_8_gram3_run32 := by decide +kernel

private theorem box27823_8_gram3_run : box27823_8_gram2_left.bind (run row27823Orientation.signs 36 0xb42042a7a2b4b4937493b0739753b25353b2ba72b3524231213032b973b842a792b6749352739753b253925353b24210a2b7b7839783b041403143b973b832b598b3b753b25343b1) = box27823_8_gram3_run32 :=
  run_from_eq row27823Orientation.signs 32 4 0xb42042a7a2b4b4937493b0739753b25353b2ba72b3524231213032b973b842a792b6749352739753b253925353b24210a2b7b7839783b041403143b973b832b598b3b753b25343b1 box27823_8_gram3_run0_eq (box27823_8_gram3_run32_eq)

def box27823_8_gram3 : Tree 12 := .close 36 0xb42042a7a2b4b4937493b0739753b25353b2ba72b3524231213032b973b842a792b6749352739753b253925353b24210a2b7b7839783b041403143b973b832b598b3b753b25343b1
private theorem box27823_8_gram3_checked : box27823_8_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram3_run (by decide +kernel)

private theorem box27823_8_gram4_run : box27823_8_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_8_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_8_gram2_right

private def box27823_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram2_right 0 0 1 11 (65479493121034) false).map Grid.toRows)
private def box27823_8_gram4_left : Option (Grid 12) := box27823_8_gram4_leftRows.map Grid.ofRows
private theorem box27823_8_gram4_left_eq : splitChild? row27823Orientation.signs box27823_8_gram2_right 0 0 1 11 (65479493121034) false = box27823_8_gram4_left := by decide +kernel

private def box27823_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram2_right 0 0 1 11 (65479493121034) true).map Grid.toRows)
private def box27823_8_gram4_right : Option (Grid 12) := box27823_8_gram4_rightRows.map Grid.ofRows
private theorem box27823_8_gram4_right_eq : splitChild? row27823Orientation.signs box27823_8_gram2_right 0 0 1 11 (65479493121034) true = box27823_8_gram4_right := by decide +kernel

private def box27823_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram4_left.bind (run row27823Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box27823_8_gram5_run0 : Option (Grid 12) := box27823_8_gram5_run0Rows.map Grid.ofRows
private theorem box27823_8_gram5_run0_eq : (box27823_8_gram4_left.bind (run row27823Orientation.signs 1 0x21b5)) = box27823_8_gram5_run0 := by decide +kernel

private theorem box27823_8_gram5_run : box27823_8_gram4_left.bind (run row27823Orientation.signs 1 0x21b5) = box27823_8_gram5_run0 :=
  box27823_8_gram5_run0_eq

private def box27823_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram5_run0 0 0 3 11 (-118337655044135) false).map Grid.toRows)
private def box27823_8_gram5_left : Option (Grid 12) := box27823_8_gram5_leftRows.map Grid.ofRows
private theorem box27823_8_gram5_left_eq : splitChild? row27823Orientation.signs box27823_8_gram5_run0 0 0 3 11 (-118337655044135) false = box27823_8_gram5_left := by decide +kernel

private def box27823_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram5_run0 0 0 3 11 (-118337655044135) true).map Grid.toRows)
private def box27823_8_gram5_right : Option (Grid 12) := box27823_8_gram5_rightRows.map Grid.ofRows
private theorem box27823_8_gram5_right_eq : splitChild? row27823Orientation.signs box27823_8_gram5_run0 0 0 3 11 (-118337655044135) true = box27823_8_gram5_right := by decide +kernel

private def box27823_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram5_left.bind (run row27823Orientation.signs 4 0x63b943b998b3b253))).map Grid.toRows)
private def box27823_8_gram6_run0 : Option (Grid 12) := box27823_8_gram6_run0Rows.map Grid.ofRows
private theorem box27823_8_gram6_run0_eq : (box27823_8_gram5_left.bind (run row27823Orientation.signs 4 0x63b943b998b3b253)) = box27823_8_gram6_run0 := by decide +kernel

private theorem box27823_8_gram6_run : box27823_8_gram5_left.bind (run row27823Orientation.signs 4 0x63b943b998b3b253) = box27823_8_gram6_run0 :=
  box27823_8_gram6_run0_eq

private def box27823_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram6_run0 0 0 1 11 (49170783515675) false).map Grid.toRows)
private def box27823_8_gram6_left : Option (Grid 12) := box27823_8_gram6_leftRows.map Grid.ofRows
private theorem box27823_8_gram6_left_eq : splitChild? row27823Orientation.signs box27823_8_gram6_run0 0 0 1 11 (49170783515675) false = box27823_8_gram6_left := by decide +kernel

private def box27823_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram6_run0 0 0 1 11 (49170783515675) true).map Grid.toRows)
private def box27823_8_gram6_right : Option (Grid 12) := box27823_8_gram6_rightRows.map Grid.ofRows
private theorem box27823_8_gram6_right_eq : splitChild? row27823Orientation.signs box27823_8_gram6_run0 0 0 1 11 (49170783515675) true = box27823_8_gram6_right := by decide +kernel

private def box27823_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram6_left.bind (run row27823Orientation.signs 23 0xb2a1ba61ba5121b061a861b5a184819365b252b1b251b051a19491b3502121b091b881b3849384b143b1b251b031))).map Grid.toRows)
private def box27823_8_gram7_run0 : Option (Grid 12) := box27823_8_gram7_run0Rows.map Grid.ofRows
private theorem box27823_8_gram7_run0_eq : (box27823_8_gram6_left.bind (run row27823Orientation.signs 23 0xb2a1ba61ba5121b061a861b5a184819365b252b1b251b051a19491b3502121b091b881b3849384b143b1b251b031)) = box27823_8_gram7_run0 := by decide +kernel

private theorem box27823_8_gram7_run : box27823_8_gram6_left.bind (run row27823Orientation.signs 23 0xb2a1ba61ba5121b061a861b5a184819365b252b1b251b051a19491b3502121b091b881b3849384b143b1b251b031) = box27823_8_gram7_run0 :=
  box27823_8_gram7_run0_eq

def box27823_8_gram7 : Tree 12 := .close 23 0xb2a1ba61ba5121b061a861b5a184819365b252b1b251b051a19491b3502121b091b881b3849384b143b1b251b031
private theorem box27823_8_gram7_checked : box27823_8_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram7_run (by decide +kernel)

private def box27823_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031))).map Grid.toRows)
private def box27823_8_gram8_run0 : Option (Grid 12) := box27823_8_gram8_run0Rows.map Grid.ofRows
private theorem box27823_8_gram8_run0_eq : (box27823_8_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031)) = box27823_8_gram8_run0 := by decide +kernel

private theorem box27823_8_gram8_run : box27823_8_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031) = box27823_8_gram8_run0 :=
  box27823_8_gram8_run0_eq

def box27823_8_gram8 : Tree 12 := .close 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031
private theorem box27823_8_gram8_checked : box27823_8_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram8_run (by decide +kernel)

def box27823_8_gram6 : Tree 12 := .split 4 0x63b943b998b3b253 1 11 (49170783515675) box27823_8_gram7 box27823_8_gram8
private theorem box27823_8_gram6_checked : box27823_8_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram6_run box27823_8_gram6_left_eq box27823_8_gram6_right_eq box27823_8_gram7_checked box27823_8_gram8_checked

private def box27823_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram5_right.bind (run row27823Orientation.signs 3 0x91b898b381b3))).map Grid.toRows)
private def box27823_8_gram9_run0 : Option (Grid 12) := box27823_8_gram9_run0Rows.map Grid.ofRows
private theorem box27823_8_gram9_run0_eq : (box27823_8_gram5_right.bind (run row27823Orientation.signs 3 0x91b898b381b3)) = box27823_8_gram9_run0 := by decide +kernel

private theorem box27823_8_gram9_run : box27823_8_gram5_right.bind (run row27823Orientation.signs 3 0x91b898b381b3) = box27823_8_gram9_run0 :=
  box27823_8_gram9_run0_eq

private def box27823_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram9_run0 0 0 1 11 (49170783515675) false).map Grid.toRows)
private def box27823_8_gram9_left : Option (Grid 12) := box27823_8_gram9_leftRows.map Grid.ofRows
private theorem box27823_8_gram9_left_eq : splitChild? row27823Orientation.signs box27823_8_gram9_run0 0 0 1 11 (49170783515675) false = box27823_8_gram9_left := by decide +kernel

private def box27823_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram9_run0 0 0 1 11 (49170783515675) true).map Grid.toRows)
private def box27823_8_gram9_right : Option (Grid 12) := box27823_8_gram9_rightRows.map Grid.ofRows
private theorem box27823_8_gram9_right_eq : splitChild? row27823Orientation.signs box27823_8_gram9_run0 0 0 1 11 (49170783515675) true = box27823_8_gram9_right := by decide +kernel

private def box27823_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram9_left.bind (run row27823Orientation.signs 26 0xa82121303210a18484938193a182915284b143b182b132b14391a281b25192312130b210321021b5a19491b381b332b1b251b031))).map Grid.toRows)
private def box27823_8_gram10_run0 : Option (Grid 12) := box27823_8_gram10_run0Rows.map Grid.ofRows
private theorem box27823_8_gram10_run0_eq : (box27823_8_gram9_left.bind (run row27823Orientation.signs 26 0xa82121303210a18484938193a182915284b143b182b132b14391a281b25192312130b210321021b5a19491b381b332b1b251b031)) = box27823_8_gram10_run0 := by decide +kernel

private theorem box27823_8_gram10_run : box27823_8_gram9_left.bind (run row27823Orientation.signs 26 0xa82121303210a18484938193a182915284b143b182b132b14391a281b25192312130b210321021b5a19491b381b332b1b251b031) = box27823_8_gram10_run0 :=
  box27823_8_gram10_run0_eq

def box27823_8_gram10 : Tree 12 := .close 26 0xa82121303210a18484938193a182915284b143b182b132b14391a281b25192312130b210321021b5a19491b381b332b1b251b031
private theorem box27823_8_gram10_checked : box27823_8_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram10_run (by decide +kernel)

private def box27823_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram9_right.bind (run row27823Orientation.signs 23 0xa094a06260b1a981a281a82121b061a861b5a18482b1b25121b0a194a981b2518193a19491b3849384b143b1b031))).map Grid.toRows)
private def box27823_8_gram11_run0 : Option (Grid 12) := box27823_8_gram11_run0Rows.map Grid.ofRows
private theorem box27823_8_gram11_run0_eq : (box27823_8_gram9_right.bind (run row27823Orientation.signs 23 0xa094a06260b1a981a281a82121b061a861b5a18482b1b25121b0a194a981b2518193a19491b3849384b143b1b031)) = box27823_8_gram11_run0 := by decide +kernel

private theorem box27823_8_gram11_run : box27823_8_gram9_right.bind (run row27823Orientation.signs 23 0xa094a06260b1a981a281a82121b061a861b5a18482b1b25121b0a194a981b2518193a19491b3849384b143b1b031) = box27823_8_gram11_run0 :=
  box27823_8_gram11_run0_eq

def box27823_8_gram11 : Tree 12 := .close 23 0xa094a06260b1a981a281a82121b061a861b5a18482b1b25121b0a194a981b2518193a19491b3849384b143b1b031
private theorem box27823_8_gram11_checked : box27823_8_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram11_run (by decide +kernel)

def box27823_8_gram9 : Tree 12 := .split 3 0x91b898b381b3 1 11 (49170783515675) box27823_8_gram10 box27823_8_gram11
private theorem box27823_8_gram9_checked : box27823_8_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram9_run box27823_8_gram9_left_eq box27823_8_gram9_right_eq box27823_8_gram10_checked box27823_8_gram11_checked

def box27823_8_gram5 : Tree 12 := .split 1 0x21b5 3 11 (-118337655044135) box27823_8_gram6 box27823_8_gram9
private theorem box27823_8_gram5_checked : box27823_8_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram5_run box27823_8_gram5_left_eq box27823_8_gram5_right_eq box27823_8_gram6_checked box27823_8_gram9_checked

private def box27823_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b143b1b041))).map Grid.toRows)
private def box27823_8_gram12_run0 : Option (Grid 12) := box27823_8_gram12_run0Rows.map Grid.ofRows
private theorem box27823_8_gram12_run0_eq : (box27823_8_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b143b1b041)) = box27823_8_gram12_run0 := by decide +kernel

private theorem box27823_8_gram12_run : box27823_8_gram4_right.bind (run row27823Orientation.signs 4 0x61b884b143b1b041) = box27823_8_gram12_run0 :=
  box27823_8_gram12_run0_eq

private def box27823_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram12_run0 0 0 3 11 (-118337655044135) false).map Grid.toRows)
private def box27823_8_gram12_left : Option (Grid 12) := box27823_8_gram12_leftRows.map Grid.ofRows
private theorem box27823_8_gram12_left_eq : splitChild? row27823Orientation.signs box27823_8_gram12_run0 0 0 3 11 (-118337655044135) false = box27823_8_gram12_left := by decide +kernel

private def box27823_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram12_run0 0 0 3 11 (-118337655044135) true).map Grid.toRows)
private def box27823_8_gram12_right : Option (Grid 12) := box27823_8_gram12_rightRows.map Grid.ofRows
private theorem box27823_8_gram12_right_eq : splitChild? row27823Orientation.signs box27823_8_gram12_run0 0 0 3 11 (-118337655044135) true = box27823_8_gram12_right := by decide +kernel

private def box27823_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram12_left.bind (run row27823Orientation.signs 21 0x312032a721a7a394a253a5b1a981a3413210ba84a184b493849343b973b871b598b391b3b753a3b143b1))).map Grid.toRows)
private def box27823_8_gram13_run0 : Option (Grid 12) := box27823_8_gram13_run0Rows.map Grid.ofRows
private theorem box27823_8_gram13_run0_eq : (box27823_8_gram12_left.bind (run row27823Orientation.signs 21 0x312032a721a7a394a253a5b1a981a3413210ba84a184b493849343b973b871b598b391b3b753a3b143b1)) = box27823_8_gram13_run0 := by decide +kernel

private theorem box27823_8_gram13_run : box27823_8_gram12_left.bind (run row27823Orientation.signs 21 0x312032a721a7a394a253a5b1a981a3413210ba84a184b493849343b973b871b598b391b3b753a3b143b1) = box27823_8_gram13_run0 :=
  box27823_8_gram13_run0_eq

def box27823_8_gram13 : Tree 12 := .close 21 0x312032a721a7a394a253a5b1a981a3413210ba84a184b493849343b973b871b598b391b3b753a3b143b1
private theorem box27823_8_gram13_checked : box27823_8_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram13_run (by decide +kernel)

private def box27823_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram12_right.bind (run row27823Orientation.signs 5 0xa186618464a8849398b3))).map Grid.toRows)
private def box27823_8_gram14_run0 : Option (Grid 12) := box27823_8_gram14_run0Rows.map Grid.ofRows
private theorem box27823_8_gram14_run0_eq : (box27823_8_gram12_right.bind (run row27823Orientation.signs 5 0xa186618464a8849398b3)) = box27823_8_gram14_run0 := by decide +kernel

private theorem box27823_8_gram14_run : box27823_8_gram12_right.bind (run row27823Orientation.signs 5 0xa186618464a8849398b3) = box27823_8_gram14_run0 :=
  box27823_8_gram14_run0_eq

private def box27823_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram14_run0 0 0 1 11 (81788202726393) false).map Grid.toRows)
private def box27823_8_gram14_left : Option (Grid 12) := box27823_8_gram14_leftRows.map Grid.ofRows
private theorem box27823_8_gram14_left_eq : splitChild? row27823Orientation.signs box27823_8_gram14_run0 0 0 1 11 (81788202726393) false = box27823_8_gram14_left := by decide +kernel

private def box27823_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram14_run0 0 0 1 11 (81788202726393) true).map Grid.toRows)
private def box27823_8_gram14_right : Option (Grid 12) := box27823_8_gram14_rightRows.map Grid.ofRows
private theorem box27823_8_gram14_right_eq : splitChild? row27823Orientation.signs box27823_8_gram14_run0 0 0 1 11 (81788202726393) true = box27823_8_gram14_right := by decide +kernel

private def box27823_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram14_left.bind (run row27823Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box27823_8_gram15_run0 : Option (Grid 12) := box27823_8_gram15_run0Rows.map Grid.ofRows
private theorem box27823_8_gram15_run0_eq : (box27823_8_gram14_left.bind (run row27823Orientation.signs 1 0x21b5)) = box27823_8_gram15_run0 := by decide +kernel

private theorem box27823_8_gram15_run : box27823_8_gram14_left.bind (run row27823Orientation.signs 1 0x21b5) = box27823_8_gram15_run0 :=
  box27823_8_gram15_run0_eq

private def box27823_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram15_run0 0 0 3 11 (-108726992979531) false).map Grid.toRows)
private def box27823_8_gram15_left : Option (Grid 12) := box27823_8_gram15_leftRows.map Grid.ofRows
private theorem box27823_8_gram15_left_eq : splitChild? row27823Orientation.signs box27823_8_gram15_run0 0 0 3 11 (-108726992979531) false = box27823_8_gram15_left := by decide +kernel

private def box27823_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram15_run0 0 0 3 11 (-108726992979531) true).map Grid.toRows)
private def box27823_8_gram15_right : Option (Grid 12) := box27823_8_gram15_rightRows.map Grid.ofRows
private theorem box27823_8_gram15_right_eq : splitChild? row27823Orientation.signs box27823_8_gram15_run0 0 0 3 11 (-108726992979531) true = box27823_8_gram15_right := by decide +kernel

private def box27823_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram15_left.bind (run row27823Orientation.signs 30 0xa062a2b1213032a760b4a394a094a184b49384939083a2b18091ba81a981b041a041403143b973b864a8a18498b391b381b38493b753b25343b1b031))).map Grid.toRows)
private def box27823_8_gram16_run0 : Option (Grid 12) := box27823_8_gram16_run0Rows.map Grid.ofRows
private theorem box27823_8_gram16_run0_eq : (box27823_8_gram15_left.bind (run row27823Orientation.signs 30 0xa062a2b1213032a760b4a394a094a184b49384939083a2b18091ba81a981b041a041403143b973b864a8a18498b391b381b38493b753b25343b1b031)) = box27823_8_gram16_run0 := by decide +kernel

private theorem box27823_8_gram16_run : box27823_8_gram15_left.bind (run row27823Orientation.signs 30 0xa062a2b1213032a760b4a394a094a184b49384939083a2b18091ba81a981b041a041403143b973b864a8a18498b391b381b38493b753b25343b1b031) = box27823_8_gram16_run0 :=
  box27823_8_gram16_run0_eq

def box27823_8_gram16 : Tree 12 := .close 30 0xa062a2b1213032a760b4a394a094a184b49384939083a2b18091ba81a981b041a041403143b973b864a8a18498b391b381b38493b753b25343b1b031
private theorem box27823_8_gram16_checked : box27823_8_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram16_run (by decide +kernel)

private def box27823_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram15_right.bind (run row27823Orientation.signs 17 0xa0949053a062a2b1ba81a98121b060b4a18495b391b381b3b493b25353b150b1b031))).map Grid.toRows)
private def box27823_8_gram17_run0 : Option (Grid 12) := box27823_8_gram17_run0Rows.map Grid.ofRows
private theorem box27823_8_gram17_run0_eq : (box27823_8_gram15_right.bind (run row27823Orientation.signs 17 0xa0949053a062a2b1ba81a98121b060b4a18495b391b381b3b493b25353b150b1b031)) = box27823_8_gram17_run0 := by decide +kernel

private theorem box27823_8_gram17_run : box27823_8_gram15_right.bind (run row27823Orientation.signs 17 0xa0949053a062a2b1ba81a98121b060b4a18495b391b381b3b493b25353b150b1b031) = box27823_8_gram17_run0 :=
  box27823_8_gram17_run0_eq

def box27823_8_gram17 : Tree 12 := .close 17 0xa0949053a062a2b1ba81a98121b060b4a18495b391b381b3b493b25353b150b1b031
private theorem box27823_8_gram17_checked : box27823_8_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram17_run (by decide +kernel)

def box27823_8_gram15 : Tree 12 := .split 1 0x21b5 3 11 (-108726992979531) box27823_8_gram16 box27823_8_gram17
private theorem box27823_8_gram15_checked : box27823_8_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram15_run box27823_8_gram15_left_eq box27823_8_gram15_right_eq box27823_8_gram16_checked box27823_8_gram17_checked

private def box27823_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram14_right.bind (run row27823Orientation.signs 26 0x9140913090a49083a062a2b060b4a094a062a2b18091a9814031215064a860b4a18491b3b493849384b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_8_gram18_run0 : Option (Grid 12) := box27823_8_gram18_run0Rows.map Grid.ofRows
private theorem box27823_8_gram18_run0_eq : (box27823_8_gram14_right.bind (run row27823Orientation.signs 26 0x9140913090a49083a062a2b060b4a094a062a2b18091a9814031215064a860b4a18491b3b493849384b143b150b1ba81b041b031)) = box27823_8_gram18_run0 := by decide +kernel

private theorem box27823_8_gram18_run : box27823_8_gram14_right.bind (run row27823Orientation.signs 26 0x9140913090a49083a062a2b060b4a094a062a2b18091a9814031215064a860b4a18491b3b493849384b143b150b1ba81b041b031) = box27823_8_gram18_run0 :=
  box27823_8_gram18_run0_eq

def box27823_8_gram18 : Tree 12 := .close 26 0x9140913090a49083a062a2b060b4a094a062a2b18091a9814031215064a860b4a18491b3b493849384b143b150b1ba81b041b031
private theorem box27823_8_gram18_checked : box27823_8_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram18_run (by decide +kernel)

def box27823_8_gram14 : Tree 12 := .split 5 0xa186618464a8849398b3 1 11 (81788202726393) box27823_8_gram15 box27823_8_gram18
private theorem box27823_8_gram14_checked : box27823_8_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram14_run box27823_8_gram14_left_eq box27823_8_gram14_right_eq box27823_8_gram15_checked box27823_8_gram18_checked

def box27823_8_gram12 : Tree 12 := .split 4 0x61b884b143b1b041 3 11 (-118337655044135) box27823_8_gram13 box27823_8_gram14
private theorem box27823_8_gram12_checked : box27823_8_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram12_run box27823_8_gram12_left_eq box27823_8_gram12_right_eq box27823_8_gram13_checked box27823_8_gram14_checked

def box27823_8_gram4 : Tree 12 := .split 0 0x0 1 11 (65479493121034) box27823_8_gram5 box27823_8_gram12
private theorem box27823_8_gram4_checked : box27823_8_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram4_run box27823_8_gram4_left_eq box27823_8_gram4_right_eq box27823_8_gram5_checked box27823_8_gram12_checked

def box27823_8_gram2 : Tree 12 := .split 0 0x0 3 11 (-137558979173343) box27823_8_gram3 box27823_8_gram4
private theorem box27823_8_gram2_checked : box27823_8_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram2_run box27823_8_gram2_left_eq box27823_8_gram2_right_eq box27823_8_gram3_checked box27823_8_gram4_checked

private def box27823_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram1_right.bind (run row27823Orientation.signs 32 0xa0949083a06298b1a9818041a2b060b4a094a18498b3b4938493a062a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a88493b193914398b143b1ba81b041b031))).map Grid.toRows)
private def box27823_8_gram19_run0 : Option (Grid 12) := box27823_8_gram19_run0Rows.map Grid.ofRows
private theorem box27823_8_gram19_run0_eq : (box27823_8_gram1_right.bind (run row27823Orientation.signs 32 0xa0949083a06298b1a9818041a2b060b4a094a18498b3b4938493a062a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a88493b193914398b143b1ba81b041b031)) = box27823_8_gram19_run0 := by decide +kernel

private def box27823_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram19_run0.bind (run row27823Orientation.signs 8 0xa0949083a06298b1a9818041a2b060b4))).map Grid.toRows)
private def box27823_8_gram19_run32 : Option (Grid 12) := box27823_8_gram19_run32Rows.map Grid.ofRows
private theorem box27823_8_gram19_run32_eq : (box27823_8_gram19_run0.bind (run row27823Orientation.signs 8 0xa0949083a06298b1a9818041a2b060b4)) = box27823_8_gram19_run32 := by decide +kernel

private theorem box27823_8_gram19_run : box27823_8_gram1_right.bind (run row27823Orientation.signs 40 0xa0949083a06298b1a9818041a2b060b4a094a18498b3b4938493a062a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a88493b193914398b143b1ba81b041b031) = box27823_8_gram19_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0xa0949083a06298b1a9818041a2b060b4a094a18498b3b4938493a062a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a88493b193914398b143b1ba81b041b031 box27823_8_gram19_run0_eq (box27823_8_gram19_run32_eq)

def box27823_8_gram19 : Tree 12 := .close 40 0xa0949083a06298b1a9818041a2b060b4a094a18498b3b4938493a062a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a88493b193914398b143b1ba81b041b031
private theorem box27823_8_gram19_checked : box27823_8_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram19_run (by decide +kernel)

def box27823_8_gram1 : Tree 12 := .split 1 0xb253 1 11 (98096912331752) box27823_8_gram2 box27823_8_gram19
theorem box27823_8_gram1_checked : box27823_8_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram1_run box27823_8_gram1_left_eq box27823_8_gram1_right_eq box27823_8_gram2_checked box27823_8_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
