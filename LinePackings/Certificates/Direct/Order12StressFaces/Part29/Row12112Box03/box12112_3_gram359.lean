module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_3_gram359_run : box12112_3_gram259_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram259_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram259_right

private def box12112_3_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram259_right 0 0 2 3 (82013866506657) false).map Grid.toRows)
private def box12112_3_gram359_left : Option (Grid 12) := box12112_3_gram359_leftRows.map Grid.ofRows
private theorem box12112_3_gram359_left_eq : splitChild? row12112Orientation.signs box12112_3_gram259_right 0 0 2 3 (82013866506657) false = box12112_3_gram359_left := by decide +kernel

private def box12112_3_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram259_right 0 0 2 3 (82013866506657) true).map Grid.toRows)
private def box12112_3_gram359_right : Option (Grid 12) := box12112_3_gram359_rightRows.map Grid.ofRows
private theorem box12112_3_gram359_right_eq : splitChild? row12112Orientation.signs box12112_3_gram259_right 0 0 2 3 (82013866506657) true = box12112_3_gram359_right := by decide +kernel

private theorem box12112_3_gram360_run : box12112_3_gram359_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram359_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram359_left

private def box12112_3_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram359_left 0 0 3 6 (59123870560233) false).map Grid.toRows)
private def box12112_3_gram360_left : Option (Grid 12) := box12112_3_gram360_leftRows.map Grid.ofRows
private theorem box12112_3_gram360_left_eq : splitChild? row12112Orientation.signs box12112_3_gram359_left 0 0 3 6 (59123870560233) false = box12112_3_gram360_left := by decide +kernel

private def box12112_3_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram359_left 0 0 3 6 (59123870560233) true).map Grid.toRows)
private def box12112_3_gram360_right : Option (Grid 12) := box12112_3_gram360_rightRows.map Grid.ofRows
private theorem box12112_3_gram360_right_eq : splitChild? row12112Orientation.signs box12112_3_gram359_left 0 0 3 6 (59123870560233) true = box12112_3_gram360_right := by decide +kernel

private def box12112_3_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram360_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_3_gram361_run0 : Option (Grid 12) := box12112_3_gram361_run0Rows.map Grid.ofRows
private theorem box12112_3_gram361_run0_eq : (box12112_3_gram360_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_3_gram361_run0 := by decide +kernel

private theorem box12112_3_gram361_run : box12112_3_gram360_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_3_gram361_run0 :=
  box12112_3_gram361_run0_eq

private def box12112_3_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram361_run0 0 0 2 8 (-64539015101104) false).map Grid.toRows)
private def box12112_3_gram361_left : Option (Grid 12) := box12112_3_gram361_leftRows.map Grid.ofRows
private theorem box12112_3_gram361_left_eq : splitChild? row12112Orientation.signs box12112_3_gram361_run0 0 0 2 8 (-64539015101104) false = box12112_3_gram361_left := by decide +kernel

private def box12112_3_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram361_run0 0 0 2 8 (-64539015101104) true).map Grid.toRows)
private def box12112_3_gram361_right : Option (Grid 12) := box12112_3_gram361_rightRows.map Grid.ofRows
private theorem box12112_3_gram361_right_eq : splitChild? row12112Orientation.signs box12112_3_gram361_run0 0 0 2 8 (-64539015101104) true = box12112_3_gram361_right := by decide +kernel

private theorem box12112_3_gram362_run : box12112_3_gram361_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram361_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram361_left

private def box12112_3_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram361_left 0 0 2 3 (48615378070552) false).map Grid.toRows)
private def box12112_3_gram362_left : Option (Grid 12) := box12112_3_gram362_leftRows.map Grid.ofRows
private theorem box12112_3_gram362_left_eq : splitChild? row12112Orientation.signs box12112_3_gram361_left 0 0 2 3 (48615378070552) false = box12112_3_gram362_left := by decide +kernel

private def box12112_3_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram361_left 0 0 2 3 (48615378070552) true).map Grid.toRows)
private def box12112_3_gram362_right : Option (Grid 12) := box12112_3_gram362_rightRows.map Grid.ofRows
private theorem box12112_3_gram362_right_eq : splitChild? row12112Orientation.signs box12112_3_gram361_left 0 0 2 3 (48615378070552) true = box12112_3_gram362_right := by decide +kernel

private def box12112_3_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram362_left.bind (run row12112Orientation.signs 7 0x8263638286328263638286526532))).map Grid.toRows)
private def box12112_3_gram363_run0 : Option (Grid 12) := box12112_3_gram363_run0Rows.map Grid.ofRows
private theorem box12112_3_gram363_run0_eq : (box12112_3_gram362_left.bind (run row12112Orientation.signs 7 0x8263638286328263638286526532)) = box12112_3_gram363_run0 := by decide +kernel

private theorem box12112_3_gram363_run : box12112_3_gram362_left.bind (run row12112Orientation.signs 7 0x8263638286328263638286526532) = box12112_3_gram363_run0 :=
  box12112_3_gram363_run0_eq

def box12112_3_gram363 : Tree 12 := .close 7 0x8263638286328263638286526532
private theorem box12112_3_gram363_checked : box12112_3_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram363_run (by decide +kernel)

private def box12112_3_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram362_right.bind (run row12112Orientation.signs 4 0x5162865261322130))).map Grid.toRows)
private def box12112_3_gram364_run0 : Option (Grid 12) := box12112_3_gram364_run0Rows.map Grid.ofRows
private theorem box12112_3_gram364_run0_eq : (box12112_3_gram362_right.bind (run row12112Orientation.signs 4 0x5162865261322130)) = box12112_3_gram364_run0 := by decide +kernel

private theorem box12112_3_gram364_run : box12112_3_gram362_right.bind (run row12112Orientation.signs 4 0x5162865261322130) = box12112_3_gram364_run0 :=
  box12112_3_gram364_run0_eq

private def box12112_3_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram364_run0 0 0 3 6 (34890056494875) false).map Grid.toRows)
private def box12112_3_gram364_left : Option (Grid 12) := box12112_3_gram364_leftRows.map Grid.ofRows
private theorem box12112_3_gram364_left_eq : splitChild? row12112Orientation.signs box12112_3_gram364_run0 0 0 3 6 (34890056494875) false = box12112_3_gram364_left := by decide +kernel

private def box12112_3_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram364_run0 0 0 3 6 (34890056494875) true).map Grid.toRows)
private def box12112_3_gram364_right : Option (Grid 12) := box12112_3_gram364_rightRows.map Grid.ofRows
private theorem box12112_3_gram364_right_eq : splitChild? row12112Orientation.signs box12112_3_gram364_run0 0 0 3 6 (34890056494875) true = box12112_3_gram364_right := by decide +kernel

private def box12112_3_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram364_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_3_gram365_run0 : Option (Grid 12) := box12112_3_gram365_run0Rows.map Grid.ofRows
private theorem box12112_3_gram365_run0_eq : (box12112_3_gram364_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_3_gram365_run0 := by decide +kernel

private theorem box12112_3_gram365_run : box12112_3_gram364_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_3_gram365_run0 :=
  box12112_3_gram365_run0_eq

private def box12112_3_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram365_run0 0 0 2 8 (-87205418697259) false).map Grid.toRows)
private def box12112_3_gram365_left : Option (Grid 12) := box12112_3_gram365_leftRows.map Grid.ofRows
private theorem box12112_3_gram365_left_eq : splitChild? row12112Orientation.signs box12112_3_gram365_run0 0 0 2 8 (-87205418697259) false = box12112_3_gram365_left := by decide +kernel

private def box12112_3_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram365_run0 0 0 2 8 (-87205418697259) true).map Grid.toRows)
private def box12112_3_gram365_right : Option (Grid 12) := box12112_3_gram365_rightRows.map Grid.ofRows
private theorem box12112_3_gram365_right_eq : splitChild? row12112Orientation.signs box12112_3_gram365_run0 0 0 2 8 (-87205418697259) true = box12112_3_gram365_right := by decide +kernel

private theorem box12112_3_gram366_run : box12112_3_gram365_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram365_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram365_left

private def box12112_3_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram365_left 0 0 2 3 (65314622288604) false).map Grid.toRows)
private def box12112_3_gram366_left : Option (Grid 12) := box12112_3_gram366_leftRows.map Grid.ofRows
private theorem box12112_3_gram366_left_eq : splitChild? row12112Orientation.signs box12112_3_gram365_left 0 0 2 3 (65314622288604) false = box12112_3_gram366_left := by decide +kernel

private def box12112_3_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram365_left 0 0 2 3 (65314622288604) true).map Grid.toRows)
private def box12112_3_gram366_right : Option (Grid 12) := box12112_3_gram366_rightRows.map Grid.ofRows
private theorem box12112_3_gram366_right_eq : splitChild? row12112Orientation.signs box12112_3_gram365_left 0 0 2 3 (65314622288604) true = box12112_3_gram366_right := by decide +kernel

private def box12112_3_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram366_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132))).map Grid.toRows)
private def box12112_3_gram367_run0 : Option (Grid 12) := box12112_3_gram367_run0Rows.map Grid.ofRows
private theorem box12112_3_gram367_run0_eq : (box12112_3_gram366_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132)) = box12112_3_gram367_run0 := by decide +kernel

private theorem box12112_3_gram367_run : box12112_3_gram366_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132) = box12112_3_gram367_run0 :=
  box12112_3_gram367_run0_eq

def box12112_3_gram367 : Tree 12 := .close 6 0x819491828461863281326132
private theorem box12112_3_gram367_checked : box12112_3_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram367_run (by decide +kernel)

private def box12112_3_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram366_right.bind (run row12112Orientation.signs 31 0xb273b263b321b387b1a5b873b863b563b263b372b17265327283b263b37286327281a1947283b263538291825182b1628652653281326132513292712130))).map Grid.toRows)
private def box12112_3_gram368_run0 : Option (Grid 12) := box12112_3_gram368_run0Rows.map Grid.ofRows
private theorem box12112_3_gram368_run0_eq : (box12112_3_gram366_right.bind (run row12112Orientation.signs 31 0xb273b263b321b387b1a5b873b863b563b263b372b17265327283b263b37286327281a1947283b263538291825182b1628652653281326132513292712130)) = box12112_3_gram368_run0 := by decide +kernel

private theorem box12112_3_gram368_run : box12112_3_gram366_right.bind (run row12112Orientation.signs 31 0xb273b263b321b387b1a5b873b863b563b263b372b17265327283b263b37286327281a1947283b263538291825182b1628652653281326132513292712130) = box12112_3_gram368_run0 :=
  box12112_3_gram368_run0_eq

def box12112_3_gram368 : Tree 12 := .close 31 0xb273b263b321b387b1a5b873b863b563b263b372b17265327283b263b37286327281a1947283b263538291825182b1628652653281326132513292712130
private theorem box12112_3_gram368_checked : box12112_3_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram368_run (by decide +kernel)

def box12112_3_gram366 : Tree 12 := .split 0 0x0 2 3 (65314622288604) box12112_3_gram367 box12112_3_gram368
private theorem box12112_3_gram366_checked : box12112_3_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram365_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram366_run box12112_3_gram366_left_eq box12112_3_gram366_right_eq box12112_3_gram367_checked box12112_3_gram368_checked

private def box12112_3_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram365_right.bind (run row12112Orientation.signs 16 0x76b376836382863263b7b3877683b873b863b37286327283b263726363828652))).map Grid.toRows)
private def box12112_3_gram369_run0 : Option (Grid 12) := box12112_3_gram369_run0Rows.map Grid.ofRows
private theorem box12112_3_gram369_run0_eq : (box12112_3_gram365_right.bind (run row12112Orientation.signs 16 0x76b376836382863263b7b3877683b873b863b37286327283b263726363828652)) = box12112_3_gram369_run0 := by decide +kernel

private theorem box12112_3_gram369_run : box12112_3_gram365_right.bind (run row12112Orientation.signs 16 0x76b376836382863263b7b3877683b873b863b37286327283b263726363828652) = box12112_3_gram369_run0 :=
  box12112_3_gram369_run0_eq

def box12112_3_gram369 : Tree 12 := .close 16 0x76b376836382863263b7b3877683b873b863b37286327283b263726363828652
private theorem box12112_3_gram369_checked : box12112_3_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram365_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram369_run (by decide +kernel)

def box12112_3_gram365 : Tree 12 := .split 1 0x7683 2 8 (-87205418697259) box12112_3_gram366 box12112_3_gram369
private theorem box12112_3_gram365_checked : box12112_3_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram365_run box12112_3_gram365_left_eq box12112_3_gram365_right_eq box12112_3_gram366_checked box12112_3_gram369_checked

private def box12112_3_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram364_right.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_3_gram370_run0 : Option (Grid 12) := box12112_3_gram370_run0Rows.map Grid.ofRows
private theorem box12112_3_gram370_run0_eq : (box12112_3_gram364_right.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_3_gram370_run0 := by decide +kernel

private theorem box12112_3_gram370_run : box12112_3_gram364_right.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_3_gram370_run0 :=
  box12112_3_gram370_run0_eq

private def box12112_3_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram370_run0 0 0 2 8 (-87205418697259) false).map Grid.toRows)
private def box12112_3_gram370_left : Option (Grid 12) := box12112_3_gram370_leftRows.map Grid.ofRows
private theorem box12112_3_gram370_left_eq : splitChild? row12112Orientation.signs box12112_3_gram370_run0 0 0 2 8 (-87205418697259) false = box12112_3_gram370_left := by decide +kernel

private def box12112_3_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram370_run0 0 0 2 8 (-87205418697259) true).map Grid.toRows)
private def box12112_3_gram370_right : Option (Grid 12) := box12112_3_gram370_rightRows.map Grid.ofRows
private theorem box12112_3_gram370_right_eq : splitChild? row12112Orientation.signs box12112_3_gram370_run0 0 0 2 8 (-87205418697259) true = box12112_3_gram370_right := by decide +kernel

private theorem box12112_3_gram371_run : box12112_3_gram370_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram370_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram370_left

private def box12112_3_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram370_left 0 0 2 3 (65314622288604) false).map Grid.toRows)
private def box12112_3_gram371_left : Option (Grid 12) := box12112_3_gram371_leftRows.map Grid.ofRows
private theorem box12112_3_gram371_left_eq : splitChild? row12112Orientation.signs box12112_3_gram370_left 0 0 2 3 (65314622288604) false = box12112_3_gram371_left := by decide +kernel

private def box12112_3_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram370_left 0 0 2 3 (65314622288604) true).map Grid.toRows)
private def box12112_3_gram371_right : Option (Grid 12) := box12112_3_gram371_rightRows.map Grid.ofRows
private theorem box12112_3_gram371_right_eq : splitChild? row12112Orientation.signs box12112_3_gram370_left 0 0 2 3 (65314622288604) true = box12112_3_gram371_right := by decide +kernel

private def box12112_3_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram371_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_3_gram372_run0 : Option (Grid 12) := box12112_3_gram372_run0Rows.map Grid.ofRows
private theorem box12112_3_gram372_run0_eq : (box12112_3_gram371_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_3_gram372_run0 := by decide +kernel

private theorem box12112_3_gram372_run : box12112_3_gram371_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_3_gram372_run0 :=
  box12112_3_gram372_run0_eq

def box12112_3_gram372 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_3_gram372_checked : box12112_3_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram371_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram372_run (by decide +kernel)

private def box12112_3_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram371_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263b3729162653272819271538672837183b26391825182b162863281326132513292712130))).map Grid.toRows)
private def box12112_3_gram373_run0 : Option (Grid 12) := box12112_3_gram373_run0Rows.map Grid.ofRows
private theorem box12112_3_gram373_run0_eq : (box12112_3_gram371_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263b3729162653272819271538672837183b26391825182b162863281326132513292712130)) = box12112_3_gram373_run0 := by decide +kernel

private theorem box12112_3_gram373_run : box12112_3_gram371_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263b3729162653272819271538672837183b26391825182b162863281326132513292712130) = box12112_3_gram373_run0 :=
  box12112_3_gram373_run0_eq

def box12112_3_gram373 : Tree 12 := .close 23 0x21b7b1a5a194b563b263b3729162653272819271538672837183b26391825182b162863281326132513292712130
private theorem box12112_3_gram373_checked : box12112_3_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram371_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram373_run (by decide +kernel)

def box12112_3_gram371 : Tree 12 := .split 0 0x0 2 3 (65314622288604) box12112_3_gram372 box12112_3_gram373
private theorem box12112_3_gram371_checked : box12112_3_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram370_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram371_run box12112_3_gram371_left_eq box12112_3_gram371_right_eq box12112_3_gram372_checked box12112_3_gram373_checked

private def box12112_3_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram370_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_3_gram374_run0 : Option (Grid 12) := box12112_3_gram374_run0Rows.map Grid.ofRows
private theorem box12112_3_gram374_run0_eq : (box12112_3_gram370_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_3_gram374_run0 := by decide +kernel

private theorem box12112_3_gram374_run : box12112_3_gram370_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_3_gram374_run0 :=
  box12112_3_gram374_run0_eq

def box12112_3_gram374 : Tree 12 := .close 2 0x86328620
private theorem box12112_3_gram374_checked : box12112_3_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram374_run (by decide +kernel)

def box12112_3_gram370 : Tree 12 := .split 3 0x865265326032 2 8 (-87205418697259) box12112_3_gram371 box12112_3_gram374
private theorem box12112_3_gram370_checked : box12112_3_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram370_run box12112_3_gram370_left_eq box12112_3_gram370_right_eq box12112_3_gram371_checked box12112_3_gram374_checked

def box12112_3_gram364 : Tree 12 := .split 4 0x5162865261322130 3 6 (34890056494875) box12112_3_gram365 box12112_3_gram370
private theorem box12112_3_gram364_checked : box12112_3_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram364_run box12112_3_gram364_left_eq box12112_3_gram364_right_eq box12112_3_gram365_checked box12112_3_gram370_checked

def box12112_3_gram362 : Tree 12 := .split 0 0x0 2 3 (48615378070552) box12112_3_gram363 box12112_3_gram364
private theorem box12112_3_gram362_checked : box12112_3_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram362_run box12112_3_gram362_left_eq box12112_3_gram362_right_eq box12112_3_gram363_checked box12112_3_gram364_checked

private def box12112_3_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram361_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_3_gram375_run0 : Option (Grid 12) := box12112_3_gram375_run0Rows.map Grid.ofRows
private theorem box12112_3_gram375_run0_eq : (box12112_3_gram361_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_3_gram375_run0 := by decide +kernel

private theorem box12112_3_gram375_run : box12112_3_gram361_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_3_gram375_run0 :=
  box12112_3_gram375_run0_eq

def box12112_3_gram375 : Tree 12 := .close 2 0x86528632
private theorem box12112_3_gram375_checked : box12112_3_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram375_run (by decide +kernel)

def box12112_3_gram361 : Tree 12 := .split 3 0x613065326032 2 8 (-64539015101104) box12112_3_gram362 box12112_3_gram375
private theorem box12112_3_gram361_checked : box12112_3_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram361_run box12112_3_gram361_left_eq box12112_3_gram361_right_eq box12112_3_gram362_checked box12112_3_gram375_checked

private def box12112_3_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram360_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_3_gram376_run0 : Option (Grid 12) := box12112_3_gram376_run0Rows.map Grid.ofRows
private theorem box12112_3_gram376_run0_eq : (box12112_3_gram360_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_3_gram376_run0 := by decide +kernel

private theorem box12112_3_gram376_run : box12112_3_gram360_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_3_gram376_run0 :=
  box12112_3_gram376_run0_eq

private def box12112_3_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram376_run0 0 0 2 8 (-62544355963931) false).map Grid.toRows)
private def box12112_3_gram376_left : Option (Grid 12) := box12112_3_gram376_leftRows.map Grid.ofRows
private theorem box12112_3_gram376_left_eq : splitChild? row12112Orientation.signs box12112_3_gram376_run0 0 0 2 8 (-62544355963931) false = box12112_3_gram376_left := by decide +kernel

private def box12112_3_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram376_run0 0 0 2 8 (-62544355963931) true).map Grid.toRows)
private def box12112_3_gram376_right : Option (Grid 12) := box12112_3_gram376_rightRows.map Grid.ofRows
private theorem box12112_3_gram376_right_eq : splitChild? row12112Orientation.signs box12112_3_gram376_run0 0 0 2 8 (-62544355963931) true = box12112_3_gram376_right := by decide +kernel

private def box12112_3_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram376_left.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_3_gram377_run0 : Option (Grid 12) := box12112_3_gram377_run0Rows.map Grid.ofRows
private theorem box12112_3_gram377_run0_eq : (box12112_3_gram376_left.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_3_gram377_run0 := by decide +kernel

private theorem box12112_3_gram377_run : box12112_3_gram376_left.bind (run row12112Orientation.signs 2 0x72856582) = box12112_3_gram377_run0 :=
  box12112_3_gram377_run0_eq

private def box12112_3_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram377_run0 0 0 2 3 (48615378070552) false).map Grid.toRows)
private def box12112_3_gram377_left : Option (Grid 12) := box12112_3_gram377_leftRows.map Grid.ofRows
private theorem box12112_3_gram377_left_eq : splitChild? row12112Orientation.signs box12112_3_gram377_run0 0 0 2 3 (48615378070552) false = box12112_3_gram377_left := by decide +kernel

private def box12112_3_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram377_run0 0 0 2 3 (48615378070552) true).map Grid.toRows)
private def box12112_3_gram377_right : Option (Grid 12) := box12112_3_gram377_rightRows.map Grid.ofRows
private theorem box12112_3_gram377_right_eq : splitChild? row12112Orientation.signs box12112_3_gram377_run0 0 0 2 3 (48615378070552) true = box12112_3_gram377_right := by decide +kernel

private def box12112_3_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram377_left.bind (run row12112Orientation.signs 10 0x3276768576837283826372636382865286326532))).map Grid.toRows)
private def box12112_3_gram378_run0 : Option (Grid 12) := box12112_3_gram378_run0Rows.map Grid.ofRows
private theorem box12112_3_gram378_run0_eq : (box12112_3_gram377_left.bind (run row12112Orientation.signs 10 0x3276768576837283826372636382865286326532)) = box12112_3_gram378_run0 := by decide +kernel

private theorem box12112_3_gram378_run : box12112_3_gram377_left.bind (run row12112Orientation.signs 10 0x3276768576837283826372636382865286326532) = box12112_3_gram378_run0 :=
  box12112_3_gram378_run0_eq

def box12112_3_gram378 : Tree 12 := .close 10 0x3276768576837283826372636382865286326532
private theorem box12112_3_gram378_checked : box12112_3_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram378_run (by decide +kernel)

private def box12112_3_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram377_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130))).map Grid.toRows)
private def box12112_3_gram379_run0 : Option (Grid 12) := box12112_3_gram379_run0Rows.map Grid.ofRows
private theorem box12112_3_gram379_run0_eq : (box12112_3_gram377_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130)) = box12112_3_gram379_run0 := by decide +kernel

private theorem box12112_3_gram379_run : box12112_3_gram377_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130) = box12112_3_gram379_run0 :=
  box12112_3_gram379_run0_eq

private def box12112_3_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram379_run0 0 0 3 6 (83357684625590) false).map Grid.toRows)
private def box12112_3_gram379_left : Option (Grid 12) := box12112_3_gram379_leftRows.map Grid.ofRows
private theorem box12112_3_gram379_left_eq : splitChild? row12112Orientation.signs box12112_3_gram379_run0 0 0 3 6 (83357684625590) false = box12112_3_gram379_left := by decide +kernel

private def box12112_3_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram379_run0 0 0 3 6 (83357684625590) true).map Grid.toRows)
private def box12112_3_gram379_right : Option (Grid 12) := box12112_3_gram379_rightRows.map Grid.ofRows
private theorem box12112_3_gram379_right_eq : splitChild? row12112Orientation.signs box12112_3_gram379_run0 0 0 3 6 (83357684625590) true = box12112_3_gram379_right := by decide +kernel

private def box12112_3_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram379_left.bind (run row12112Orientation.signs 4 0x7563726386526532))).map Grid.toRows)
private def box12112_3_gram380_run0 : Option (Grid 12) := box12112_3_gram380_run0Rows.map Grid.ofRows
private theorem box12112_3_gram380_run0_eq : (box12112_3_gram379_left.bind (run row12112Orientation.signs 4 0x7563726386526532)) = box12112_3_gram380_run0 := by decide +kernel

private theorem box12112_3_gram380_run : box12112_3_gram379_left.bind (run row12112Orientation.signs 4 0x7563726386526532) = box12112_3_gram380_run0 :=
  box12112_3_gram380_run0_eq

private def box12112_3_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram380_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram380_left : Option (Grid 12) := box12112_3_gram380_leftRows.map Grid.ofRows
private theorem box12112_3_gram380_left_eq : splitChild? row12112Orientation.signs box12112_3_gram380_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram380_left := by decide +kernel

private def box12112_3_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram380_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram380_right : Option (Grid 12) := box12112_3_gram380_rightRows.map Grid.ofRows
private theorem box12112_3_gram380_right_eq : splitChild? row12112Orientation.signs box12112_3_gram380_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram380_right := by decide +kernel

private def box12112_3_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram380_left.bind (run row12112Orientation.signs 12 0xb387b873b832b263b372b26372839172b1207285b0636082))).map Grid.toRows)
private def box12112_3_gram381_run0 : Option (Grid 12) := box12112_3_gram381_run0Rows.map Grid.ofRows
private theorem box12112_3_gram381_run0_eq : (box12112_3_gram380_left.bind (run row12112Orientation.signs 12 0xb387b873b832b263b372b26372839172b1207285b0636082)) = box12112_3_gram381_run0 := by decide +kernel

private theorem box12112_3_gram381_run : box12112_3_gram380_left.bind (run row12112Orientation.signs 12 0xb387b873b832b263b372b26372839172b1207285b0636082) = box12112_3_gram381_run0 :=
  box12112_3_gram381_run0_eq

private def box12112_3_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram381_run0 0 0 2 3 (65314622288604) false).map Grid.toRows)
private def box12112_3_gram381_left : Option (Grid 12) := box12112_3_gram381_leftRows.map Grid.ofRows
private theorem box12112_3_gram381_left_eq : splitChild? row12112Orientation.signs box12112_3_gram381_run0 0 0 2 3 (65314622288604) false = box12112_3_gram381_left := by decide +kernel

private def box12112_3_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram381_run0 0 0 2 3 (65314622288604) true).map Grid.toRows)
private def box12112_3_gram381_right : Option (Grid 12) := box12112_3_gram381_rightRows.map Grid.ofRows
private theorem box12112_3_gram381_right_eq : splitChild? row12112Orientation.signs box12112_3_gram381_run0 0 0 2 3 (65314622288604) true = box12112_3_gram381_right := by decide +kernel

private def box12112_3_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram381_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_3_gram382_run0 : Option (Grid 12) := box12112_3_gram382_run0Rows.map Grid.ofRows
private theorem box12112_3_gram382_run0_eq : (box12112_3_gram381_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_3_gram382_run0 := by decide +kernel

private theorem box12112_3_gram382_run : box12112_3_gram381_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_3_gram382_run0 :=
  box12112_3_gram382_run0_eq

def box12112_3_gram382 : Tree 12 := .close 1 0x8632
private theorem box12112_3_gram382_checked : box12112_3_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram382_run (by decide +kernel)

private def box12112_3_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram381_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_3_gram383_run0 : Option (Grid 12) := box12112_3_gram383_run0Rows.map Grid.ofRows
private theorem box12112_3_gram383_run0_eq : (box12112_3_gram381_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130)) = box12112_3_gram383_run0 := by decide +kernel

private theorem box12112_3_gram383_run : box12112_3_gram381_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130) = box12112_3_gram383_run0 :=
  box12112_3_gram383_run0_eq

def box12112_3_gram383 : Tree 12 := .close 13 0xb1a5a194b5635382518291626532b13281326132513292712130
private theorem box12112_3_gram383_checked : box12112_3_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram381_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram383_run (by decide +kernel)

def box12112_3_gram381 : Tree 12 := .split 12 0xb387b873b832b263b372b26372839172b1207285b0636082 2 3 (65314622288604) box12112_3_gram382 box12112_3_gram383
private theorem box12112_3_gram381_checked : box12112_3_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram381_run box12112_3_gram381_left_eq box12112_3_gram381_right_eq box12112_3_gram382_checked box12112_3_gram383_checked

private def box12112_3_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram380_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_3_gram384_run0 : Option (Grid 12) := box12112_3_gram384_run0Rows.map Grid.ofRows
private theorem box12112_3_gram384_run0_eq : (box12112_3_gram380_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_3_gram384_run0 := by decide +kernel

private theorem box12112_3_gram384_run : box12112_3_gram380_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_3_gram384_run0 :=
  box12112_3_gram384_run0_eq

def box12112_3_gram384 : Tree 12 := .close 2 0x86328620
private theorem box12112_3_gram384_checked : box12112_3_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram380_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram384_run (by decide +kernel)

def box12112_3_gram380 : Tree 12 := .split 4 0x7563726386526532 2 8 (-86208089128673) box12112_3_gram381 box12112_3_gram384
private theorem box12112_3_gram380_checked : box12112_3_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram380_run box12112_3_gram380_left_eq box12112_3_gram380_right_eq box12112_3_gram381_checked box12112_3_gram384_checked

private def box12112_3_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram379_right.bind (run row12112Orientation.signs 10 0x1085813282318130816280628652863261326032))).map Grid.toRows)
private def box12112_3_gram385_run0 : Option (Grid 12) := box12112_3_gram385_run0Rows.map Grid.ofRows
private theorem box12112_3_gram385_run0_eq : (box12112_3_gram379_right.bind (run row12112Orientation.signs 10 0x1085813282318130816280628652863261326032)) = box12112_3_gram385_run0 := by decide +kernel

private theorem box12112_3_gram385_run : box12112_3_gram379_right.bind (run row12112Orientation.signs 10 0x1085813282318130816280628652863261326032) = box12112_3_gram385_run0 :=
  box12112_3_gram385_run0_eq

def box12112_3_gram385 : Tree 12 := .close 10 0x1085813282318130816280628652863261326032
private theorem box12112_3_gram385_checked : box12112_3_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram385_run (by decide +kernel)

def box12112_3_gram379 : Tree 12 := .split 6 0x513251205063653260322130 3 6 (83357684625590) box12112_3_gram380 box12112_3_gram385
private theorem box12112_3_gram379_checked : box12112_3_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram379_run box12112_3_gram379_left_eq box12112_3_gram379_right_eq box12112_3_gram380_checked box12112_3_gram385_checked

def box12112_3_gram377 : Tree 12 := .split 2 0x72856582 2 3 (48615378070552) box12112_3_gram378 box12112_3_gram379
private theorem box12112_3_gram377_checked : box12112_3_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram377_run box12112_3_gram377_left_eq box12112_3_gram377_right_eq box12112_3_gram378_checked box12112_3_gram379_checked

private def box12112_3_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram376_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_3_gram386_run0 : Option (Grid 12) := box12112_3_gram386_run0Rows.map Grid.ofRows
private theorem box12112_3_gram386_run0_eq : (box12112_3_gram376_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_3_gram386_run0 := by decide +kernel

private theorem box12112_3_gram386_run : box12112_3_gram376_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_3_gram386_run0 :=
  box12112_3_gram386_run0_eq

private def box12112_3_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram386_run0 0 0 2 3 (48615378070552) false).map Grid.toRows)
private def box12112_3_gram386_left : Option (Grid 12) := box12112_3_gram386_leftRows.map Grid.ofRows
private theorem box12112_3_gram386_left_eq : splitChild? row12112Orientation.signs box12112_3_gram386_run0 0 0 2 3 (48615378070552) false = box12112_3_gram386_left := by decide +kernel

private def box12112_3_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram386_run0 0 0 2 3 (48615378070552) true).map Grid.toRows)
private def box12112_3_gram386_right : Option (Grid 12) := box12112_3_gram386_rightRows.map Grid.ofRows
private theorem box12112_3_gram386_right_eq : splitChild? row12112Orientation.signs box12112_3_gram386_run0 0 0 2 3 (48615378070552) true = box12112_3_gram386_right := by decide +kernel

private def box12112_3_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram386_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_3_gram387_run0 : Option (Grid 12) := box12112_3_gram387_run0Rows.map Grid.ofRows
private theorem box12112_3_gram387_run0_eq : (box12112_3_gram386_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_3_gram387_run0 := by decide +kernel

private theorem box12112_3_gram387_run : box12112_3_gram386_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_3_gram387_run0 :=
  box12112_3_gram387_run0_eq

def box12112_3_gram387 : Tree 12 := .close 2 0x63526532
private theorem box12112_3_gram387_checked : box12112_3_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram387_run (by decide +kernel)

private def box12112_3_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram386_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_3_gram388_run0 : Option (Grid 12) := box12112_3_gram388_run0Rows.map Grid.ofRows
private theorem box12112_3_gram388_run0_eq : (box12112_3_gram386_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_3_gram388_run0 := by decide +kernel

private theorem box12112_3_gram388_run : box12112_3_gram386_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_3_gram388_run0 :=
  box12112_3_gram388_run0_eq

def box12112_3_gram388 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_3_gram388_checked : box12112_3_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram388_run (by decide +kernel)

def box12112_3_gram386 : Tree 12 := .split 1 0x6582 2 3 (48615378070552) box12112_3_gram387 box12112_3_gram388
private theorem box12112_3_gram386_checked : box12112_3_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram376_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram386_run box12112_3_gram386_left_eq box12112_3_gram386_right_eq box12112_3_gram387_checked box12112_3_gram388_checked

def box12112_3_gram376 : Tree 12 := .split 2 0x61308673 2 8 (-62544355963931) box12112_3_gram377 box12112_3_gram386
private theorem box12112_3_gram376_checked : box12112_3_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram376_run box12112_3_gram376_left_eq box12112_3_gram376_right_eq box12112_3_gram377_checked box12112_3_gram386_checked

def box12112_3_gram360 : Tree 12 := .split 0 0x0 3 6 (59123870560233) box12112_3_gram361 box12112_3_gram376
private theorem box12112_3_gram360_checked : box12112_3_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram359_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram360_run box12112_3_gram360_left_eq box12112_3_gram360_right_eq box12112_3_gram361_checked box12112_3_gram376_checked

private def box12112_3_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram359_right.bind (run row12112Orientation.signs 18 0x213042103210213032108652653221303210213032102130321021303210425372302130))).map Grid.toRows)
private def box12112_3_gram389_run0 : Option (Grid 12) := box12112_3_gram389_run0Rows.map Grid.ofRows
private theorem box12112_3_gram389_run0_eq : (box12112_3_gram359_right.bind (run row12112Orientation.signs 18 0x213042103210213032108652653221303210213032102130321021303210425372302130)) = box12112_3_gram389_run0 := by decide +kernel

private theorem box12112_3_gram389_run : box12112_3_gram359_right.bind (run row12112Orientation.signs 18 0x213042103210213032108652653221303210213032102130321021303210425372302130) = box12112_3_gram389_run0 :=
  box12112_3_gram389_run0_eq

private def box12112_3_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram389_run0 0 0 3 6 (59123870560233) false).map Grid.toRows)
private def box12112_3_gram389_left : Option (Grid 12) := box12112_3_gram389_leftRows.map Grid.ofRows
private theorem box12112_3_gram389_left_eq : splitChild? row12112Orientation.signs box12112_3_gram389_run0 0 0 3 6 (59123870560233) false = box12112_3_gram389_left := by decide +kernel

private def box12112_3_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram389_run0 0 0 3 6 (59123870560233) true).map Grid.toRows)
private def box12112_3_gram389_right : Option (Grid 12) := box12112_3_gram389_rightRows.map Grid.ofRows
private theorem box12112_3_gram389_right_eq : splitChild? row12112Orientation.signs box12112_3_gram389_run0 0 0 3 6 (59123870560233) true = box12112_3_gram389_right := by decide +kernel

private def box12112_3_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram389_left.bind (run row12112Orientation.signs 4 0x5132512050626032))).map Grid.toRows)
private def box12112_3_gram390_run0 : Option (Grid 12) := box12112_3_gram390_run0Rows.map Grid.ofRows
private theorem box12112_3_gram390_run0_eq : (box12112_3_gram389_left.bind (run row12112Orientation.signs 4 0x5132512050626032)) = box12112_3_gram390_run0 := by decide +kernel

private theorem box12112_3_gram390_run : box12112_3_gram389_left.bind (run row12112Orientation.signs 4 0x5132512050626032) = box12112_3_gram390_run0 :=
  box12112_3_gram390_run0_eq

private def box12112_3_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram390_run0 0 0 2 8 (-62544355963931) false).map Grid.toRows)
private def box12112_3_gram390_left : Option (Grid 12) := box12112_3_gram390_leftRows.map Grid.ofRows
private theorem box12112_3_gram390_left_eq : splitChild? row12112Orientation.signs box12112_3_gram390_run0 0 0 2 8 (-62544355963931) false = box12112_3_gram390_left := by decide +kernel

private def box12112_3_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram390_run0 0 0 2 8 (-62544355963931) true).map Grid.toRows)
private def box12112_3_gram390_right : Option (Grid 12) := box12112_3_gram390_rightRows.map Grid.ofRows
private theorem box12112_3_gram390_right_eq : splitChild? row12112Orientation.signs box12112_3_gram390_run0 0 0 2 8 (-62544355963931) true = box12112_3_gram390_right := by decide +kernel

private def box12112_3_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram390_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_3_gram391_run0 : Option (Grid 12) := box12112_3_gram391_run0Rows.map Grid.ofRows
private theorem box12112_3_gram391_run0_eq : (box12112_3_gram390_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_3_gram391_run0 := by decide +kernel

private theorem box12112_3_gram391_run : box12112_3_gram390_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_3_gram391_run0 :=
  box12112_3_gram391_run0_eq

private def box12112_3_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram391_run0 0 0 3 6 (34890056494875) false).map Grid.toRows)
private def box12112_3_gram391_left : Option (Grid 12) := box12112_3_gram391_leftRows.map Grid.ofRows
private theorem box12112_3_gram391_left_eq : splitChild? row12112Orientation.signs box12112_3_gram391_run0 0 0 3 6 (34890056494875) false = box12112_3_gram391_left := by decide +kernel

private def box12112_3_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram391_run0 0 0 3 6 (34890056494875) true).map Grid.toRows)
private def box12112_3_gram391_right : Option (Grid 12) := box12112_3_gram391_rightRows.map Grid.ofRows
private theorem box12112_3_gram391_right_eq : splitChild? row12112Orientation.signs box12112_3_gram391_run0 0 0 3 6 (34890056494875) true = box12112_3_gram391_right := by decide +kernel

private def box12112_3_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram391_left.bind (run row12112Orientation.signs 3 0xb263b1626130))).map Grid.toRows)
private def box12112_3_gram392_run0 : Option (Grid 12) := box12112_3_gram392_run0Rows.map Grid.ofRows
private theorem box12112_3_gram392_run0_eq : (box12112_3_gram391_left.bind (run row12112Orientation.signs 3 0xb263b1626130)) = box12112_3_gram392_run0 := by decide +kernel

private theorem box12112_3_gram392_run : box12112_3_gram391_left.bind (run row12112Orientation.signs 3 0xb263b1626130) = box12112_3_gram392_run0 :=
  box12112_3_gram392_run0_eq

private def box12112_3_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram392_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram392_left : Option (Grid 12) := box12112_3_gram392_leftRows.map Grid.ofRows
private theorem box12112_3_gram392_left_eq : splitChild? row12112Orientation.signs box12112_3_gram392_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram392_left := by decide +kernel

private def box12112_3_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram392_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram392_right : Option (Grid 12) := box12112_3_gram392_rightRows.map Grid.ofRows
private theorem box12112_3_gram392_right_eq : splitChild? row12112Orientation.signs box12112_3_gram392_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram392_right := by decide +kernel

private def box12112_3_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram392_left.bind (run row12112Orientation.signs 4 0x7683927172838132))).map Grid.toRows)
private def box12112_3_gram393_run0 : Option (Grid 12) := box12112_3_gram393_run0Rows.map Grid.ofRows
private theorem box12112_3_gram393_run0_eq : (box12112_3_gram392_left.bind (run row12112Orientation.signs 4 0x7683927172838132)) = box12112_3_gram393_run0 := by decide +kernel

private theorem box12112_3_gram393_run : box12112_3_gram392_left.bind (run row12112Orientation.signs 4 0x7683927172838132) = box12112_3_gram393_run0 :=
  box12112_3_gram393_run0_eq

private def box12112_3_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram393_run0 0 0 3 6 (22773149462196) false).map Grid.toRows)
private def box12112_3_gram393_left : Option (Grid 12) := box12112_3_gram393_leftRows.map Grid.ofRows
private theorem box12112_3_gram393_left_eq : splitChild? row12112Orientation.signs box12112_3_gram393_run0 0 0 3 6 (22773149462196) false = box12112_3_gram393_left := by decide +kernel

private def box12112_3_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram393_run0 0 0 3 6 (22773149462196) true).map Grid.toRows)
private def box12112_3_gram393_right : Option (Grid 12) := box12112_3_gram393_rightRows.map Grid.ofRows
private theorem box12112_3_gram393_right_eq : splitChild? row12112Orientation.signs box12112_3_gram393_run0 0 0 3 6 (22773149462196) true = box12112_3_gram393_right := by decide +kernel

private def box12112_3_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram393_left.bind (run row12112Orientation.signs 32 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b263726390638063b37293629271907186907683b263806371328690b37676837283726380638690768380639071869090637063907176839183706393629062653261326032))).map Grid.toRows)
private def box12112_3_gram394_run0 : Option (Grid 12) := box12112_3_gram394_run0Rows.map Grid.ofRows
private theorem box12112_3_gram394_run0_eq : (box12112_3_gram393_left.bind (run row12112Orientation.signs 32 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b263726390638063b37293629271907186907683b263806371328690b37676837283726380638690768380639071869090637063907176839183706393629062653261326032)) = box12112_3_gram394_run0 := by decide +kernel

private def box12112_3_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram394_run0.bind (run row12112Orientation.signs 32 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b26372639063))).map Grid.toRows)
private def box12112_3_gram394_run32 : Option (Grid 12) := box12112_3_gram394_run32Rows.map Grid.ofRows
private theorem box12112_3_gram394_run32_eq : (box12112_3_gram394_run0.bind (run row12112Orientation.signs 32 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b26372639063)) = box12112_3_gram394_run32 := by decide +kernel

private def box12112_3_gram394_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram394_run32.bind (run row12112Orientation.signs 30 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182))).map Grid.toRows)
private def box12112_3_gram394_run64 : Option (Grid 12) := box12112_3_gram394_run64Rows.map Grid.ofRows
private theorem box12112_3_gram394_run64_eq : (box12112_3_gram394_run32.bind (run row12112Orientation.signs 30 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182)) = box12112_3_gram394_run64 := by decide +kernel

private theorem box12112_3_gram394_run : box12112_3_gram393_left.bind (run row12112Orientation.signs 94 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b263726390638063b37293629271907186907683b263806371328690b37676837283726380638690768380639071869090637063907176839183706393629062653261326032) = box12112_3_gram394_run64 :=
  run_from_eq row12112Orientation.signs 32 62 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b263726390638063b37293629271907186907683b263806371328690b37676837283726380638690768380639071869090637063907176839183706393629062653261326032 box12112_3_gram394_run0_eq (run_from_eq row12112Orientation.signs 32 30 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b26372639063 box12112_3_gram394_run32_eq (box12112_3_gram394_run64_eq))

def box12112_3_gram394 : Tree 12 := .close 94 0xb142b432b132b3214321b38742a5b1a5b873b863b563b26365825182a2b143915461b3218690b387b1a5a1946194b873b863b563b263816365825182b172936291629271907186906480b387538661947183b873b863b26381638063706386906480b387619476b3b873b86380636582b37286906480b263726390638063b37293629271907186907683b263806371328690b37676837283726380638690768380639071869090637063907176839183706393629062653261326032
private theorem box12112_3_gram394_checked : box12112_3_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram394_run (by decide +kernel)

private def box12112_3_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram393_right.bind (run row12112Orientation.signs 32 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690b2638063b3729362927190718690b2638063b372713286907283b263726380638690b376768380639071869070639071a1947683918370639362906261326032))).map Grid.toRows)
private def box12112_3_gram395_run0 : Option (Grid 12) := box12112_3_gram395_run0Rows.map Grid.ofRows
private theorem box12112_3_gram395_run0_eq : (box12112_3_gram393_right.bind (run row12112Orientation.signs 32 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690b2638063b3729362927190718690b2638063b372713286907283b263726380638690b376768380639071869070639071a1947683918370639362906261326032)) = box12112_3_gram395_run0 := by decide +kernel

private def box12112_3_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram395_run0.bind (run row12112Orientation.signs 32 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690))).map Grid.toRows)
private def box12112_3_gram395_run32 : Option (Grid 12) := box12112_3_gram395_run32Rows.map Grid.ofRows
private theorem box12112_3_gram395_run32_eq : (box12112_3_gram395_run0.bind (run row12112Orientation.signs 32 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690)) = box12112_3_gram395_run32 := by decide +kernel

private def box12112_3_gram395_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram395_run32.bind (run row12112Orientation.signs 6 0x21b7b1a551a4a1949162a152))).map Grid.toRows)
private def box12112_3_gram395_run64 : Option (Grid 12) := box12112_3_gram395_run64Rows.map Grid.ofRows
private theorem box12112_3_gram395_run64_eq : (box12112_3_gram395_run32.bind (run row12112Orientation.signs 6 0x21b7b1a551a4a1949162a152)) = box12112_3_gram395_run64 := by decide +kernel

private theorem box12112_3_gram395_run : box12112_3_gram393_right.bind (run row12112Orientation.signs 70 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690b2638063b3729362927190718690b2638063b372713286907283b263726380638690b376768380639071869070639071a1947683918370639362906261326032) = box12112_3_gram395_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690b2638063b3729362927190718690b2638063b372713286907283b263726380638690b376768380639071869070639071a1947683918370639362906261326032 box12112_3_gram395_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690 box12112_3_gram395_run32_eq (box12112_3_gram395_run64_eq))

def box12112_3_gram395 : Tree 12 := .close 70 0x21b7b1a551a4a1949162a1527132a2b15461b1a56194b563b26372636532b13251326480b38753867683b873b863b2638063653240318690b3875386b873b86380639082b372653243918690b2638063b3729362927190718690b2638063b372713286907283b263726380638690b376768380639071869070639071a1947683918370639362906261326032
private theorem box12112_3_gram395_checked : box12112_3_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram395_run (by decide +kernel)

def box12112_3_gram393 : Tree 12 := .split 4 0x7683927172838132 3 6 (22773149462196) box12112_3_gram394 box12112_3_gram395
private theorem box12112_3_gram393_checked : box12112_3_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram393_run box12112_3_gram393_left_eq box12112_3_gram393_right_eq box12112_3_gram394_checked box12112_3_gram395_checked

private def box12112_3_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram392_right.bind (run row12112Orientation.signs 26 0xb273b263b321b387b1a5a194b873b563b26391826532b132b38753869286b873b863b263b3728632653272835382518286528132))).map Grid.toRows)
private def box12112_3_gram396_run0 : Option (Grid 12) := box12112_3_gram396_run0Rows.map Grid.ofRows
private theorem box12112_3_gram396_run0_eq : (box12112_3_gram392_right.bind (run row12112Orientation.signs 26 0xb273b263b321b387b1a5a194b873b563b26391826532b132b38753869286b873b863b263b3728632653272835382518286528132)) = box12112_3_gram396_run0 := by decide +kernel

private theorem box12112_3_gram396_run : box12112_3_gram392_right.bind (run row12112Orientation.signs 26 0xb273b263b321b387b1a5a194b873b563b26391826532b132b38753869286b873b863b263b3728632653272835382518286528132) = box12112_3_gram396_run0 :=
  box12112_3_gram396_run0_eq

def box12112_3_gram396 : Tree 12 := .close 26 0xb273b263b321b387b1a5a194b873b563b26391826532b132b38753869286b873b863b263b3728632653272835382518286528132
private theorem box12112_3_gram396_checked : box12112_3_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram396_run (by decide +kernel)

def box12112_3_gram392 : Tree 12 := .split 3 0xb263b1626130 2 8 (-86208089128673) box12112_3_gram393 box12112_3_gram396
private theorem box12112_3_gram392_checked : box12112_3_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram391_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram392_run box12112_3_gram392_left_eq box12112_3_gram392_right_eq box12112_3_gram393_checked box12112_3_gram396_checked

private def box12112_3_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram391_right.bind (run row12112Orientation.signs 12 0x8690907170639162768391639362b1629062613260326130))).map Grid.toRows)
private def box12112_3_gram397_run0 : Option (Grid 12) := box12112_3_gram397_run0Rows.map Grid.ofRows
private theorem box12112_3_gram397_run0_eq : (box12112_3_gram391_right.bind (run row12112Orientation.signs 12 0x8690907170639162768391639362b1629062613260326130)) = box12112_3_gram397_run0 := by decide +kernel

private theorem box12112_3_gram397_run : box12112_3_gram391_right.bind (run row12112Orientation.signs 12 0x8690907170639162768391639362b1629062613260326130) = box12112_3_gram397_run0 :=
  box12112_3_gram397_run0_eq

private def box12112_3_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram397_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram397_left : Option (Grid 12) := box12112_3_gram397_leftRows.map Grid.ofRows
private theorem box12112_3_gram397_left_eq : splitChild? row12112Orientation.signs box12112_3_gram397_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram397_left := by decide +kernel

private def box12112_3_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram397_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram397_right : Option (Grid 12) := box12112_3_gram397_rightRows.map Grid.ofRows
private theorem box12112_3_gram397_right_eq : splitChild? row12112Orientation.signs box12112_3_gram397_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram397_right := by decide +kernel

private def box12112_3_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram397_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_3_gram398_run0 : Option (Grid 12) := box12112_3_gram398_run0Rows.map Grid.ofRows
private theorem box12112_3_gram398_run0_eq : (box12112_3_gram397_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_3_gram398_run0 := by decide +kernel

private theorem box12112_3_gram398_run : box12112_3_gram397_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_3_gram398_run0 :=
  box12112_3_gram398_run0_eq

private def box12112_3_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram398_run0 0 0 3 6 (47006963527554) false).map Grid.toRows)
private def box12112_3_gram398_left : Option (Grid 12) := box12112_3_gram398_leftRows.map Grid.ofRows
private theorem box12112_3_gram398_left_eq : splitChild? row12112Orientation.signs box12112_3_gram398_run0 0 0 3 6 (47006963527554) false = box12112_3_gram398_left := by decide +kernel

private def box12112_3_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram398_run0 0 0 3 6 (47006963527554) true).map Grid.toRows)
private def box12112_3_gram398_right : Option (Grid 12) := box12112_3_gram398_rightRows.map Grid.ofRows
private theorem box12112_3_gram398_right_eq : splitChild? row12112Orientation.signs box12112_3_gram398_run0 0 0 3 6 (47006963527554) true = box12112_3_gram398_right := by decide +kernel

private def box12112_3_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram398_left.bind (run row12112Orientation.signs 32 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690648061947283b26372638063439186906480b3767683806393629271907140318690726380637063439190718690768380637063936291629062653261326032))).map Grid.toRows)
private def box12112_3_gram399_run0 : Option (Grid 12) := box12112_3_gram399_run0Rows.map Grid.ofRows
private theorem box12112_3_gram399_run0_eq : (box12112_3_gram398_left.bind (run row12112Orientation.signs 32 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690648061947283b26372638063439186906480b3767683806393629271907140318690726380637063439190718690768380637063936291629062653261326032)) = box12112_3_gram399_run0 := by decide +kernel

private def box12112_3_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram399_run0.bind (run row12112Orientation.signs 32 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690))).map Grid.toRows)
private def box12112_3_gram399_run32 : Option (Grid 12) := box12112_3_gram399_run32Rows.map Grid.ofRows
private theorem box12112_3_gram399_run32_eq : (box12112_3_gram399_run0.bind (run row12112Orientation.signs 32 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690)) = box12112_3_gram399_run32 := by decide +kernel

private def box12112_3_gram399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram399_run32.bind (run row12112Orientation.signs 16 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5))).map Grid.toRows)
private def box12112_3_gram399_run64 : Option (Grid 12) := box12112_3_gram399_run64Rows.map Grid.ofRows
private theorem box12112_3_gram399_run64_eq : (box12112_3_gram399_run32.bind (run row12112Orientation.signs 16 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5)) = box12112_3_gram399_run64 := by decide +kernel

private theorem box12112_3_gram399_run : box12112_3_gram398_left.bind (run row12112Orientation.signs 80 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690648061947283b26372638063439186906480b3767683806393629271907140318690726380637063439190718690768380637063936291629062653261326032) = box12112_3_gram399_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690648061947283b26372638063439186906480b3767683806393629271907140318690726380637063439190718690768380637063936291629062653261326032 box12112_3_gram399_run0_eq (run_from_eq row12112Orientation.signs 32 16 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690 box12112_3_gram399_run32_eq (box12112_3_gram399_run64_eq))

def box12112_3_gram399 : Tree 12 := .close 80 0xa1545463a1b2b1a2a15265325132a2b1a2514321421051ba5496538642a5b1a5b563b2639582b372b172a152a2b19271546140318690b1a5a1946194b563b2638063b372b172916243919071869064806194b2638063b3729162713240318690648061947283b26372638063439186906480b3767683806393629271907140318690726380637063439190718690768380637063936291629062653261326032
private theorem box12112_3_gram399_checked : box12112_3_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram399_run (by decide +kernel)

private def box12112_3_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram398_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132))).map Grid.toRows)
private def box12112_3_gram400_run0 : Option (Grid 12) := box12112_3_gram400_run0Rows.map Grid.ofRows
private theorem box12112_3_gram400_run0_eq : (box12112_3_gram398_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132)) = box12112_3_gram400_run0 := by decide +kernel

private theorem box12112_3_gram400_run : box12112_3_gram398_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132) = box12112_3_gram400_run0 :=
  box12112_3_gram400_run0_eq

def box12112_3_gram400 : Tree 12 := .close 11 0x61946430403143214253439154619362916265326132
private theorem box12112_3_gram400_checked : box12112_3_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram400_run (by decide +kernel)

def box12112_3_gram398 : Tree 12 := .split 2 0x92717283 3 6 (47006963527554) box12112_3_gram399 box12112_3_gram400
private theorem box12112_3_gram398_checked : box12112_3_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram398_run box12112_3_gram398_left_eq box12112_3_gram398_right_eq box12112_3_gram399_checked box12112_3_gram400_checked

private def box12112_3_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram397_right.bind (run row12112Orientation.signs 18 0x615464835483845365324391438184615461648093865386658263826182518286328132))).map Grid.toRows)
private def box12112_3_gram401_run0 : Option (Grid 12) := box12112_3_gram401_run0Rows.map Grid.ofRows
private theorem box12112_3_gram401_run0_eq : (box12112_3_gram397_right.bind (run row12112Orientation.signs 18 0x615464835483845365324391438184615461648093865386658263826182518286328132)) = box12112_3_gram401_run0 := by decide +kernel

private theorem box12112_3_gram401_run : box12112_3_gram397_right.bind (run row12112Orientation.signs 18 0x615464835483845365324391438184615461648093865386658263826182518286328132) = box12112_3_gram401_run0 :=
  box12112_3_gram401_run0_eq

def box12112_3_gram401 : Tree 12 := .close 18 0x615464835483845365324391438184615461648093865386658263826182518286328132
private theorem box12112_3_gram401_checked : box12112_3_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram397_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram401_run (by decide +kernel)

def box12112_3_gram397 : Tree 12 := .split 12 0x8690907170639162768391639362b1629062613260326130 2 8 (-86208089128673) box12112_3_gram398 box12112_3_gram401
private theorem box12112_3_gram397_checked : box12112_3_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram391_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram397_run box12112_3_gram397_left_eq box12112_3_gram397_right_eq box12112_3_gram398_checked box12112_3_gram401_checked

def box12112_3_gram391 : Tree 12 := .split 2 0x92717283 3 6 (34890056494875) box12112_3_gram392 box12112_3_gram397
private theorem box12112_3_gram391_checked : box12112_3_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram390_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram391_run box12112_3_gram391_left_eq box12112_3_gram391_right_eq box12112_3_gram392_checked box12112_3_gram397_checked

private def box12112_3_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram390_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_3_gram402_run0 : Option (Grid 12) := box12112_3_gram402_run0Rows.map Grid.ofRows
private theorem box12112_3_gram402_run0_eq : (box12112_3_gram390_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_3_gram402_run0 := by decide +kernel

private theorem box12112_3_gram402_run : box12112_3_gram390_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_3_gram402_run0 :=
  box12112_3_gram402_run0_eq

def box12112_3_gram402 : Tree 12 := .close 2 0x86528632
private theorem box12112_3_gram402_checked : box12112_3_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram402_run (by decide +kernel)

def box12112_3_gram390 : Tree 12 := .split 4 0x5132512050626032 2 8 (-62544355963931) box12112_3_gram391 box12112_3_gram402
private theorem box12112_3_gram390_checked : box12112_3_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram389_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram390_run box12112_3_gram390_left_eq box12112_3_gram390_right_eq box12112_3_gram391_checked box12112_3_gram402_checked

private def box12112_3_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram389_right.bind (run row12112Orientation.signs 15 0xb1a4a1949162917090219062927182657263706386526532613260326130))).map Grid.toRows)
private def box12112_3_gram403_run0 : Option (Grid 12) := box12112_3_gram403_run0Rows.map Grid.ofRows
private theorem box12112_3_gram403_run0_eq : (box12112_3_gram389_right.bind (run row12112Orientation.signs 15 0xb1a4a1949162917090219062927182657263706386526532613260326130)) = box12112_3_gram403_run0 := by decide +kernel

private theorem box12112_3_gram403_run : box12112_3_gram389_right.bind (run row12112Orientation.signs 15 0xb1a4a1949162917090219062927182657263706386526532613260326130) = box12112_3_gram403_run0 :=
  box12112_3_gram403_run0_eq

private def box12112_3_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram403_run0 0 0 2 8 (-73422034935197) false).map Grid.toRows)
private def box12112_3_gram403_left : Option (Grid 12) := box12112_3_gram403_leftRows.map Grid.ofRows
private theorem box12112_3_gram403_left_eq : splitChild? row12112Orientation.signs box12112_3_gram403_run0 0 0 2 8 (-73422034935197) false = box12112_3_gram403_left := by decide +kernel

private def box12112_3_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram403_run0 0 0 2 8 (-73422034935197) true).map Grid.toRows)
private def box12112_3_gram403_right : Option (Grid 12) := box12112_3_gram403_rightRows.map Grid.ofRows
private theorem box12112_3_gram403_right_eq : splitChild? row12112Orientation.signs box12112_3_gram403_run0 0 0 2 8 (-73422034935197) true = box12112_3_gram403_right := by decide +kernel

private def box12112_3_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram403_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_3_gram404_run0 : Option (Grid 12) := box12112_3_gram404_run0Rows.map Grid.ofRows
private theorem box12112_3_gram404_run0_eq : (box12112_3_gram403_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_3_gram404_run0 := by decide +kernel

private theorem box12112_3_gram404_run : box12112_3_gram403_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_3_gram404_run0 :=
  box12112_3_gram404_run0_eq

private def box12112_3_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram404_run0 0 0 3 6 (83357684625590) false).map Grid.toRows)
private def box12112_3_gram404_left : Option (Grid 12) := box12112_3_gram404_leftRows.map Grid.ofRows
private theorem box12112_3_gram404_left_eq : splitChild? row12112Orientation.signs box12112_3_gram404_run0 0 0 3 6 (83357684625590) false = box12112_3_gram404_left := by decide +kernel

private def box12112_3_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram404_run0 0 0 3 6 (83357684625590) true).map Grid.toRows)
private def box12112_3_gram404_right : Option (Grid 12) := box12112_3_gram404_rightRows.map Grid.ofRows
private theorem box12112_3_gram404_right_eq : splitChild? row12112Orientation.signs box12112_3_gram404_run0 0 0 3 6 (83357684625590) true = box12112_3_gram404_right := by decide +kernel

private def box12112_3_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram404_left.bind (run row12112Orientation.signs 31 0xb172b142b432b26172614261762164214321423043104296409661946430907140314321b172b1324391b1607683b2637263b06370639362916261326032))).map Grid.toRows)
private def box12112_3_gram405_run0 : Option (Grid 12) := box12112_3_gram405_run0Rows.map Grid.ofRows
private theorem box12112_3_gram405_run0_eq : (box12112_3_gram404_left.bind (run row12112Orientation.signs 31 0xb172b142b432b26172614261762164214321423043104296409661946430907140314321b172b1324391b1607683b2637263b06370639362916261326032)) = box12112_3_gram405_run0 := by decide +kernel

private theorem box12112_3_gram405_run : box12112_3_gram404_left.bind (run row12112Orientation.signs 31 0xb172b142b432b26172614261762164214321423043104296409661946430907140314321b172b1324391b1607683b2637263b06370639362916261326032) = box12112_3_gram405_run0 :=
  box12112_3_gram405_run0_eq

def box12112_3_gram405 : Tree 12 := .close 31 0xb172b142b432b26172614261762164214321423043104296409661946430907140314321b172b1324391b1607683b2637263b06370639362916261326032
private theorem box12112_3_gram405_checked : box12112_3_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram405_run (by decide +kernel)

private def box12112_3_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram404_right.bind (run row12112Orientation.signs 32 0xb241b42142304263b172b4326432432142304296b263b372432164304210b263403143217280726370634391b120728576837563b06393629162653261326032))).map Grid.toRows)
private def box12112_3_gram406_run0 : Option (Grid 12) := box12112_3_gram406_run0Rows.map Grid.ofRows
private theorem box12112_3_gram406_run0_eq : (box12112_3_gram404_right.bind (run row12112Orientation.signs 32 0xb241b42142304263b172b4326432432142304296b263b372432164304210b263403143217280726370634391b120728576837563b06393629162653261326032)) = box12112_3_gram406_run0 := by decide +kernel

private theorem box12112_3_gram406_run : box12112_3_gram404_right.bind (run row12112Orientation.signs 32 0xb241b42142304263b172b4326432432142304296b263b372432164304210b263403143217280726370634391b120728576837563b06393629162653261326032) = box12112_3_gram406_run0 :=
  box12112_3_gram406_run0_eq

def box12112_3_gram406 : Tree 12 := .close 32 0xb241b42142304263b172b4326432432142304296b263b372432164304210b263403143217280726370634391b120728576837563b06393629162653261326032
private theorem box12112_3_gram406_checked : box12112_3_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram404_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram406_run (by decide +kernel)

def box12112_3_gram404 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (83357684625590) box12112_3_gram405 box12112_3_gram406
private theorem box12112_3_gram404_checked : box12112_3_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram404_run box12112_3_gram404_left_eq box12112_3_gram404_right_eq box12112_3_gram405_checked box12112_3_gram406_checked

private def box12112_3_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram403_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_3_gram407_run0 : Option (Grid 12) := box12112_3_gram407_run0Rows.map Grid.ofRows
private theorem box12112_3_gram407_run0_eq : (box12112_3_gram403_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_3_gram407_run0 := by decide +kernel

private theorem box12112_3_gram407_run : box12112_3_gram403_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_3_gram407_run0 :=
  box12112_3_gram407_run0_eq

def box12112_3_gram407 : Tree 12 := .close 2 0x86328620
private theorem box12112_3_gram407_checked : box12112_3_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram407_run (by decide +kernel)

def box12112_3_gram403 : Tree 12 := .split 15 0xb1a4a1949162917090219062927182657263706386526532613260326130 2 8 (-73422034935197) box12112_3_gram404 box12112_3_gram407
private theorem box12112_3_gram403_checked : box12112_3_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram389_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram403_run box12112_3_gram403_left_eq box12112_3_gram403_right_eq box12112_3_gram404_checked box12112_3_gram407_checked

def box12112_3_gram389 : Tree 12 := .split 18 0x213042103210213032108652653221303210213032102130321021303210425372302130 3 6 (59123870560233) box12112_3_gram390 box12112_3_gram403
private theorem box12112_3_gram389_checked : box12112_3_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram359_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram389_run box12112_3_gram389_left_eq box12112_3_gram389_right_eq box12112_3_gram390_checked box12112_3_gram403_checked

def box12112_3_gram359 : Tree 12 := .split 0 0x0 2 3 (82013866506657) box12112_3_gram360 box12112_3_gram389
theorem box12112_3_gram359_checked : box12112_3_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram359_run box12112_3_gram359_left_eq box12112_3_gram359_right_eq box12112_3_gram360_checked box12112_3_gram389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
