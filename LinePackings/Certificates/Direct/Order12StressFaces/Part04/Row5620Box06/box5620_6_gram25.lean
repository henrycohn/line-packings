module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

/-! # Gram checks for row 5620 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram3_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_6_gram25_run0 : Option (Grid 12) := box5620_6_gram25_run0Rows.map Grid.ofRows
private theorem box5620_6_gram25_run0_eq : (box5620_6_gram3_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_6_gram25_run0 := by decide +kernel

private theorem box5620_6_gram25_run : box5620_6_gram3_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_6_gram25_run0 :=
  box5620_6_gram25_run0_eq

private def box5620_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram25_run0 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5620_6_gram25_left : Option (Grid 12) := box5620_6_gram25_leftRows.map Grid.ofRows
private theorem box5620_6_gram25_left_eq : splitChild? row5620Orientation.signs box5620_6_gram25_run0 0 0 1 9 (63219753662580) false = box5620_6_gram25_left := by decide +kernel

private def box5620_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram25_run0 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5620_6_gram25_right : Option (Grid 12) := box5620_6_gram25_rightRows.map Grid.ofRows
private theorem box5620_6_gram25_right_eq : splitChild? row5620Orientation.signs box5620_6_gram25_run0 0 0 1 9 (63219753662580) true = box5620_6_gram25_right := by decide +kernel

private theorem box5620_6_gram26_run : box5620_6_gram25_left.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram25_left :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram25_left

private def box5620_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram25_left 0 0 3 9 (-167058242280947) false).map Grid.toRows)
private def box5620_6_gram26_left : Option (Grid 12) := box5620_6_gram26_leftRows.map Grid.ofRows
private theorem box5620_6_gram26_left_eq : splitChild? row5620Orientation.signs box5620_6_gram25_left 0 0 3 9 (-167058242280947) false = box5620_6_gram26_left := by decide +kernel

private def box5620_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram25_left 0 0 3 9 (-167058242280947) true).map Grid.toRows)
private def box5620_6_gram26_right : Option (Grid 12) := box5620_6_gram26_rightRows.map Grid.ofRows
private theorem box5620_6_gram26_right_eq : splitChild? row5620Orientation.signs box5620_6_gram25_left 0 0 3 9 (-167058242280947) true = box5620_6_gram26_right := by decide +kernel

private def box5620_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram26_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5620_6_gram27_run0 : Option (Grid 12) := box5620_6_gram27_run0Rows.map Grid.ofRows
private theorem box5620_6_gram27_run0_eq : (box5620_6_gram26_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693)) = box5620_6_gram27_run0 := by decide +kernel

private theorem box5620_6_gram27_run : box5620_6_gram26_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693) = box5620_6_gram27_run0 :=
  box5620_6_gram27_run0_eq

private def box5620_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram27_run0 0 0 7 9 (-136507749586644) false).map Grid.toRows)
private def box5620_6_gram27_left : Option (Grid 12) := box5620_6_gram27_leftRows.map Grid.ofRows
private theorem box5620_6_gram27_left_eq : splitChild? row5620Orientation.signs box5620_6_gram27_run0 0 0 7 9 (-136507749586644) false = box5620_6_gram27_left := by decide +kernel

private def box5620_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram27_run0 0 0 7 9 (-136507749586644) true).map Grid.toRows)
private def box5620_6_gram27_right : Option (Grid 12) := box5620_6_gram27_rightRows.map Grid.ofRows
private theorem box5620_6_gram27_right_eq : splitChild? row5620Orientation.signs box5620_6_gram27_run0 0 0 7 9 (-136507749586644) true = box5620_6_gram27_right := by decide +kernel

private def box5620_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram27_left.bind (run row5620Orientation.signs 4 0x4031439191737163))).map Grid.toRows)
private def box5620_6_gram28_run0 : Option (Grid 12) := box5620_6_gram28_run0Rows.map Grid.ofRows
private theorem box5620_6_gram28_run0_eq : (box5620_6_gram27_left.bind (run row5620Orientation.signs 4 0x4031439191737163)) = box5620_6_gram28_run0 := by decide +kernel

private theorem box5620_6_gram28_run : box5620_6_gram27_left.bind (run row5620Orientation.signs 4 0x4031439191737163) = box5620_6_gram28_run0 :=
  box5620_6_gram28_run0_eq

private def box5620_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram28_run0 0 0 3 9 (-186716088383995) false).map Grid.toRows)
private def box5620_6_gram28_left : Option (Grid 12) := box5620_6_gram28_leftRows.map Grid.ofRows
private theorem box5620_6_gram28_left_eq : splitChild? row5620Orientation.signs box5620_6_gram28_run0 0 0 3 9 (-186716088383995) false = box5620_6_gram28_left := by decide +kernel

private def box5620_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram28_run0 0 0 3 9 (-186716088383995) true).map Grid.toRows)
private def box5620_6_gram28_right : Option (Grid 12) := box5620_6_gram28_rightRows.map Grid.ofRows
private theorem box5620_6_gram28_right_eq : splitChild? row5620Orientation.signs box5620_6_gram28_run0 0 0 3 9 (-186716088383995) true = box5620_6_gram28_right := by decide +kernel

private def box5620_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram28_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_6_gram29_run0 : Option (Grid 12) := box5620_6_gram29_run0Rows.map Grid.ofRows
private theorem box5620_6_gram29_run0_eq : (box5620_6_gram28_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_6_gram29_run0 := by decide +kernel

private theorem box5620_6_gram29_run : box5620_6_gram28_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_6_gram29_run0 :=
  box5620_6_gram29_run0_eq

def box5620_6_gram29 : Tree 12 := .close 1 0x9031
private theorem box5620_6_gram29_checked : box5620_6_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram29_run (by decide +kernel)

private def box5620_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram28_right.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190a697a397a097a1767693a19390639043))).map Grid.toRows)
private def box5620_6_gram30_run0 : Option (Grid 12) := box5620_6_gram30_run0Rows.map Grid.ofRows
private theorem box5620_6_gram30_run0_eq : (box5620_6_gram28_right.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190a697a397a097a1767693a19390639043)) = box5620_6_gram30_run0 := by decide +kernel

private def box5620_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram30_run0.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190))).map Grid.toRows)
private def box5620_6_gram30_run8 : Option (Grid 12) := box5620_6_gram30_run8Rows.map Grid.ofRows
private theorem box5620_6_gram30_run8_eq : (box5620_6_gram30_run0.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190)) = box5620_6_gram30_run8 := by decide +kernel

private def box5620_6_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram30_run8.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293))).map Grid.toRows)
private def box5620_6_gram30_run16 : Option (Grid 12) := box5620_6_gram30_run16Rows.map Grid.ofRows
private theorem box5620_6_gram30_run16_eq : (box5620_6_gram30_run8.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293)) = box5620_6_gram30_run16 := by decide +kernel

private def box5620_6_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram30_run16.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a2))).map Grid.toRows)
private def box5620_6_gram30_run24 : Option (Grid 12) := box5620_6_gram30_run24Rows.map Grid.ofRows
private theorem box5620_6_gram30_run24_eq : (box5620_6_gram30_run16.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a2)) = box5620_6_gram30_run24 := by decide +kernel

private def box5620_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram30_run24.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a291926195212130))).map Grid.toRows)
private def box5620_6_gram30_run32 : Option (Grid 12) := box5620_6_gram30_run32Rows.map Grid.ofRows
private theorem box5620_6_gram30_run32_eq : (box5620_6_gram30_run24.bind (run row5620Orientation.signs 8 0x90a5a06350a2a09260726032a291926195212130)) = box5620_6_gram30_run32 := by decide +kernel

private def box5620_6_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram30_run32.bind (run row5620Orientation.signs 2 0x90a5a063))).map Grid.toRows)
private def box5620_6_gram30_run40 : Option (Grid 12) := box5620_6_gram30_run40Rows.map Grid.ofRows
private theorem box5620_6_gram30_run40_eq : (box5620_6_gram30_run32.bind (run row5620Orientation.signs 2 0x90a5a063)) = box5620_6_gram30_run40 := by decide +kernel

private theorem box5620_6_gram30_run : box5620_6_gram28_right.bind (run row5620Orientation.signs 42 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190a697a397a097a1767693a19390639043) = box5620_6_gram30_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190a697a397a097a1767693a19390639043 box5620_6_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190 box5620_6_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293 box5620_6_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a2 box5620_6_gram30_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x90a5a06350a2a09260726032a291926195212130 box5620_6_gram30_run32_eq (box5620_6_gram30_run40_eq)))))

def box5620_6_gram30 : Tree 12 := .close 42 0x90a5a06350a2a09260726032a2919261952121305120321072a932a9a295904395a250a24391a2919261219051a9a176a2957293a1939173716395a2a092a29192612190a697a397a097a1767693a19390639043
private theorem box5620_6_gram30_checked : box5620_6_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram30_run (by decide +kernel)

def box5620_6_gram28 : Tree 12 := .split 4 0x4031439191737163 3 9 (-186716088383995) box5620_6_gram29 box5620_6_gram30
private theorem box5620_6_gram28_checked : box5620_6_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram28_run box5620_6_gram28_left_eq box5620_6_gram28_right_eq box5620_6_gram29_checked box5620_6_gram30_checked

private def box5620_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram27_right.bind (run row5620Orientation.signs 5 0xa1737163a69776939073))).map Grid.toRows)
private def box5620_6_gram31_run0 : Option (Grid 12) := box5620_6_gram31_run0Rows.map Grid.ofRows
private theorem box5620_6_gram31_run0_eq : (box5620_6_gram27_right.bind (run row5620Orientation.signs 5 0xa1737163a69776939073)) = box5620_6_gram31_run0 := by decide +kernel

private theorem box5620_6_gram31_run : box5620_6_gram27_right.bind (run row5620Orientation.signs 5 0xa1737163a69776939073) = box5620_6_gram31_run0 :=
  box5620_6_gram31_run0_eq

private def box5620_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram31_run0 0 0 3 9 (-186716088383995) false).map Grid.toRows)
private def box5620_6_gram31_left : Option (Grid 12) := box5620_6_gram31_leftRows.map Grid.ofRows
private theorem box5620_6_gram31_left_eq : splitChild? row5620Orientation.signs box5620_6_gram31_run0 0 0 3 9 (-186716088383995) false = box5620_6_gram31_left := by decide +kernel

private def box5620_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram31_run0 0 0 3 9 (-186716088383995) true).map Grid.toRows)
private def box5620_6_gram31_right : Option (Grid 12) := box5620_6_gram31_rightRows.map Grid.ofRows
private theorem box5620_6_gram31_right_eq : splitChild? row5620Orientation.signs box5620_6_gram31_run0 0 0 3 9 (-186716088383995) true = box5620_6_gram31_right := by decide +kernel

private def box5620_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram31_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_6_gram32_run0 : Option (Grid 12) := box5620_6_gram32_run0Rows.map Grid.ofRows
private theorem box5620_6_gram32_run0_eq : (box5620_6_gram31_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_6_gram32_run0 := by decide +kernel

private theorem box5620_6_gram32_run : box5620_6_gram31_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_6_gram32_run0 :=
  box5620_6_gram32_run0_eq

def box5620_6_gram32 : Tree 12 := .close 1 0x9031
private theorem box5620_6_gram32_checked : box5620_6_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram32_run (by decide +kernel)

private def box5620_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram31_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291759072902190a17695a250a2a092a291926171902190a697a097a176769391739063))).map Grid.toRows)
private def box5620_6_gram33_run0 : Option (Grid 12) := box5620_6_gram33_run0Rows.map Grid.ofRows
private theorem box5620_6_gram33_run0_eq : (box5620_6_gram31_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291759072902190a17695a250a2a092a291926171902190a697a097a176769391739063)) = box5620_6_gram33_run0 := by decide +kernel

private def box5620_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram33_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291759072902190a17695a250a2a092a2919261))).map Grid.toRows)
private def box5620_6_gram33_run8 : Option (Grid 12) := box5620_6_gram33_run8Rows.map Grid.ofRows
private theorem box5620_6_gram33_run8_eq : (box5620_6_gram33_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291759072902190a17695a250a2a092a2919261)) = box5620_6_gram33_run8 := by decide +kernel

private def box5620_6_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram33_run8.bind (run row5620Orientation.signs 5 0x72a5a29595a2a2917590))).map Grid.toRows)
private def box5620_6_gram33_run16 : Option (Grid 12) := box5620_6_gram33_run16Rows.map Grid.ofRows
private theorem box5620_6_gram33_run16_eq : (box5620_6_gram33_run8.bind (run row5620Orientation.signs 5 0x72a5a29595a2a2917590)) = box5620_6_gram33_run16 := by decide +kernel

private theorem box5620_6_gram33_run : box5620_6_gram31_right.bind (run row5620Orientation.signs 21 0x72a5a29595a2a291759072902190a17695a250a2a092a291926171902190a697a097a176769391739063) = box5620_6_gram33_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x72a5a29595a2a291759072902190a17695a250a2a092a291926171902190a697a097a176769391739063 box5620_6_gram33_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x72a5a29595a2a291759072902190a17695a250a2a092a2919261 box5620_6_gram33_run8_eq (box5620_6_gram33_run16_eq))

def box5620_6_gram33 : Tree 12 := .close 21 0x72a5a29595a2a291759072902190a17695a250a2a092a291926171902190a697a097a176769391739063
private theorem box5620_6_gram33_checked : box5620_6_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram33_run (by decide +kernel)

def box5620_6_gram31 : Tree 12 := .split 5 0xa1737163a69776939073 3 9 (-186716088383995) box5620_6_gram32 box5620_6_gram33
private theorem box5620_6_gram31_checked : box5620_6_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram31_run box5620_6_gram31_left_eq box5620_6_gram31_right_eq box5620_6_gram32_checked box5620_6_gram33_checked

def box5620_6_gram27 : Tree 12 := .split 4 0xa063a697a3977693 7 9 (-136507749586644) box5620_6_gram28 box5620_6_gram31
private theorem box5620_6_gram27_checked : box5620_6_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram27_run box5620_6_gram27_left_eq box5620_6_gram27_right_eq box5620_6_gram28_checked box5620_6_gram31_checked

private def box5620_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram26_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_6_gram34_run0 : Option (Grid 12) := box5620_6_gram34_run0Rows.map Grid.ofRows
private theorem box5620_6_gram34_run0_eq : (box5620_6_gram26_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_6_gram34_run0 := by decide +kernel

private theorem box5620_6_gram34_run : box5620_6_gram26_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_6_gram34_run0 :=
  box5620_6_gram34_run0_eq

private def box5620_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram34_run0 0 0 7 9 (-136507749586644) false).map Grid.toRows)
private def box5620_6_gram34_left : Option (Grid 12) := box5620_6_gram34_leftRows.map Grid.ofRows
private theorem box5620_6_gram34_left_eq : splitChild? row5620Orientation.signs box5620_6_gram34_run0 0 0 7 9 (-136507749586644) false = box5620_6_gram34_left := by decide +kernel

private def box5620_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram34_run0 0 0 7 9 (-136507749586644) true).map Grid.toRows)
private def box5620_6_gram34_right : Option (Grid 12) := box5620_6_gram34_rightRows.map Grid.ofRows
private theorem box5620_6_gram34_right_eq : splitChild? row5620Orientation.signs box5620_6_gram34_run0 0 0 7 9 (-136507749586644) true = box5620_6_gram34_right := by decide +kernel

private def box5620_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram34_left.bind (run row5620Orientation.signs 4 0xa293a063a697a397))).map Grid.toRows)
private def box5620_6_gram35_run0 : Option (Grid 12) := box5620_6_gram35_run0Rows.map Grid.ofRows
private theorem box5620_6_gram35_run0_eq : (box5620_6_gram34_left.bind (run row5620Orientation.signs 4 0xa293a063a697a397)) = box5620_6_gram35_run0 := by decide +kernel

private theorem box5620_6_gram35_run : box5620_6_gram34_left.bind (run row5620Orientation.signs 4 0xa293a063a697a397) = box5620_6_gram35_run0 :=
  box5620_6_gram35_run0_eq

private def box5620_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram35_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5620_6_gram35_left : Option (Grid 12) := box5620_6_gram35_leftRows.map Grid.ofRows
private theorem box5620_6_gram35_left_eq : splitChild? row5620Orientation.signs box5620_6_gram35_run0 0 0 1 9 (41641930874279) false = box5620_6_gram35_left := by decide +kernel

private def box5620_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram35_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5620_6_gram35_right : Option (Grid 12) := box5620_6_gram35_rightRows.map Grid.ofRows
private theorem box5620_6_gram35_right_eq : splitChild? row5620Orientation.signs box5620_6_gram35_run0 0 0 1 9 (41641930874279) true = box5620_6_gram35_right := by decide +kernel

private def box5620_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram35_left.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a295a293729395a29261))).map Grid.toRows)
private def box5620_6_gram36_run0 : Option (Grid 12) := box5620_6_gram36_run0Rows.map Grid.ofRows
private theorem box5620_6_gram36_run0_eq : (box5620_6_gram35_left.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a295a293729395a29261)) = box5620_6_gram36_run0 := by decide +kernel

private def box5620_6_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram36_run0.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_6_gram36_run8 : Option (Grid 12) := box5620_6_gram36_run8Rows.map Grid.ofRows
private theorem box5620_6_gram36_run8_eq : (box5620_6_gram36_run0.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297)) = box5620_6_gram36_run8 := by decide +kernel

private def box5620_6_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram36_run8.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_6_gram36_run16 : Option (Grid 12) := box5620_6_gram36_run16Rows.map Grid.ofRows
private theorem box5620_6_gram36_run16_eq : (box5620_6_gram36_run8.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297)) = box5620_6_gram36_run16 := by decide +kernel

private def box5620_6_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram36_run16.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297))).map Grid.toRows)
private def box5620_6_gram36_run24 : Option (Grid 12) := box5620_6_gram36_run24Rows.map Grid.ofRows
private theorem box5620_6_gram36_run24_eq : (box5620_6_gram36_run16.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297)) = box5620_6_gram36_run24 := by decide +kernel

private def box5620_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram36_run24.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297))).map Grid.toRows)
private def box5620_6_gram36_run32 : Option (Grid 12) := box5620_6_gram36_run32Rows.map Grid.ofRows
private theorem box5620_6_gram36_run32_eq : (box5620_6_gram36_run24.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297)) = box5620_6_gram36_run32 := by decide +kernel

private def box5620_6_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram36_run32.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062))).map Grid.toRows)
private def box5620_6_gram36_run40 : Option (Grid 12) := box5620_6_gram36_run40Rows.map Grid.ofRows
private theorem box5620_6_gram36_run40_eq : (box5620_6_gram36_run32.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a93297a17371925062)) = box5620_6_gram36_run40 := by decide +kernel

private def box5620_6_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram36_run40.bind (run row5620Orientation.signs 4 0x92a5a29192619521))).map Grid.toRows)
private def box5620_6_gram36_run48 : Option (Grid 12) := box5620_6_gram36_run48Rows.map Grid.ofRows
private theorem box5620_6_gram36_run48_eq : (box5620_6_gram36_run40.bind (run row5620Orientation.signs 4 0x92a5a29192619521)) = box5620_6_gram36_run48 := by decide +kernel

private theorem box5620_6_gram36_run : box5620_6_gram35_left.bind (run row5620Orientation.signs 52 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a295a293729395a29261) = box5620_6_gram36_run48 :=
  run_from_eq row5620Orientation.signs 8 44 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a295a293729395a29261 box5620_6_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 36 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297 box5620_6_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 28 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297 box5620_6_gram36_run16_eq (run_from_eq row5620Orientation.signs 8 20 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297 box5620_6_gram36_run24_eq (run_from_eq row5620Orientation.signs 8 12 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297 box5620_6_gram36_run32_eq (run_from_eq row5620Orientation.signs 8 4 0x92a5a2919261952121305120321051a93297a17371925062 box5620_6_gram36_run40_eq (box5620_6_gram36_run48_eq))))))

def box5620_6_gram36 : Tree 12 := .close 52 0x92a5a2919261952121305120321051a93297a17371925062a13260322130a120321072a9a2973297a097a295729395a29261213072a93297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a295a293729395a29261
private theorem box5620_6_gram36_checked : box5620_6_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram36_run (by decide +kernel)

private theorem box5620_6_gram37_run : box5620_6_gram35_right.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram35_right :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram35_right

private def box5620_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram35_right 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram37_left : Option (Grid 12) := box5620_6_gram37_leftRows.map Grid.ofRows
private theorem box5620_6_gram37_left_eq : splitChild? row5620Orientation.signs box5620_6_gram35_right 0 0 3 9 (-147400396177899) false = box5620_6_gram37_left := by decide +kernel

private def box5620_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram35_right 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram37_right : Option (Grid 12) := box5620_6_gram37_rightRows.map Grid.ofRows
private theorem box5620_6_gram37_right_eq : splitChild? row5620Orientation.signs box5620_6_gram35_right 0 0 3 9 (-147400396177899) true = box5620_6_gram37_right := by decide +kernel

private def box5620_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram37_left.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396819487937693a1939063984343919031))).map Grid.toRows)
private def box5620_6_gram38_run0 : Option (Grid 12) := box5620_6_gram38_run0Rows.map Grid.ofRows
private theorem box5620_6_gram38_run0_eq : (box5620_6_gram37_left.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396819487937693a1939063984343919031)) = box5620_6_gram38_run0 := by decide +kernel

private def box5620_6_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run0.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396))).map Grid.toRows)
private def box5620_6_gram38_run8 : Option (Grid 12) := box5620_6_gram38_run8Rows.map Grid.ofRows
private theorem box5620_6_gram38_run8_eq : (box5620_6_gram38_run0.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396)) = box5620_6_gram38_run8 := by decide +kernel

private def box5620_6_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run8.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a176408371638043))).map Grid.toRows)
private def box5620_6_gram38_run16 : Option (Grid 12) := box5620_6_gram38_run16Rows.map Grid.ofRows
private theorem box5620_6_gram38_run16_eq : (box5620_6_gram38_run8.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a176408371638043)) = box5620_6_gram38_run16 := by decide +kernel

private def box5620_6_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run16.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a291829198418130))).map Grid.toRows)
private def box5620_6_gram38_run24 : Option (Grid 12) := box5620_6_gram38_run24Rows.map Grid.ofRows
private theorem box5620_6_gram38_run24_eq : (box5620_6_gram38_run16.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a291829198418130)) = box5620_6_gram38_run24 := by decide +kernel

private def box5620_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run24.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293))).map Grid.toRows)
private def box5620_6_gram38_run32 : Option (Grid 12) := box5620_6_gram38_run32Rows.map Grid.ofRows
private theorem box5620_6_gram38_run32_eq : (box5620_6_gram38_run24.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293)) = box5620_6_gram38_run32 := by decide +kernel

private def box5620_6_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run32.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a9))).map Grid.toRows)
private def box5620_6_gram38_run40 : Option (Grid 12) := box5620_6_gram38_run40Rows.map Grid.ofRows
private theorem box5620_6_gram38_run40_eq : (box5620_6_gram38_run32.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a9)) = box5620_6_gram38_run40 := by decide +kernel

private def box5620_6_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run40.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291))).map Grid.toRows)
private def box5620_6_gram38_run48 : Option (Grid 12) := box5620_6_gram38_run48Rows.map Grid.ofRows
private theorem box5620_6_gram38_run48_eq : (box5620_6_gram38_run40.bind (run row5620Orientation.signs 8 0xb2a5b274ba83b483ba43a843a4927492a832a2918291)) = box5620_6_gram38_run48 := by decide +kernel

private def box5620_6_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram38_run48.bind (run row5620Orientation.signs 3 0xb2a5b274ba83))).map Grid.toRows)
private def box5620_6_gram38_run56 : Option (Grid 12) := box5620_6_gram38_run56Rows.map Grid.ofRows
private theorem box5620_6_gram38_run56_eq : (box5620_6_gram38_run48.bind (run row5620Orientation.signs 3 0xb2a5b274ba83)) = box5620_6_gram38_run56 := by decide +kernel

private theorem box5620_6_gram38_run : box5620_6_gram37_left.bind (run row5620Orientation.signs 59 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396819487937693a1939063984343919031) = box5620_6_gram38_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396819487937693a1939063984343919031 box5620_6_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 43 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396 box5620_6_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 35 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a176408371638043 box5620_6_gram38_run16_eq (run_from_eq row5620Orientation.signs 8 27 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a291829198418130 box5620_6_gram38_run24_eq (run_from_eq row5620Orientation.signs 8 19 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293 box5620_6_gram38_run32_eq (run_from_eq row5620Orientation.signs 8 11 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a9 box5620_6_gram38_run40_eq (run_from_eq row5620Orientation.signs 8 3 0xb2a5b274ba83b483ba43a843a4927492a832a2918291 box5620_6_gram38_run48_eq (box5620_6_gram38_run56_eq)))))))

def box5620_6_gram38 : Tree 12 := .close 59 0xb2a5b274ba83b483ba43a843a4927492a832a2918291429198417421432142308130213072a932a9b38783969286a295a89387937293b483428395a28062a29182919841813042103210b387a896a17640837163804380628291409180312190a697a3978396819487937693a1939063984343919031
private theorem box5620_6_gram38_checked : box5620_6_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram38_run (by decide +kernel)

private def box5620_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram37_right.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a2938162983282912130a397329681949832))).map Grid.toRows)
private def box5620_6_gram39_run0 : Option (Grid 12) := box5620_6_gram39_run0Rows.map Grid.ofRows
private theorem box5620_6_gram39_run0_eq : (box5620_6_gram37_right.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a2938162983282912130a397329681949832)) = box5620_6_gram39_run0 := by decide +kernel

private def box5620_6_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram39_run0.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a293))).map Grid.toRows)
private def box5620_6_gram39_run8 : Option (Grid 12) := box5620_6_gram39_run8Rows.map Grid.ofRows
private theorem box5620_6_gram39_run8_eq : (box5620_6_gram39_run0.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a293)) = box5620_6_gram39_run8 := by decide +kernel

private def box5620_6_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram39_run8.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a280629832))).map Grid.toRows)
private def box5620_6_gram39_run16 : Option (Grid 12) := box5620_6_gram39_run16Rows.map Grid.ofRows
private theorem box5620_6_gram39_run16_eq : (box5620_6_gram39_run8.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a280629832)) = box5620_6_gram39_run16 := by decide +kernel

private def box5620_6_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram39_run16.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210))).map Grid.toRows)
private def box5620_6_gram39_run24 : Option (Grid 12) := box5620_6_gram39_run24Rows.map Grid.ofRows
private theorem box5620_6_gram39_run24_eq : (box5620_6_gram39_run16.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210)) = box5620_6_gram39_run24 := by decide +kernel

private def box5620_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram39_run24.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a2))).map Grid.toRows)
private def box5620_6_gram39_run32 : Option (Grid 12) := box5620_6_gram39_run32Rows.map Grid.ofRows
private theorem box5620_6_gram39_run32_eq : (box5620_6_gram39_run24.bind (run row5620Orientation.signs 8 0x97329281328198418130213072a932a983969286a2958194729395a2)) = box5620_6_gram39_run32 := by decide +kernel

private def box5620_6_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram39_run32.bind (run row5620Orientation.signs 6 0x973292813281984181302130))).map Grid.toRows)
private def box5620_6_gram39_run40 : Option (Grid 12) := box5620_6_gram39_run40Rows.map Grid.ofRows
private theorem box5620_6_gram39_run40_eq : (box5620_6_gram39_run32.bind (run row5620Orientation.signs 6 0x973292813281984181302130)) = box5620_6_gram39_run40 := by decide +kernel

private theorem box5620_6_gram39_run : box5620_6_gram37_right.bind (run row5620Orientation.signs 46 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a2938162983282912130a397329681949832) = box5620_6_gram39_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a2938162983282912130a397329681949832 box5620_6_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a293 box5620_6_gram39_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a280629832 box5620_6_gram39_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210 box5620_6_gram39_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x97329281328198418130213072a932a983969286a2958194729395a2 box5620_6_gram39_run32_eq (box5620_6_gram39_run40_eq)))))

def box5620_6_gram39 : Tree 12 := .close 46 0x97329281328198418130213072a932a983969286a2958194729395a280629832829198418031813021303210839632969286a295819495a2806298328291984180312130321083968194a2938162983282912130a397329681949832
private theorem box5620_6_gram39_checked : box5620_6_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram39_run (by decide +kernel)

def box5620_6_gram37 : Tree 12 := .split 0 0x0 3 9 (-147400396177899) box5620_6_gram38 box5620_6_gram39
private theorem box5620_6_gram37_checked : box5620_6_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram37_run box5620_6_gram37_left_eq box5620_6_gram37_right_eq box5620_6_gram38_checked box5620_6_gram39_checked

def box5620_6_gram35 : Tree 12 := .split 4 0xa293a063a697a397 1 9 (41641930874279) box5620_6_gram36 box5620_6_gram37
private theorem box5620_6_gram35_checked : box5620_6_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram35_run box5620_6_gram35_left_eq box5620_6_gram35_right_eq box5620_6_gram36_checked box5620_6_gram37_checked

private def box5620_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram34_right.bind (run row5620Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5620_6_gram40_run0 : Option (Grid 12) := box5620_6_gram40_run0Rows.map Grid.ofRows
private theorem box5620_6_gram40_run0_eq : (box5620_6_gram34_right.bind (run row5620Orientation.signs 3 0xa063a697a397)) = box5620_6_gram40_run0 := by decide +kernel

private theorem box5620_6_gram40_run : box5620_6_gram34_right.bind (run row5620Orientation.signs 3 0xa063a697a397) = box5620_6_gram40_run0 :=
  box5620_6_gram40_run0_eq

private def box5620_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram40_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5620_6_gram40_left : Option (Grid 12) := box5620_6_gram40_leftRows.map Grid.ofRows
private theorem box5620_6_gram40_left_eq : splitChild? row5620Orientation.signs box5620_6_gram40_run0 0 0 1 9 (41641930874279) false = box5620_6_gram40_left := by decide +kernel

private def box5620_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram40_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5620_6_gram40_right : Option (Grid 12) := box5620_6_gram40_rightRows.map Grid.ofRows
private theorem box5620_6_gram40_right_eq : splitChild? row5620Orientation.signs box5620_6_gram40_run0 0 0 1 9 (41641930874279) true = box5620_6_gram40_right := by decide +kernel

private def box5620_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram40_left.bind (run row5620Orientation.signs 8 0xa29772a9a295a17395a27196a29372939261))).map Grid.toRows)
private def box5620_6_gram41_run0 : Option (Grid 12) := box5620_6_gram41_run0Rows.map Grid.ofRows
private theorem box5620_6_gram41_run0_eq : (box5620_6_gram40_left.bind (run row5620Orientation.signs 8 0xa29772a9a295a17395a27196a29372939261)) = box5620_6_gram41_run0 := by decide +kernel

private def box5620_6_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram41_run0.bind (run row5620Orientation.signs 1 0xa297))).map Grid.toRows)
private def box5620_6_gram41_run8 : Option (Grid 12) := box5620_6_gram41_run8Rows.map Grid.ofRows
private theorem box5620_6_gram41_run8_eq : (box5620_6_gram41_run0.bind (run row5620Orientation.signs 1 0xa297)) = box5620_6_gram41_run8 := by decide +kernel

private theorem box5620_6_gram41_run : box5620_6_gram40_left.bind (run row5620Orientation.signs 9 0xa29772a9a295a17395a27196a29372939261) = box5620_6_gram41_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0xa29772a9a295a17395a27196a29372939261 box5620_6_gram41_run0_eq (box5620_6_gram41_run8_eq)

private def box5620_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram41_run8 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram41_left : Option (Grid 12) := box5620_6_gram41_leftRows.map Grid.ofRows
private theorem box5620_6_gram41_left_eq : splitChild? row5620Orientation.signs box5620_6_gram41_run8 0 0 3 9 (-147400396177899) false = box5620_6_gram41_left := by decide +kernel

private def box5620_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram41_run8 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram41_right : Option (Grid 12) := box5620_6_gram41_rightRows.map Grid.ofRows
private theorem box5620_6_gram41_right_eq : splitChild? row5620Orientation.signs box5620_6_gram41_run8 0 0 3 9 (-147400396177899) true = box5620_6_gram41_right := by decide +kernel

private def box5620_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram41_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9a697a097a176a295a6937693906395a2))).map Grid.toRows)
private def box5620_6_gram42_run0 : Option (Grid 12) := box5620_6_gram42_run0Rows.map Grid.ofRows
private theorem box5620_6_gram42_run0_eq : (box5620_6_gram41_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9a697a097a176a295a6937693906395a2)) = box5620_6_gram42_run0 := by decide +kernel

private def box5620_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram42_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9))).map Grid.toRows)
private def box5620_6_gram42_run8 : Option (Grid 12) := box5620_6_gram42_run8Rows.map Grid.ofRows
private theorem box5620_6_gram42_run8_eq : (box5620_6_gram42_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9)) = box5620_6_gram42_run8 := by decide +kernel

private def box5620_6_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram42_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021903210a17695a2))).map Grid.toRows)
private def box5620_6_gram42_run16 : Option (Grid 12) := box5620_6_gram42_run16Rows.map Grid.ofRows
private theorem box5620_6_gram42_run16_eq : (box5620_6_gram42_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021903210a17695a2)) = box5620_6_gram42_run16 := by decide +kernel

private def box5620_6_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram42_run16.bind (run row5620Orientation.signs 3 0x72a5a2957293))).map Grid.toRows)
private def box5620_6_gram42_run24 : Option (Grid 12) := box5620_6_gram42_run24Rows.map Grid.ofRows
private theorem box5620_6_gram42_run24_eq : (box5620_6_gram42_run16.bind (run row5620Orientation.signs 3 0x72a5a2957293)) = box5620_6_gram42_run24 := by decide +kernel

private theorem box5620_6_gram42_run : box5620_6_gram41_left.bind (run row5620Orientation.signs 27 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9a697a097a176a295a6937693906395a2) = box5620_6_gram42_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9a697a097a176a295a6937693906395a2 box5620_6_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9 box5620_6_gram42_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x72a5a295729395a2a2919261759021903210a17695a2 box5620_6_gram42_run16_eq (box5620_6_gram42_run24_eq)))

def box5620_6_gram42 : Tree 12 := .close 27 0x72a5a295729395a2a2919261759021903210a17695a250a27192a092a29192613261219072a9a697a097a176a295a6937693906395a2
private theorem box5620_6_gram42_checked : box5620_6_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram42_run (by decide +kernel)

private def box5620_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram41_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291329193217590213092103210a176a69376932193906395a25062603232919031))).map Grid.toRows)
private def box5620_6_gram43_run0 : Option (Grid 12) := box5620_6_gram43_run0Rows.map Grid.ofRows
private theorem box5620_6_gram43_run0_eq : (box5620_6_gram41_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291329193217590213092103210a176a69376932193906395a25062603232919031)) = box5620_6_gram43_run0 := by decide +kernel

private def box5620_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram43_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291329193217590213092103210a176a693))).map Grid.toRows)
private def box5620_6_gram43_run8 : Option (Grid 12) := box5620_6_gram43_run8Rows.map Grid.ofRows
private theorem box5620_6_gram43_run8_eq : (box5620_6_gram43_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291329193217590213092103210a176a693)) = box5620_6_gram43_run8 := by decide +kernel

private def box5620_6_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram43_run8.bind (run row5620Orientation.signs 5 0x72a5a295729395a2a291))).map Grid.toRows)
private def box5620_6_gram43_run16 : Option (Grid 12) := box5620_6_gram43_run16Rows.map Grid.ofRows
private theorem box5620_6_gram43_run16_eq : (box5620_6_gram43_run8.bind (run row5620Orientation.signs 5 0x72a5a295729395a2a291)) = box5620_6_gram43_run16 := by decide +kernel

private theorem box5620_6_gram43_run : box5620_6_gram41_right.bind (run row5620Orientation.signs 21 0x72a5a295729395a2a291329193217590213092103210a176a69376932193906395a25062603232919031) = box5620_6_gram43_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x72a5a295729395a2a291329193217590213092103210a176a69376932193906395a25062603232919031 box5620_6_gram43_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x72a5a295729395a2a291329193217590213092103210a176a693 box5620_6_gram43_run8_eq (box5620_6_gram43_run16_eq))

def box5620_6_gram43 : Tree 12 := .close 21 0x72a5a295729395a2a291329193217590213092103210a176a69376932193906395a25062603232919031
private theorem box5620_6_gram43_checked : box5620_6_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram43_run (by decide +kernel)

def box5620_6_gram41 : Tree 12 := .split 9 0xa29772a9a295a17395a27196a29372939261 3 9 (-147400396177899) box5620_6_gram42 box5620_6_gram43
private theorem box5620_6_gram41_checked : box5620_6_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram41_run box5620_6_gram41_left_eq box5620_6_gram41_right_eq box5620_6_gram42_checked box5620_6_gram43_checked

private theorem box5620_6_gram44_run : box5620_6_gram40_right.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram40_right :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram40_right

private def box5620_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram40_right 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram44_left : Option (Grid 12) := box5620_6_gram44_leftRows.map Grid.ofRows
private theorem box5620_6_gram44_left_eq : splitChild? row5620Orientation.signs box5620_6_gram40_right 0 0 3 9 (-147400396177899) false = box5620_6_gram44_left := by decide +kernel

private def box5620_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram40_right 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram44_right : Option (Grid 12) := box5620_6_gram44_rightRows.map Grid.ofRows
private theorem box5620_6_gram44_right_eq : splitChild? row5620Orientation.signs box5620_6_gram40_right 0 0 3 9 (-147400396177899) true = box5620_6_gram44_right := by decide +kernel

private def box5620_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram44_left.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a2806282914091326180312190839681947693a293a1939063984343919031))).map Grid.toRows)
private def box5620_6_gram45_run0 : Option (Grid 12) := box5620_6_gram45_run0Rows.map Grid.ofRows
private theorem box5620_6_gram45_run0_eq : (box5620_6_gram44_left.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a2806282914091326180312190839681947693a293a1939063984343919031)) = box5620_6_gram45_run0 := by decide +kernel

private def box5620_6_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram45_run0.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a28062829140913261803121908396))).map Grid.toRows)
private def box5620_6_gram45_run8 : Option (Grid 12) := box5620_6_gram45_run8Rows.map Grid.ofRows
private theorem box5620_6_gram45_run8_eq : (box5620_6_gram45_run0.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a28062829140913261803121908396)) = box5620_6_gram45_run8 := by decide +kernel

private def box5620_6_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram45_run8.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a29571638043))).map Grid.toRows)
private def box5620_6_gram45_run16 : Option (Grid 12) := box5620_6_gram45_run16Rows.map Grid.ofRows
private theorem box5620_6_gram45_run16_eq : (box5620_6_gram45_run8.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a29571638043)) = box5620_6_gram45_run16 := by decide +kernel

private def box5620_6_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram45_run16.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a291))).map Grid.toRows)
private def box5620_6_gram45_run24 : Option (Grid 12) := box5620_6_gram45_run24Rows.map Grid.ofRows
private theorem box5620_6_gram45_run24_eq : (box5620_6_gram45_run16.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a291)) = box5620_6_gram45_run24 := by decide +kernel

private def box5620_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram45_run24.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291))).map Grid.toRows)
private def box5620_6_gram45_run32 : Option (Grid 12) := box5620_6_gram45_run32Rows.map Grid.ofRows
private theorem box5620_6_gram45_run32_eq : (box5620_6_gram45_run24.bind (run row5620Orientation.signs 8 0x3210329772a5a29521947293428395a2a29182914291)) = box5620_6_gram45_run32 := by decide +kernel

private def box5620_6_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram45_run32.bind (run row5620Orientation.signs 3 0x3210329772a5))).map Grid.toRows)
private def box5620_6_gram45_run40 : Option (Grid 12) := box5620_6_gram45_run40Rows.map Grid.ofRows
private theorem box5620_6_gram45_run40_eq : (box5620_6_gram45_run32.bind (run row5620Orientation.signs 3 0x3210329772a5)) = box5620_6_gram45_run40 := by decide +kernel

private theorem box5620_6_gram45_run : box5620_6_gram44_left.bind (run row5620Orientation.signs 43 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a2806282914091326180312190839681947693a293a1939063984343919031) = box5620_6_gram45_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a2806282914091326180312190839681947693a293a1939063984343919031 box5620_6_gram45_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a28062829140913261803121908396 box5620_6_gram45_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a29571638043 box5620_6_gram45_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a291 box5620_6_gram45_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x3210329772a5a29521947293428395a2a29182914291 box5620_6_gram45_run32_eq (box5620_6_gram45_run40_eq)))))

def box5620_6_gram45 : Tree 12 := .close 43 0x3210329772a5a29521947293428395a2a29182914291759042908396928695a250626032a2918291984181303210a176a2957163804395a2806282914091326180312190839681947693a293a1939063984343919031
private theorem box5620_6_gram45_checked : box5620_6_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram45_run (by decide +kernel)

private def box5620_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram44_right.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803142902130321083968194906381629832829140912130329681949832))).map Grid.toRows)
private def box5620_6_gram46_run0 : Option (Grid 12) := box5620_6_gram46_run0Rows.map Grid.ofRows
private theorem box5620_6_gram46_run0_eq : (box5620_6_gram44_right.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803142902130321083968194906381629832829140912130329681949832)) = box5620_6_gram46_run0 := by decide +kernel

private def box5620_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram46_run0.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031429021303210839681949063))).map Grid.toRows)
private def box5620_6_gram46_run8 : Option (Grid 12) := box5620_6_gram46_run8Rows.map Grid.ofRows
private theorem box5620_6_gram46_run8_eq : (box5620_6_gram46_run0.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031429021303210839681949063)) = box5620_6_gram46_run8 := by decide +kernel

private def box5620_6_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram46_run8.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291))).map Grid.toRows)
private def box5620_6_gram46_run16 : Option (Grid 12) := box5620_6_gram46_run16Rows.map Grid.ofRows
private theorem box5620_6_gram46_run16_eq : (box5620_6_gram46_run8.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291)) = box5620_6_gram46_run16 := by decide +kernel

private def box5620_6_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram46_run16.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130))).map Grid.toRows)
private def box5620_6_gram46_run24 : Option (Grid 12) := box5620_6_gram46_run24Rows.map Grid.ofRows
private theorem box5620_6_gram46_run24_eq : (box5620_6_gram46_run16.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130)) = box5620_6_gram46_run24 := by decide +kernel

private def box5620_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram46_run24.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062))).map Grid.toRows)
private def box5620_6_gram46_run32 : Option (Grid 12) := box5620_6_gram46_run32Rows.map Grid.ofRows
private theorem box5620_6_gram46_run32_eq : (box5620_6_gram46_run24.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062)) = box5620_6_gram46_run32 := by decide +kernel

private def box5620_6_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram46_run32.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130))).map Grid.toRows)
private def box5620_6_gram46_run40 : Option (Grid 12) := box5620_6_gram46_run40Rows.map Grid.ofRows
private theorem box5620_6_gram46_run40_eq : (box5620_6_gram46_run32.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130)) = box5620_6_gram46_run40 := by decide +kernel

private theorem box5620_6_gram46_run : box5620_6_gram44_right.bind (run row5620Orientation.signs 48 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803142902130321083968194906381629832829140912130329681949832) = box5620_6_gram46_run40 :=
  run_from_eq row5620Orientation.signs 8 40 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803142902130321083968194906381629832829140912130329681949832 box5620_6_gram46_run0_eq (run_from_eq row5620Orientation.signs 8 32 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031429021303210839681949063 box5620_6_gram46_run8_eq (run_from_eq row5620Orientation.signs 8 24 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291 box5620_6_gram46_run16_eq (run_from_eq row5620Orientation.signs 8 16 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130 box5620_6_gram46_run24_eq (run_from_eq row5620Orientation.signs 8 8 0x9842829142919281984198214230813021303210839632969286819442838062 box5620_6_gram46_run32_eq (box5620_6_gram46_run40_eq)))))

def box5620_6_gram46 : Tree 12 := .close 48 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803142902130321083968194906381629832829140912130329681949832
private theorem box5620_6_gram46_checked : box5620_6_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram46_run (by decide +kernel)

def box5620_6_gram44 : Tree 12 := .split 0 0x0 3 9 (-147400396177899) box5620_6_gram45 box5620_6_gram46
private theorem box5620_6_gram44_checked : box5620_6_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram44_run box5620_6_gram44_left_eq box5620_6_gram44_right_eq box5620_6_gram45_checked box5620_6_gram46_checked

def box5620_6_gram40 : Tree 12 := .split 3 0xa063a697a397 1 9 (41641930874279) box5620_6_gram41 box5620_6_gram44
private theorem box5620_6_gram40_checked : box5620_6_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram40_run box5620_6_gram40_left_eq box5620_6_gram40_right_eq box5620_6_gram41_checked box5620_6_gram44_checked

def box5620_6_gram34 : Tree 12 := .split 1 0x9063 7 9 (-136507749586644) box5620_6_gram35 box5620_6_gram40
private theorem box5620_6_gram34_checked : box5620_6_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram34_run box5620_6_gram34_left_eq box5620_6_gram34_right_eq box5620_6_gram35_checked box5620_6_gram40_checked

def box5620_6_gram26 : Tree 12 := .split 0 0x0 3 9 (-167058242280947) box5620_6_gram27 box5620_6_gram34
private theorem box5620_6_gram26_checked : box5620_6_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram26_run box5620_6_gram26_left_eq box5620_6_gram26_right_eq box5620_6_gram27_checked box5620_6_gram34_checked

private def box5620_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram25_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_6_gram47_run0 : Option (Grid 12) := box5620_6_gram47_run0Rows.map Grid.ofRows
private theorem box5620_6_gram47_run0_eq : (box5620_6_gram25_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321)) = box5620_6_gram47_run0 := by decide +kernel

private def box5620_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram47_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031))).map Grid.toRows)
private def box5620_6_gram47_run8 : Option (Grid 12) := box5620_6_gram47_run8Rows.map Grid.ofRows
private theorem box5620_6_gram47_run8_eq : (box5620_6_gram47_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031)) = box5620_6_gram47_run8 := by decide +kernel

private def box5620_6_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram47_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130))).map Grid.toRows)
private def box5620_6_gram47_run16 : Option (Grid 12) := box5620_6_gram47_run16Rows.map Grid.ofRows
private theorem box5620_6_gram47_run16_eq : (box5620_6_gram47_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130)) = box5620_6_gram47_run16 := by decide +kernel

private theorem box5620_6_gram47_run : box5620_6_gram25_right.bind (run row5620Orientation.signs 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321) = box5620_6_gram47_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321 box5620_6_gram47_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9281984198218130213032108396218681948062829198418031 box5620_6_gram47_run8_eq (box5620_6_gram47_run16_eq))

def box5620_6_gram47 : Tree 12 := .close 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321
private theorem box5620_6_gram47_checked : box5620_6_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram47_run (by decide +kernel)

def box5620_6_gram25 : Tree 12 := .split 2 0x72637693 1 9 (63219753662580) box5620_6_gram26 box5620_6_gram47
theorem box5620_6_gram25_checked : box5620_6_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram25_run box5620_6_gram25_left_eq box5620_6_gram25_right_eq box5620_6_gram26_checked box5620_6_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
