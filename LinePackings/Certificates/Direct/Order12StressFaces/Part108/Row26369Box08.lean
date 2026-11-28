module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26369_8_start : Option (Grid 12) := box26369_8_startRows.map Grid.ofRows
private theorem box26369_8_start_eq : (some (angleStart row26369Pattern row26369Cuts (206743370393976, 207112806300908))) = box26369_8_start := by decide +kernel

private def box26369_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_start.bind (run row26369Orientation.signs 6 0x2160549391539043a8b26031))).map Grid.toRows)
private def box26369_8_gram0_run0 : Option (Grid 12) := box26369_8_gram0_run0Rows.map Grid.ofRows
private theorem box26369_8_gram0_run0_eq : (box26369_8_start.bind (run row26369Orientation.signs 6 0x2160549391539043a8b26031)) = box26369_8_gram0_run0 := by decide +kernel

private theorem box26369_8_gram0_run : box26369_8_start.bind (run row26369Orientation.signs 6 0x2160549391539043a8b26031) = box26369_8_gram0_run0 :=
  box26369_8_gram0_run0_eq

private def box26369_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram0_run0 0 0 0 7 (114671920349500) false).map Grid.toRows)
private def box26369_8_gram0_left : Option (Grid 12) := box26369_8_gram0_leftRows.map Grid.ofRows
private theorem box26369_8_gram0_left_eq : splitChild? row26369Orientation.signs box26369_8_gram0_run0 0 0 0 7 (114671920349500) false = box26369_8_gram0_left := by decide +kernel

private def box26369_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram0_run0 0 0 0 7 (114671920349500) true).map Grid.toRows)
private def box26369_8_gram0_right : Option (Grid 12) := box26369_8_gram0_rightRows.map Grid.ofRows
private theorem box26369_8_gram0_right_eq : splitChild? row26369Orientation.signs box26369_8_gram0_run0 0 0 0 7 (114671920349500) true = box26369_8_gram0_right := by decide +kernel

private def box26369_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram0_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_8_gram1_run0 : Option (Grid 12) := box26369_8_gram1_run0Rows.map Grid.ofRows
private theorem box26369_8_gram1_run0_eq : (box26369_8_gram0_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_8_gram1_run0 := by decide +kernel

private theorem box26369_8_gram1_run : box26369_8_gram0_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_8_gram1_run0 :=
  box26369_8_gram1_run0_eq

private def box26369_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram1_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box26369_8_gram1_left : Option (Grid 12) := box26369_8_gram1_leftRows.map Grid.ofRows
private theorem box26369_8_gram1_left_eq : splitChild? row26369Orientation.signs box26369_8_gram1_run0 0 0 4 7 (-114671920349500) false = box26369_8_gram1_left := by decide +kernel

private def box26369_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram1_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box26369_8_gram1_right : Option (Grid 12) := box26369_8_gram1_rightRows.map Grid.ofRows
private theorem box26369_8_gram1_right_eq : splitChild? row26369Orientation.signs box26369_8_gram1_run0 0 0 4 7 (-114671920349500) true = box26369_8_gram1_right := by decide +kernel

private def box26369_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_8_gram2_run0 : Option (Grid 12) := box26369_8_gram2_run0Rows.map Grid.ofRows
private theorem box26369_8_gram2_run0_eq : (box26369_8_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_8_gram2_run0 := by decide +kernel

private theorem box26369_8_gram2_run : box26369_8_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_8_gram2_run0 :=
  box26369_8_gram2_run0_eq

private def box26369_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram2_run0 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box26369_8_gram2_left : Option (Grid 12) := box26369_8_gram2_leftRows.map Grid.ofRows
private theorem box26369_8_gram2_left_eq : splitChild? row26369Orientation.signs box26369_8_gram2_run0 0 0 0 7 (68451477373796) false = box26369_8_gram2_left := by decide +kernel

private def box26369_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram2_run0 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box26369_8_gram2_right : Option (Grid 12) := box26369_8_gram2_rightRows.map Grid.ofRows
private theorem box26369_8_gram2_right_eq : splitChild? row26369Orientation.signs box26369_8_gram2_run0 0 0 0 7 (68451477373796) true = box26369_8_gram2_right := by decide +kernel

private def box26369_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130))).map Grid.toRows)
private def box26369_8_gram3_run0 : Option (Grid 12) := box26369_8_gram3_run0Rows.map Grid.ofRows
private theorem box26369_8_gram3_run0_eq : (box26369_8_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130)) = box26369_8_gram3_run0 := by decide +kernel

private theorem box26369_8_gram3_run : box26369_8_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130) = box26369_8_gram3_run0 :=
  box26369_8_gram3_run0_eq

def box26369_8_gram3 : Tree 12 := .close 6 0x71a5a195a975759373407130
private theorem box26369_8_gram3_checked : box26369_8_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram3_run (by decide +kernel)

private def box26369_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_8_gram4_run0 : Option (Grid 12) := box26369_8_gram4_run0Rows.map Grid.ofRows
private theorem box26369_8_gram4_run0_eq : (box26369_8_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_8_gram4_run0 := by decide +kernel

private theorem box26369_8_gram4_run : box26369_8_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_8_gram4_run0 :=
  box26369_8_gram4_run0_eq

private def box26369_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram4_run0 0 0 4 7 (-158649141415129) false).map Grid.toRows)
private def box26369_8_gram4_left : Option (Grid 12) := box26369_8_gram4_leftRows.map Grid.ofRows
private theorem box26369_8_gram4_left_eq : splitChild? row26369Orientation.signs box26369_8_gram4_run0 0 0 4 7 (-158649141415129) false = box26369_8_gram4_left := by decide +kernel

private def box26369_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram4_run0 0 0 4 7 (-158649141415129) true).map Grid.toRows)
private def box26369_8_gram4_right : Option (Grid 12) := box26369_8_gram4_rightRows.map Grid.ofRows
private theorem box26369_8_gram4_right_eq : splitChild? row26369Orientation.signs box26369_8_gram4_run0 0 0 4 7 (-158649141415129) true = box26369_8_gram4_right := by decide +kernel

private def box26369_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_8_gram5_run0 : Option (Grid 12) := box26369_8_gram5_run0Rows.map Grid.ofRows
private theorem box26369_8_gram5_run0_eq : (box26369_8_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_8_gram5_run0 := by decide +kernel

private theorem box26369_8_gram5_run : box26369_8_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_8_gram5_run0 :=
  box26369_8_gram5_run0_eq

def box26369_8_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_8_gram5_checked : box26369_8_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram5_run (by decide +kernel)

private def box26369_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram4_right.bind (run row26369Orientation.signs 7 0x7042749042909270427070949074))).map Grid.toRows)
private def box26369_8_gram6_run0 : Option (Grid 12) := box26369_8_gram6_run0Rows.map Grid.ofRows
private theorem box26369_8_gram6_run0_eq : (box26369_8_gram4_right.bind (run row26369Orientation.signs 7 0x7042749042909270427070949074)) = box26369_8_gram6_run0 := by decide +kernel

private theorem box26369_8_gram6_run : box26369_8_gram4_right.bind (run row26369Orientation.signs 7 0x7042749042909270427070949074) = box26369_8_gram6_run0 :=
  box26369_8_gram6_run0_eq

def box26369_8_gram6 : Tree 12 := .close 7 0x7042749042909270427070949074
private theorem box26369_8_gram6_checked : box26369_8_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram6_run (by decide +kernel)

def box26369_8_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-158649141415129) box26369_8_gram5 box26369_8_gram6
private theorem box26369_8_gram4_checked : box26369_8_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram4_run box26369_8_gram4_left_eq box26369_8_gram4_right_eq box26369_8_gram5_checked box26369_8_gram6_checked

def box26369_8_gram2 : Tree 12 := .split 1 0x7340 0 7 (68451477373796) box26369_8_gram3 box26369_8_gram4
private theorem box26369_8_gram2_checked : box26369_8_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram2_run box26369_8_gram2_left_eq box26369_8_gram2_right_eq box26369_8_gram3_checked box26369_8_gram4_checked

private theorem box26369_8_gram7_run : box26369_8_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram1_right

private def box26369_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram1_right 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box26369_8_gram7_left : Option (Grid 12) := box26369_8_gram7_leftRows.map Grid.ofRows
private theorem box26369_8_gram7_left_eq : splitChild? row26369Orientation.signs box26369_8_gram1_right 0 0 0 7 (68451477373796) false = box26369_8_gram7_left := by decide +kernel

private def box26369_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram1_right 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box26369_8_gram7_right : Option (Grid 12) := box26369_8_gram7_rightRows.map Grid.ofRows
private theorem box26369_8_gram7_right_eq : splitChild? row26369Orientation.signs box26369_8_gram1_right 0 0 0 7 (68451477373796) true = box26369_8_gram7_right := by decide +kernel

private def box26369_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram7_left.bind (run row26369Orientation.signs 13 0x7320321021303210713021307320321042312130321032707340))).map Grid.toRows)
private def box26369_8_gram8_run0 : Option (Grid 12) := box26369_8_gram8_run0Rows.map Grid.ofRows
private theorem box26369_8_gram8_run0_eq : (box26369_8_gram7_left.bind (run row26369Orientation.signs 13 0x7320321021303210713021307320321042312130321032707340)) = box26369_8_gram8_run0 := by decide +kernel

private theorem box26369_8_gram8_run : box26369_8_gram7_left.bind (run row26369Orientation.signs 13 0x7320321021303210713021307320321042312130321032707340) = box26369_8_gram8_run0 :=
  box26369_8_gram8_run0_eq

private def box26369_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram8_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box26369_8_gram8_left : Option (Grid 12) := box26369_8_gram8_leftRows.map Grid.ofRows
private theorem box26369_8_gram8_left_eq : splitChild? row26369Orientation.signs box26369_8_gram8_run0 0 0 4 7 (-68451477373796) false = box26369_8_gram8_left := by decide +kernel

private def box26369_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram8_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box26369_8_gram8_right : Option (Grid 12) := box26369_8_gram8_rightRows.map Grid.ofRows
private theorem box26369_8_gram8_right_eq : splitChild? row26369Orientation.signs box26369_8_gram8_run0 0 0 4 7 (-68451477373796) true = box26369_8_gram8_right := by decide +kernel

private def box26369_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram8_left.bind (run row26369Orientation.signs 10 0x9072928182717041914071407410719492749074))).map Grid.toRows)
private def box26369_8_gram9_run0 : Option (Grid 12) := box26369_8_gram9_run0Rows.map Grid.ofRows
private theorem box26369_8_gram9_run0_eq : (box26369_8_gram8_left.bind (run row26369Orientation.signs 10 0x9072928182717041914071407410719492749074)) = box26369_8_gram9_run0 := by decide +kernel

private theorem box26369_8_gram9_run : box26369_8_gram8_left.bind (run row26369Orientation.signs 10 0x9072928182717041914071407410719492749074) = box26369_8_gram9_run0 :=
  box26369_8_gram9_run0_eq

def box26369_8_gram9 : Tree 12 := .close 10 0x9072928182717041914071407410719492749074
private theorem box26369_8_gram9_checked : box26369_8_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram9_run (by decide +kernel)

private def box26369_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram8_right.bind (run row26369Orientation.signs 32 0xa152a132a251a3212130a12052103210a387a087a376a19552939273807350739372917270627642714292414231a821762160214270327073402130a195917492838273703232707340))).map Grid.toRows)
private def box26369_8_gram10_run0 : Option (Grid 12) := box26369_8_gram10_run0Rows.map Grid.ofRows
private theorem box26369_8_gram10_run0_eq : (box26369_8_gram8_right.bind (run row26369Orientation.signs 32 0xa152a132a251a3212130a12052103210a387a087a376a19552939273807350739372917270627642714292414231a821762160214270327073402130a195917492838273703232707340)) = box26369_8_gram10_run0 := by decide +kernel

private def box26369_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram10_run0.bind (run row26369Orientation.signs 5 0xa152a132a251a3212130))).map Grid.toRows)
private def box26369_8_gram10_run32 : Option (Grid 12) := box26369_8_gram10_run32Rows.map Grid.ofRows
private theorem box26369_8_gram10_run32_eq : (box26369_8_gram10_run0.bind (run row26369Orientation.signs 5 0xa152a132a251a3212130)) = box26369_8_gram10_run32 := by decide +kernel

private theorem box26369_8_gram10_run : box26369_8_gram8_right.bind (run row26369Orientation.signs 37 0xa152a132a251a3212130a12052103210a387a087a376a19552939273807350739372917270627642714292414231a821762160214270327073402130a195917492838273703232707340) = box26369_8_gram10_run32 :=
  run_from_eq row26369Orientation.signs 32 5 0xa152a132a251a3212130a12052103210a387a087a376a19552939273807350739372917270627642714292414231a821762160214270327073402130a195917492838273703232707340 box26369_8_gram10_run0_eq (box26369_8_gram10_run32_eq)

def box26369_8_gram10 : Tree 12 := .close 37 0xa152a132a251a3212130a12052103210a387a087a376a19552939273807350739372917270627642714292414231a821762160214270327073402130a195917492838273703232707340
private theorem box26369_8_gram10_checked : box26369_8_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram10_run (by decide +kernel)

def box26369_8_gram8 : Tree 12 := .split 13 0x7320321021303210713021307320321042312130321032707340 4 7 (-68451477373796) box26369_8_gram9 box26369_8_gram10
private theorem box26369_8_gram8_checked : box26369_8_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram8_run box26369_8_gram8_left_eq box26369_8_gram8_right_eq box26369_8_gram9_checked box26369_8_gram10_checked

private def box26369_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram7_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_8_gram11_run0 : Option (Grid 12) := box26369_8_gram11_run0Rows.map Grid.ofRows
private theorem box26369_8_gram11_run0_eq : (box26369_8_gram7_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_8_gram11_run0 := by decide +kernel

private theorem box26369_8_gram11_run : box26369_8_gram7_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_8_gram11_run0 :=
  box26369_8_gram11_run0_eq

private def box26369_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram11_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box26369_8_gram11_left : Option (Grid 12) := box26369_8_gram11_leftRows.map Grid.ofRows
private theorem box26369_8_gram11_left_eq : splitChild? row26369Orientation.signs box26369_8_gram11_run0 0 0 4 7 (-68451477373796) false = box26369_8_gram11_left := by decide +kernel

private def box26369_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram11_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box26369_8_gram11_right : Option (Grid 12) := box26369_8_gram11_rightRows.map Grid.ofRows
private theorem box26369_8_gram11_right_eq : splitChild? row26369Orientation.signs box26369_8_gram11_run0 0 0 4 7 (-68451477373796) true = box26369_8_gram11_right := by decide +kernel

private theorem box26369_8_gram12_run : box26369_8_gram11_left.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram11_left :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram11_left

private def box26369_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram11_left 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box26369_8_gram12_left : Option (Grid 12) := box26369_8_gram12_leftRows.map Grid.ofRows
private theorem box26369_8_gram12_left_eq : splitChild? row26369Orientation.signs box26369_8_gram11_left 0 0 0 7 (91561698861648) false = box26369_8_gram12_left := by decide +kernel

private def box26369_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram11_left 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box26369_8_gram12_right : Option (Grid 12) := box26369_8_gram12_rightRows.map Grid.ofRows
private theorem box26369_8_gram12_right_eq : splitChild? row26369Orientation.signs box26369_8_gram11_left 0 0 0 7 (91561698861648) true = box26369_8_gram12_right := by decide +kernel

private def box26369_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram12_left.bind (run row26369Orientation.signs 9 0x907292819140213092749074427032707340))).map Grid.toRows)
private def box26369_8_gram13_run0 : Option (Grid 12) := box26369_8_gram13_run0Rows.map Grid.ofRows
private theorem box26369_8_gram13_run0_eq : (box26369_8_gram12_left.bind (run row26369Orientation.signs 9 0x907292819140213092749074427032707340)) = box26369_8_gram13_run0 := by decide +kernel

private theorem box26369_8_gram13_run : box26369_8_gram12_left.bind (run row26369Orientation.signs 9 0x907292819140213092749074427032707340) = box26369_8_gram13_run0 :=
  box26369_8_gram13_run0_eq

def box26369_8_gram13 : Tree 12 := .close 9 0x907292819140213092749074427032707340
private theorem box26369_8_gram13_checked : box26369_8_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram13_run (by decide +kernel)

private def box26369_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram12_right.bind (run row26369Orientation.signs 15 0x907474909072928382708093907292818270213080738271327073407140))).map Grid.toRows)
private def box26369_8_gram14_run0 : Option (Grid 12) := box26369_8_gram14_run0Rows.map Grid.ofRows
private theorem box26369_8_gram14_run0_eq : (box26369_8_gram12_right.bind (run row26369Orientation.signs 15 0x907474909072928382708093907292818270213080738271327073407140)) = box26369_8_gram14_run0 := by decide +kernel

private theorem box26369_8_gram14_run : box26369_8_gram12_right.bind (run row26369Orientation.signs 15 0x907474909072928382708093907292818270213080738271327073407140) = box26369_8_gram14_run0 :=
  box26369_8_gram14_run0_eq

def box26369_8_gram14 : Tree 12 := .close 15 0x907474909072928382708093907292818270213080738271327073407140
private theorem box26369_8_gram14_checked : box26369_8_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram14_run (by decide +kernel)

def box26369_8_gram12 : Tree 12 := .split 0 0x0 0 7 (91561698861648) box26369_8_gram13 box26369_8_gram14
private theorem box26369_8_gram12_checked : box26369_8_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram12_run box26369_8_gram12_left_eq box26369_8_gram12_right_eq box26369_8_gram13_checked box26369_8_gram14_checked

private def box26369_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram11_right.bind (run row26369Orientation.signs 10 0x3210213032108093907221309274427032707340))).map Grid.toRows)
private def box26369_8_gram15_run0 : Option (Grid 12) := box26369_8_gram15_run0Rows.map Grid.ofRows
private theorem box26369_8_gram15_run0_eq : (box26369_8_gram11_right.bind (run row26369Orientation.signs 10 0x3210213032108093907221309274427032707340)) = box26369_8_gram15_run0 := by decide +kernel

private theorem box26369_8_gram15_run : box26369_8_gram11_right.bind (run row26369Orientation.signs 10 0x3210213032108093907221309274427032707340) = box26369_8_gram15_run0 :=
  box26369_8_gram15_run0_eq

private def box26369_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram15_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box26369_8_gram15_left : Option (Grid 12) := box26369_8_gram15_leftRows.map Grid.ofRows
private theorem box26369_8_gram15_left_eq : splitChild? row26369Orientation.signs box26369_8_gram15_run0 0 0 0 7 (91561698861648) false = box26369_8_gram15_left := by decide +kernel

private def box26369_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram15_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box26369_8_gram15_right : Option (Grid 12) := box26369_8_gram15_rightRows.map Grid.ofRows
private theorem box26369_8_gram15_right_eq : splitChild? row26369Orientation.signs box26369_8_gram15_run0 0 0 0 7 (91561698861648) true = box26369_8_gram15_right := by decide +kernel

private def box26369_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram15_left.bind (run row26369Orientation.signs 32 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a9538043a3729072a951a821847091409230913021307320a1203210a387a087a195804391729072a821847082709230213091748043907282718470327073407140))).map Grid.toRows)
private def box26369_8_gram16_run0 : Option (Grid 12) := box26369_8_gram16_run0Rows.map Grid.ofRows
private theorem box26369_8_gram16_run0_eq : (box26369_8_gram15_left.bind (run row26369Orientation.signs 32 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a9538043a3729072a951a821847091409230913021307320a1203210a387a087a195804391729072a821847082709230213091748043907282718470327073407140)) = box26369_8_gram16_run0 := by decide +kernel

private def box26369_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram16_run0.bind (run row26369Orientation.signs 22 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a953))).map Grid.toRows)
private def box26369_8_gram16_run32 : Option (Grid 12) := box26369_8_gram16_run32Rows.map Grid.ofRows
private theorem box26369_8_gram16_run32_eq : (box26369_8_gram16_run0.bind (run row26369Orientation.signs 22 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a953)) = box26369_8_gram16_run32 := by decide +kernel

private theorem box26369_8_gram16_run : box26369_8_gram15_left.bind (run row26369Orientation.signs 54 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a9538043a3729072a951a821847091409230913021307320a1203210a387a087a195804391729072a821847082709230213091748043907282718470327073407140) = box26369_8_gram16_run32 :=
  run_from_eq row26369Orientation.signs 32 22 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a9538043a3729072a951a821847091409230913021307320a1203210a387a087a195804391729072a821847082709230213091748043907282718470327073407140 box26369_8_gram16_run0_eq (box26369_8_gram16_run32_eq)

def box26369_8_gram16 : Tree 12 := .close 54 0x9053904393a253a2a93232a150a1a951a231a32152a09140a120a21052103210a097a387a087a1955093a9538043a3729072a951a821847091409230913021307320a1203210a387a087a195804391729072a821847082709230213091748043907282718470327073407140
private theorem box26369_8_gram16_checked : box26369_8_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram16_run (by decide +kernel)

private def box26369_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram15_right.bind (run row26369Orientation.signs 32 0xa18771a5a195a9828271a9517541a82182709140a18771a5a1958093a982a1829072a821827091409230913021303210804390728470213092748043754184704270327073407140))).map Grid.toRows)
private def box26369_8_gram17_run0 : Option (Grid 12) := box26369_8_gram17_run0Rows.map Grid.ofRows
private theorem box26369_8_gram17_run0_eq : (box26369_8_gram15_right.bind (run row26369Orientation.signs 32 0xa18771a5a195a9828271a9517541a82182709140a18771a5a1958093a982a1829072a821827091409230913021303210804390728470213092748043754184704270327073407140)) = box26369_8_gram17_run0 := by decide +kernel

private def box26369_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram17_run0.bind (run row26369Orientation.signs 4 0xa18771a5a195a982))).map Grid.toRows)
private def box26369_8_gram17_run32 : Option (Grid 12) := box26369_8_gram17_run32Rows.map Grid.ofRows
private theorem box26369_8_gram17_run32_eq : (box26369_8_gram17_run0.bind (run row26369Orientation.signs 4 0xa18771a5a195a982)) = box26369_8_gram17_run32 := by decide +kernel

private theorem box26369_8_gram17_run : box26369_8_gram15_right.bind (run row26369Orientation.signs 36 0xa18771a5a195a9828271a9517541a82182709140a18771a5a1958093a982a1829072a821827091409230913021303210804390728470213092748043754184704270327073407140) = box26369_8_gram17_run32 :=
  run_from_eq row26369Orientation.signs 32 4 0xa18771a5a195a9828271a9517541a82182709140a18771a5a1958093a982a1829072a821827091409230913021303210804390728470213092748043754184704270327073407140 box26369_8_gram17_run0_eq (box26369_8_gram17_run32_eq)

def box26369_8_gram17 : Tree 12 := .close 36 0xa18771a5a195a9828271a9517541a82182709140a18771a5a1958093a982a1829072a821827091409230913021303210804390728470213092748043754184704270327073407140
private theorem box26369_8_gram17_checked : box26369_8_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram17_run (by decide +kernel)

def box26369_8_gram15 : Tree 12 := .split 10 0x3210213032108093907221309274427032707340 0 7 (91561698861648) box26369_8_gram16 box26369_8_gram17
private theorem box26369_8_gram15_checked : box26369_8_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram15_run box26369_8_gram15_left_eq box26369_8_gram15_right_eq box26369_8_gram16_checked box26369_8_gram17_checked

def box26369_8_gram11 : Tree 12 := .split 1 0x7130 4 7 (-68451477373796) box26369_8_gram12 box26369_8_gram15
private theorem box26369_8_gram11_checked : box26369_8_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram11_run box26369_8_gram11_left_eq box26369_8_gram11_right_eq box26369_8_gram12_checked box26369_8_gram15_checked

def box26369_8_gram7 : Tree 12 := .split 0 0x0 0 7 (68451477373796) box26369_8_gram8 box26369_8_gram11
private theorem box26369_8_gram7_checked : box26369_8_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram7_run box26369_8_gram7_left_eq box26369_8_gram7_right_eq box26369_8_gram8_checked box26369_8_gram11_checked

def box26369_8_gram1 : Tree 12 := .split 1 0x7340 4 7 (-114671920349500) box26369_8_gram2 box26369_8_gram7
private theorem box26369_8_gram1_checked : box26369_8_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram1_run box26369_8_gram1_left_eq box26369_8_gram1_right_eq box26369_8_gram2_checked box26369_8_gram7_checked

private theorem box26369_8_gram18_run : box26369_8_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram0_right

private def box26369_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram0_right 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box26369_8_gram18_left : Option (Grid 12) := box26369_8_gram18_leftRows.map Grid.ofRows
private theorem box26369_8_gram18_left_eq : splitChild? row26369Orientation.signs box26369_8_gram0_right 0 0 4 7 (-114671920349500) false = box26369_8_gram18_left := by decide +kernel

private def box26369_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram0_right 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box26369_8_gram18_right : Option (Grid 12) := box26369_8_gram18_rightRows.map Grid.ofRows
private theorem box26369_8_gram18_right_eq : splitChild? row26369Orientation.signs box26369_8_gram0_right 0 0 4 7 (-114671920349500) true = box26369_8_gram18_right := by decide +kernel

private theorem box26369_8_gram19_run : box26369_8_gram18_left.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram18_left :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram18_left

private def box26369_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram18_left 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box26369_8_gram19_left : Option (Grid 12) := box26369_8_gram19_leftRows.map Grid.ofRows
private theorem box26369_8_gram19_left_eq : splitChild? row26369Orientation.signs box26369_8_gram18_left 0 0 0 7 (160892363325204) false = box26369_8_gram19_left := by decide +kernel

private def box26369_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram18_left 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box26369_8_gram19_right : Option (Grid 12) := box26369_8_gram19_rightRows.map Grid.ofRows
private theorem box26369_8_gram19_right_eq : splitChild? row26369Orientation.signs box26369_8_gram18_left 0 0 0 7 (160892363325204) true = box26369_8_gram19_right := by decide +kernel

private theorem box26369_8_gram20_run : box26369_8_gram19_left.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram19_left :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram19_left

private def box26369_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram19_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box26369_8_gram20_left : Option (Grid 12) := box26369_8_gram20_leftRows.map Grid.ofRows
private theorem box26369_8_gram20_left_eq : splitChild? row26369Orientation.signs box26369_8_gram19_left 0 0 4 7 (-160892363325204) false = box26369_8_gram20_left := by decide +kernel

private def box26369_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram19_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box26369_8_gram20_right : Option (Grid 12) := box26369_8_gram20_rightRows.map Grid.ofRows
private theorem box26369_8_gram20_right_eq : splitChild? row26369Orientation.signs box26369_8_gram19_left 0 0 4 7 (-160892363325204) true = box26369_8_gram20_right := by decide +kernel

private def box26369_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_8_gram21_run0 : Option (Grid 12) := box26369_8_gram21_run0Rows.map Grid.ofRows
private theorem box26369_8_gram21_run0_eq : (box26369_8_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_8_gram21_run0 := by decide +kernel

private theorem box26369_8_gram21_run : box26369_8_gram20_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_8_gram21_run0 :=
  box26369_8_gram21_run0_eq

def box26369_8_gram21 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_8_gram21_checked : box26369_8_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram21_run (by decide +kernel)

private theorem box26369_8_gram22_run : box26369_8_gram20_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram20_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram20_right

private def box26369_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram20_right 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box26369_8_gram22_left : Option (Grid 12) := box26369_8_gram22_leftRows.map Grid.ofRows
private theorem box26369_8_gram22_left_eq : splitChild? row26369Orientation.signs box26369_8_gram20_right 0 0 0 7 (137782141837352) false = box26369_8_gram22_left := by decide +kernel

private def box26369_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram20_right 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box26369_8_gram22_right : Option (Grid 12) := box26369_8_gram22_rightRows.map Grid.ofRows
private theorem box26369_8_gram22_right_eq : splitChild? row26369Orientation.signs box26369_8_gram20_right 0 0 0 7 (137782141837352) true = box26369_8_gram22_right := by decide +kernel

private def box26369_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box26369_8_gram23_run0 : Option (Grid 12) := box26369_8_gram23_run0Rows.map Grid.ofRows
private theorem box26369_8_gram23_run0_eq : (box26369_8_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270)) = box26369_8_gram23_run0 := by decide +kernel

private theorem box26369_8_gram23_run : box26369_8_gram22_left.bind (run row26369Orientation.signs 3 0x907292744270) = box26369_8_gram23_run0 :=
  box26369_8_gram23_run0_eq

private def box26369_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram23_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box26369_8_gram23_left : Option (Grid 12) := box26369_8_gram23_leftRows.map Grid.ofRows
private theorem box26369_8_gram23_left_eq : splitChild? row26369Orientation.signs box26369_8_gram23_run0 0 0 4 7 (-137782141837352) false = box26369_8_gram23_left := by decide +kernel

private def box26369_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram23_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box26369_8_gram23_right : Option (Grid 12) := box26369_8_gram23_rightRows.map Grid.ofRows
private theorem box26369_8_gram23_right_eq : splitChild? row26369Orientation.signs box26369_8_gram23_run0 0 0 4 7 (-137782141837352) true = box26369_8_gram23_right := by decide +kernel

private def box26369_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340))).map Grid.toRows)
private def box26369_8_gram24_run0 : Option (Grid 12) := box26369_8_gram24_run0Rows.map Grid.ofRows
private theorem box26369_8_gram24_run0_eq : (box26369_8_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340)) = box26369_8_gram24_run0 := by decide +kernel

private theorem box26369_8_gram24_run : box26369_8_gram23_left.bind (run row26369Orientation.signs 5 0x20949074927332707340) = box26369_8_gram24_run0 :=
  box26369_8_gram24_run0_eq

def box26369_8_gram24 : Tree 12 := .close 5 0x20949074927332707340
private theorem box26369_8_gram24_checked : box26369_8_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram24_run (by decide +kernel)

private def box26369_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram23_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_8_gram25_run0 : Option (Grid 12) := box26369_8_gram25_run0Rows.map Grid.ofRows
private theorem box26369_8_gram25_run0_eq : (box26369_8_gram23_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_8_gram25_run0 := by decide +kernel

private theorem box26369_8_gram25_run : box26369_8_gram23_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_8_gram25_run0 :=
  box26369_8_gram25_run0_eq

def box26369_8_gram25 : Tree 12 := .close 2 0x70949074
private theorem box26369_8_gram25_checked : box26369_8_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram25_run (by decide +kernel)

def box26369_8_gram23 : Tree 12 := .split 3 0x907292744270 4 7 (-137782141837352) box26369_8_gram24 box26369_8_gram25
private theorem box26369_8_gram23_checked : box26369_8_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram23_run box26369_8_gram23_left_eq box26369_8_gram23_right_eq box26369_8_gram24_checked box26369_8_gram25_checked

private def box26369_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340))).map Grid.toRows)
private def box26369_8_gram26_run0 : Option (Grid 12) := box26369_8_gram26_run0Rows.map Grid.ofRows
private theorem box26369_8_gram26_run0_eq : (box26369_8_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340)) = box26369_8_gram26_run0 := by decide +kernel

private theorem box26369_8_gram26_run : box26369_8_gram22_right.bind (run row26369Orientation.signs 7 0x7620607276949640908380737340) = box26369_8_gram26_run0 :=
  box26369_8_gram26_run0_eq

private def box26369_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram26_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box26369_8_gram26_left : Option (Grid 12) := box26369_8_gram26_leftRows.map Grid.ofRows
private theorem box26369_8_gram26_left_eq : splitChild? row26369Orientation.signs box26369_8_gram26_run0 0 0 4 7 (-137782141837352) false = box26369_8_gram26_left := by decide +kernel

private def box26369_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram26_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box26369_8_gram26_right : Option (Grid 12) := box26369_8_gram26_rightRows.map Grid.ofRows
private theorem box26369_8_gram26_right_eq : splitChild? row26369Orientation.signs box26369_8_gram26_run0 0 0 4 7 (-137782141837352) true = box26369_8_gram26_right := by decide +kernel

private def box26369_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram26_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640))).map Grid.toRows)
private def box26369_8_gram27_run0 : Option (Grid 12) := box26369_8_gram27_run0Rows.map Grid.ofRows
private theorem box26369_8_gram27_run0_eq : (box26369_8_gram26_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640)) = box26369_8_gram27_run0 := by decide +kernel

private theorem box26369_8_gram27_run : box26369_8_gram26_left.bind (run row26369Orientation.signs 6 0x907676946094967490747640) = box26369_8_gram27_run0 :=
  box26369_8_gram27_run0_eq

def box26369_8_gram27 : Tree 12 := .close 6 0x907676946094967490747640
private theorem box26369_8_gram27_checked : box26369_8_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram27_run (by decide +kernel)

private def box26369_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640))).map Grid.toRows)
private def box26369_8_gram28_run0 : Option (Grid 12) := box26369_8_gram28_run0Rows.map Grid.ofRows
private theorem box26369_8_gram28_run0_eq : (box26369_8_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640)) = box26369_8_gram28_run0 := by decide +kernel

private theorem box26369_8_gram28_run : box26369_8_gram26_right.bind (run row26369Orientation.signs 3 0x976496707640) = box26369_8_gram28_run0 :=
  box26369_8_gram28_run0_eq

def box26369_8_gram28 : Tree 12 := .close 3 0x976496707640
private theorem box26369_8_gram28_checked : box26369_8_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram28_run (by decide +kernel)

def box26369_8_gram26 : Tree 12 := .split 7 0x7620607276949640908380737340 4 7 (-137782141837352) box26369_8_gram27 box26369_8_gram28
private theorem box26369_8_gram26_checked : box26369_8_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram26_run box26369_8_gram26_left_eq box26369_8_gram26_right_eq box26369_8_gram27_checked box26369_8_gram28_checked

def box26369_8_gram22 : Tree 12 := .split 0 0x0 0 7 (137782141837352) box26369_8_gram23 box26369_8_gram26
private theorem box26369_8_gram22_checked : box26369_8_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram22_run box26369_8_gram22_left_eq box26369_8_gram22_right_eq box26369_8_gram23_checked box26369_8_gram26_checked

def box26369_8_gram20 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box26369_8_gram21 box26369_8_gram22
private theorem box26369_8_gram20_checked : box26369_8_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram20_run box26369_8_gram20_left_eq box26369_8_gram20_right_eq box26369_8_gram21_checked box26369_8_gram22_checked

private def box26369_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320))).map Grid.toRows)
private def box26369_8_gram29_run0 : Option (Grid 12) := box26369_8_gram29_run0Rows.map Grid.ofRows
private theorem box26369_8_gram29_run0_eq : (box26369_8_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320)) = box26369_8_gram29_run0 := by decide +kernel

private theorem box26369_8_gram29_run : box26369_8_gram19_right.bind (run row26369Orientation.signs 4 0x9640908380747320) = box26369_8_gram29_run0 :=
  box26369_8_gram29_run0_eq

private def box26369_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram29_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box26369_8_gram29_left : Option (Grid 12) := box26369_8_gram29_leftRows.map Grid.ofRows
private theorem box26369_8_gram29_left_eq : splitChild? row26369Orientation.signs box26369_8_gram29_run0 0 0 4 7 (-160892363325204) false = box26369_8_gram29_left := by decide +kernel

private def box26369_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram29_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box26369_8_gram29_right : Option (Grid 12) := box26369_8_gram29_rightRows.map Grid.ofRows
private theorem box26369_8_gram29_right_eq : splitChild? row26369Orientation.signs box26369_8_gram29_run0 0 0 4 7 (-160892363325204) true = box26369_8_gram29_right := by decide +kernel

private def box26369_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram29_left.bind (run row26369Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26369_8_gram30_run0 : Option (Grid 12) := box26369_8_gram30_run0Rows.map Grid.ofRows
private theorem box26369_8_gram30_run0_eq : (box26369_8_gram29_left.bind (run row26369Orientation.signs 1 0x8074)) = box26369_8_gram30_run0 := by decide +kernel

private theorem box26369_8_gram30_run : box26369_8_gram29_left.bind (run row26369Orientation.signs 1 0x8074) = box26369_8_gram30_run0 :=
  box26369_8_gram30_run0_eq

def box26369_8_gram30 : Tree 12 := .close 1 0x8074
private theorem box26369_8_gram30_checked : box26369_8_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram30_run (by decide +kernel)

private def box26369_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram29_right.bind (run row26369Orientation.signs 2 0x60727694))).map Grid.toRows)
private def box26369_8_gram31_run0 : Option (Grid 12) := box26369_8_gram31_run0Rows.map Grid.ofRows
private theorem box26369_8_gram31_run0_eq : (box26369_8_gram29_right.bind (run row26369Orientation.signs 2 0x60727694)) = box26369_8_gram31_run0 := by decide +kernel

private theorem box26369_8_gram31_run : box26369_8_gram29_right.bind (run row26369Orientation.signs 2 0x60727694) = box26369_8_gram31_run0 :=
  box26369_8_gram31_run0_eq

private def box26369_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram31_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box26369_8_gram31_left : Option (Grid 12) := box26369_8_gram31_leftRows.map Grid.ofRows
private theorem box26369_8_gram31_left_eq : splitChild? row26369Orientation.signs box26369_8_gram31_run0 0 0 0 7 (184002584813056) false = box26369_8_gram31_left := by decide +kernel

private def box26369_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram31_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box26369_8_gram31_right : Option (Grid 12) := box26369_8_gram31_rightRows.map Grid.ofRows
private theorem box26369_8_gram31_right_eq : splitChild? row26369Orientation.signs box26369_8_gram31_run0 0 0 0 7 (184002584813056) true = box26369_8_gram31_right := by decide +kernel

private def box26369_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram31_left.bind (run row26369Orientation.signs 20 0x60988697609776949674809390727642426096409240429792839083807360728270327073407620))).map Grid.toRows)
private def box26369_8_gram32_run0 : Option (Grid 12) := box26369_8_gram32_run0Rows.map Grid.ofRows
private theorem box26369_8_gram32_run0_eq : (box26369_8_gram31_left.bind (run row26369Orientation.signs 20 0x60988697609776949674809390727642426096409240429792839083807360728270327073407620)) = box26369_8_gram32_run0 := by decide +kernel

private theorem box26369_8_gram32_run : box26369_8_gram31_left.bind (run row26369Orientation.signs 20 0x60988697609776949674809390727642426096409240429792839083807360728270327073407620) = box26369_8_gram32_run0 :=
  box26369_8_gram32_run0_eq

def box26369_8_gram32 : Tree 12 := .close 20 0x60988697609776949674809390727642426096409240429792839083807360728270327073407620
private theorem box26369_8_gram32_checked : box26369_8_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram32_run (by decide +kernel)

private def box26369_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320))).map Grid.toRows)
private def box26369_8_gram33_run0 : Option (Grid 12) := box26369_8_gram33_run0Rows.map Grid.ofRows
private theorem box26369_8_gram33_run0_eq : (box26369_8_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320)) = box26369_8_gram33_run0 := by decide +kernel

private theorem box26369_8_gram33_run : box26369_8_gram31_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320) = box26369_8_gram33_run0 :=
  box26369_8_gram33_run0_eq

def box26369_8_gram33 : Tree 12 := .close 7 0x4120429792838273327073407320
private theorem box26369_8_gram33_checked : box26369_8_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram33_run (by decide +kernel)

def box26369_8_gram31 : Tree 12 := .split 2 0x60727694 0 7 (184002584813056) box26369_8_gram32 box26369_8_gram33
private theorem box26369_8_gram31_checked : box26369_8_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram31_run box26369_8_gram31_left_eq box26369_8_gram31_right_eq box26369_8_gram32_checked box26369_8_gram33_checked

def box26369_8_gram29 : Tree 12 := .split 4 0x9640908380747320 4 7 (-160892363325204) box26369_8_gram30 box26369_8_gram31
private theorem box26369_8_gram29_checked : box26369_8_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram29_run box26369_8_gram29_left_eq box26369_8_gram29_right_eq box26369_8_gram30_checked box26369_8_gram31_checked

def box26369_8_gram19 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box26369_8_gram20 box26369_8_gram29
private theorem box26369_8_gram19_checked : box26369_8_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram19_run box26369_8_gram19_left_eq box26369_8_gram19_right_eq box26369_8_gram20_checked box26369_8_gram29_checked

private theorem box26369_8_gram34_run : box26369_8_gram18_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram18_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram18_right

private def box26369_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram18_right 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box26369_8_gram34_left : Option (Grid 12) := box26369_8_gram34_leftRows.map Grid.ofRows
private theorem box26369_8_gram34_left_eq : splitChild? row26369Orientation.signs box26369_8_gram18_right 0 0 0 7 (160892363325204) false = box26369_8_gram34_left := by decide +kernel

private def box26369_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram18_right 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box26369_8_gram34_right : Option (Grid 12) := box26369_8_gram34_rightRows.map Grid.ofRows
private theorem box26369_8_gram34_right_eq : splitChild? row26369Orientation.signs box26369_8_gram18_right 0 0 0 7 (160892363325204) true = box26369_8_gram34_right := by decide +kernel

private def box26369_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram34_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_8_gram35_run0 : Option (Grid 12) := box26369_8_gram35_run0Rows.map Grid.ofRows
private theorem box26369_8_gram35_run0_eq : (box26369_8_gram34_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_8_gram35_run0 := by decide +kernel

private theorem box26369_8_gram35_run : box26369_8_gram34_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_8_gram35_run0 :=
  box26369_8_gram35_run0_eq

private def box26369_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram35_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box26369_8_gram35_left : Option (Grid 12) := box26369_8_gram35_leftRows.map Grid.ofRows
private theorem box26369_8_gram35_left_eq : splitChild? row26369Orientation.signs box26369_8_gram35_run0 0 0 4 7 (-68451477373796) false = box26369_8_gram35_left := by decide +kernel

private def box26369_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram35_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box26369_8_gram35_right : Option (Grid 12) := box26369_8_gram35_rightRows.map Grid.ofRows
private theorem box26369_8_gram35_right_eq : splitChild? row26369Orientation.signs box26369_8_gram35_run0 0 0 4 7 (-68451477373796) true = box26369_8_gram35_right := by decide +kernel

private def box26369_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram35_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_8_gram36_run0 : Option (Grid 12) := box26369_8_gram36_run0Rows.map Grid.ofRows
private theorem box26369_8_gram36_run0_eq : (box26369_8_gram35_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_8_gram36_run0 := by decide +kernel

private theorem box26369_8_gram36_run : box26369_8_gram35_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_8_gram36_run0 :=
  box26369_8_gram36_run0_eq

private def box26369_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram36_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box26369_8_gram36_left : Option (Grid 12) := box26369_8_gram36_leftRows.map Grid.ofRows
private theorem box26369_8_gram36_left_eq : splitChild? row26369Orientation.signs box26369_8_gram36_run0 0 0 0 7 (137782141837352) false = box26369_8_gram36_left := by decide +kernel

private def box26369_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram36_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box26369_8_gram36_right : Option (Grid 12) := box26369_8_gram36_rightRows.map Grid.ofRows
private theorem box26369_8_gram36_right_eq : splitChild? row26369Orientation.signs box26369_8_gram36_run0 0 0 0 7 (137782141837352) true = box26369_8_gram36_right := by decide +kernel

private def box26369_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram36_left.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_8_gram37_run0 : Option (Grid 12) := box26369_8_gram37_run0Rows.map Grid.ofRows
private theorem box26369_8_gram37_run0_eq : (box26369_8_gram36_left.bind (run row26369Orientation.signs 1 0x9072)) = box26369_8_gram37_run0 := by decide +kernel

private theorem box26369_8_gram37_run : box26369_8_gram36_left.bind (run row26369Orientation.signs 1 0x9072) = box26369_8_gram37_run0 :=
  box26369_8_gram37_run0_eq

private def box26369_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram37_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26369_8_gram37_left : Option (Grid 12) := box26369_8_gram37_leftRows.map Grid.ofRows
private theorem box26369_8_gram37_left_eq : splitChild? row26369Orientation.signs box26369_8_gram37_run0 0 0 4 7 (-91561698861648) false = box26369_8_gram37_left := by decide +kernel

private def box26369_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram37_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26369_8_gram37_right : Option (Grid 12) := box26369_8_gram37_rightRows.map Grid.ofRows
private theorem box26369_8_gram37_right_eq : splitChild? row26369Orientation.signs box26369_8_gram37_run0 0 0 4 7 (-91561698861648) true = box26369_8_gram37_right := by decide +kernel

private def box26369_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram37_left.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_8_gram38_run0 : Option (Grid 12) := box26369_8_gram38_run0Rows.map Grid.ofRows
private theorem box26369_8_gram38_run0_eq : (box26369_8_gram37_left.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_8_gram38_run0 := by decide +kernel

private theorem box26369_8_gram38_run : box26369_8_gram37_left.bind (run row26369Orientation.signs 2 0x70949074) = box26369_8_gram38_run0 :=
  box26369_8_gram38_run0_eq

def box26369_8_gram38 : Tree 12 := .close 2 0x70949074
private theorem box26369_8_gram38_checked : box26369_8_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram38_run (by decide +kernel)

private def box26369_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram37_right.bind (run row26369Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box26369_8_gram39_run0 : Option (Grid 12) := box26369_8_gram39_run0Rows.map Grid.ofRows
private theorem box26369_8_gram39_run0_eq : (box26369_8_gram37_right.bind (run row26369Orientation.signs 5 0x40979074907292744270)) = box26369_8_gram39_run0 := by decide +kernel

private theorem box26369_8_gram39_run : box26369_8_gram37_right.bind (run row26369Orientation.signs 5 0x40979074907292744270) = box26369_8_gram39_run0 :=
  box26369_8_gram39_run0_eq

def box26369_8_gram39 : Tree 12 := .close 5 0x40979074907292744270
private theorem box26369_8_gram39_checked : box26369_8_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram39_run (by decide +kernel)

def box26369_8_gram37 : Tree 12 := .split 1 0x9072 4 7 (-91561698861648) box26369_8_gram38 box26369_8_gram39
private theorem box26369_8_gram37_checked : box26369_8_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram37_run box26369_8_gram37_left_eq box26369_8_gram37_right_eq box26369_8_gram38_checked box26369_8_gram39_checked

private theorem box26369_8_gram40_run : box26369_8_gram36_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram36_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram36_right

private def box26369_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram36_right 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26369_8_gram40_left : Option (Grid 12) := box26369_8_gram40_leftRows.map Grid.ofRows
private theorem box26369_8_gram40_left_eq : splitChild? row26369Orientation.signs box26369_8_gram36_right 0 0 4 7 (-91561698861648) false = box26369_8_gram40_left := by decide +kernel

private def box26369_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram36_right 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26369_8_gram40_right : Option (Grid 12) := box26369_8_gram40_rightRows.map Grid.ofRows
private theorem box26369_8_gram40_right_eq : splitChild? row26369Orientation.signs box26369_8_gram36_right 0 0 4 7 (-91561698861648) true = box26369_8_gram40_right := by decide +kernel

private def box26369_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram40_left.bind (run row26369Orientation.signs 10 0x4097908770949074809390729283827332707340))).map Grid.toRows)
private def box26369_8_gram41_run0 : Option (Grid 12) := box26369_8_gram41_run0Rows.map Grid.ofRows
private theorem box26369_8_gram41_run0_eq : (box26369_8_gram40_left.bind (run row26369Orientation.signs 10 0x4097908770949074809390729283827332707340)) = box26369_8_gram41_run0 := by decide +kernel

private theorem box26369_8_gram41_run : box26369_8_gram40_left.bind (run row26369Orientation.signs 10 0x4097908770949074809390729283827332707340) = box26369_8_gram41_run0 :=
  box26369_8_gram41_run0_eq

def box26369_8_gram41 : Tree 12 := .close 10 0x4097908770949074809390729283827332707340
private theorem box26369_8_gram41_checked : box26369_8_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram41_run (by decide +kernel)

private def box26369_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram40_right.bind (run row26369Orientation.signs 32 0xa953a982a382a832a9519280827093409140983091308097a395a195a37490748093a1829072a932a497a387a876a374217492838273827176214270327073407140))).map Grid.toRows)
private def box26369_8_gram42_run0 : Option (Grid 12) := box26369_8_gram42_run0Rows.map Grid.ofRows
private theorem box26369_8_gram42_run0_eq : (box26369_8_gram40_right.bind (run row26369Orientation.signs 32 0xa953a982a382a832a9519280827093409140983091308097a395a195a37490748093a1829072a932a497a387a876a374217492838273827176214270327073407140)) = box26369_8_gram42_run0 := by decide +kernel

private def box26369_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram42_run0.bind (run row26369Orientation.signs 1 0xa953))).map Grid.toRows)
private def box26369_8_gram42_run32 : Option (Grid 12) := box26369_8_gram42_run32Rows.map Grid.ofRows
private theorem box26369_8_gram42_run32_eq : (box26369_8_gram42_run0.bind (run row26369Orientation.signs 1 0xa953)) = box26369_8_gram42_run32 := by decide +kernel

private theorem box26369_8_gram42_run : box26369_8_gram40_right.bind (run row26369Orientation.signs 33 0xa953a982a382a832a9519280827093409140983091308097a395a195a37490748093a1829072a932a497a387a876a374217492838273827176214270327073407140) = box26369_8_gram42_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0xa953a982a382a832a9519280827093409140983091308097a395a195a37490748093a1829072a932a497a387a876a374217492838273827176214270327073407140 box26369_8_gram42_run0_eq (box26369_8_gram42_run32_eq)

def box26369_8_gram42 : Tree 12 := .close 33 0xa953a982a382a832a9519280827093409140983091308097a395a195a37490748093a1829072a932a497a387a876a374217492838273827176214270327073407140
private theorem box26369_8_gram42_checked : box26369_8_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram42_run (by decide +kernel)

def box26369_8_gram40 : Tree 12 := .split 0 0x0 4 7 (-91561698861648) box26369_8_gram41 box26369_8_gram42
private theorem box26369_8_gram40_checked : box26369_8_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram40_run box26369_8_gram40_left_eq box26369_8_gram40_right_eq box26369_8_gram41_checked box26369_8_gram42_checked

def box26369_8_gram36 : Tree 12 := .split 1 0xa497 0 7 (137782141837352) box26369_8_gram37 box26369_8_gram40
private theorem box26369_8_gram36_checked : box26369_8_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram36_run box26369_8_gram36_left_eq box26369_8_gram36_right_eq box26369_8_gram37_checked box26369_8_gram40_checked

private theorem box26369_8_gram43_run : box26369_8_gram35_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram35_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram35_right

private def box26369_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram35_right 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box26369_8_gram43_left : Option (Grid 12) := box26369_8_gram43_leftRows.map Grid.ofRows
private theorem box26369_8_gram43_left_eq : splitChild? row26369Orientation.signs box26369_8_gram35_right 0 0 0 7 (137782141837352) false = box26369_8_gram43_left := by decide +kernel

private def box26369_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram35_right 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box26369_8_gram43_right : Option (Grid 12) := box26369_8_gram43_rightRows.map Grid.ofRows
private theorem box26369_8_gram43_right_eq : splitChild? row26369Orientation.signs box26369_8_gram35_right 0 0 0 7 (137782141837352) true = box26369_8_gram43_right := by decide +kernel

private def box26369_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram43_left.bind (run row26369Orientation.signs 27 0xa18771a5a195a9829281a951a8218270914091a5a1958093a982a1829072928082709130213080939072927475414270327073407140))).map Grid.toRows)
private def box26369_8_gram44_run0 : Option (Grid 12) := box26369_8_gram44_run0Rows.map Grid.ofRows
private theorem box26369_8_gram44_run0_eq : (box26369_8_gram43_left.bind (run row26369Orientation.signs 27 0xa18771a5a195a9829281a951a8218270914091a5a1958093a982a1829072928082709130213080939072927475414270327073407140)) = box26369_8_gram44_run0 := by decide +kernel

private theorem box26369_8_gram44_run : box26369_8_gram43_left.bind (run row26369Orientation.signs 27 0xa18771a5a195a9829281a951a8218270914091a5a1958093a982a1829072928082709130213080939072927475414270327073407140) = box26369_8_gram44_run0 :=
  box26369_8_gram44_run0_eq

def box26369_8_gram44 : Tree 12 := .close 27 0xa18771a5a195a9829281a951a8218270914091a5a1958093a982a1829072928082709130213080939072927475414270327073407140
private theorem box26369_8_gram44_checked : box26369_8_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram44_run (by decide +kernel)

private def box26369_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram43_right.bind (run row26369Orientation.signs 21 0xa097a093a953a951a321a387a187a087a821a195a9822180827091308093907292744270327073407140))).map Grid.toRows)
private def box26369_8_gram45_run0 : Option (Grid 12) := box26369_8_gram45_run0Rows.map Grid.ofRows
private theorem box26369_8_gram45_run0_eq : (box26369_8_gram43_right.bind (run row26369Orientation.signs 21 0xa097a093a953a951a321a387a187a087a821a195a9822180827091308093907292744270327073407140)) = box26369_8_gram45_run0 := by decide +kernel

private theorem box26369_8_gram45_run : box26369_8_gram43_right.bind (run row26369Orientation.signs 21 0xa097a093a953a951a321a387a187a087a821a195a9822180827091308093907292744270327073407140) = box26369_8_gram45_run0 :=
  box26369_8_gram45_run0_eq

def box26369_8_gram45 : Tree 12 := .close 21 0xa097a093a953a951a321a387a187a087a821a195a9822180827091308093907292744270327073407140
private theorem box26369_8_gram45_checked : box26369_8_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram45_run (by decide +kernel)

def box26369_8_gram43 : Tree 12 := .split 0 0x0 0 7 (137782141837352) box26369_8_gram44 box26369_8_gram45
private theorem box26369_8_gram43_checked : box26369_8_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram43_run box26369_8_gram43_left_eq box26369_8_gram43_right_eq box26369_8_gram44_checked box26369_8_gram45_checked

def box26369_8_gram35 : Tree 12 := .split 1 0x7130 4 7 (-68451477373796) box26369_8_gram36 box26369_8_gram43
private theorem box26369_8_gram35_checked : box26369_8_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram35_run box26369_8_gram35_left_eq box26369_8_gram35_right_eq box26369_8_gram36_checked box26369_8_gram43_checked

private def box26369_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram34_right.bind (run row26369Orientation.signs 2 0x80727320))).map Grid.toRows)
private def box26369_8_gram46_run0 : Option (Grid 12) := box26369_8_gram46_run0Rows.map Grid.ofRows
private theorem box26369_8_gram46_run0_eq : (box26369_8_gram34_right.bind (run row26369Orientation.signs 2 0x80727320)) = box26369_8_gram46_run0 := by decide +kernel

private theorem box26369_8_gram46_run : box26369_8_gram34_right.bind (run row26369Orientation.signs 2 0x80727320) = box26369_8_gram46_run0 :=
  box26369_8_gram46_run0_eq

private def box26369_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram46_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box26369_8_gram46_left : Option (Grid 12) := box26369_8_gram46_leftRows.map Grid.ofRows
private theorem box26369_8_gram46_left_eq : splitChild? row26369Orientation.signs box26369_8_gram46_run0 0 0 4 7 (-68451477373796) false = box26369_8_gram46_left := by decide +kernel

private def box26369_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram46_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box26369_8_gram46_right : Option (Grid 12) := box26369_8_gram46_rightRows.map Grid.ofRows
private theorem box26369_8_gram46_right_eq : splitChild? row26369Orientation.signs box26369_8_gram46_run0 0 0 4 7 (-68451477373796) true = box26369_8_gram46_right := by decide +kernel

private def box26369_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram46_left.bind (run row26369Orientation.signs 2 0xa4977340))).map Grid.toRows)
private def box26369_8_gram47_run0 : Option (Grid 12) := box26369_8_gram47_run0Rows.map Grid.ofRows
private theorem box26369_8_gram47_run0_eq : (box26369_8_gram46_left.bind (run row26369Orientation.signs 2 0xa4977340)) = box26369_8_gram47_run0 := by decide +kernel

private theorem box26369_8_gram47_run : box26369_8_gram46_left.bind (run row26369Orientation.signs 2 0xa4977340) = box26369_8_gram47_run0 :=
  box26369_8_gram47_run0_eq

private def box26369_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram47_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box26369_8_gram47_left : Option (Grid 12) := box26369_8_gram47_leftRows.map Grid.ofRows
private theorem box26369_8_gram47_left_eq : splitChild? row26369Orientation.signs box26369_8_gram47_run0 0 0 0 7 (184002584813056) false = box26369_8_gram47_left := by decide +kernel

private def box26369_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram47_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box26369_8_gram47_right : Option (Grid 12) := box26369_8_gram47_rightRows.map Grid.ofRows
private theorem box26369_8_gram47_right_eq : splitChild? row26369Orientation.signs box26369_8_gram47_run0 0 0 0 7 (184002584813056) true = box26369_8_gram47_right := by decide +kernel

private def box26369_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram47_left.bind (run row26369Orientation.signs 5 0x42312130327073407130))).map Grid.toRows)
private def box26369_8_gram48_run0 : Option (Grid 12) := box26369_8_gram48_run0Rows.map Grid.ofRows
private theorem box26369_8_gram48_run0_eq : (box26369_8_gram47_left.bind (run row26369Orientation.signs 5 0x42312130327073407130)) = box26369_8_gram48_run0 := by decide +kernel

private theorem box26369_8_gram48_run : box26369_8_gram47_left.bind (run row26369Orientation.signs 5 0x42312130327073407130) = box26369_8_gram48_run0 :=
  box26369_8_gram48_run0_eq

private def box26369_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram48_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26369_8_gram48_left : Option (Grid 12) := box26369_8_gram48_leftRows.map Grid.ofRows
private theorem box26369_8_gram48_left_eq : splitChild? row26369Orientation.signs box26369_8_gram48_run0 0 0 4 7 (-91561698861648) false = box26369_8_gram48_left := by decide +kernel

private def box26369_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram48_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26369_8_gram48_right : Option (Grid 12) := box26369_8_gram48_rightRows.map Grid.ofRows
private theorem box26369_8_gram48_right_eq : splitChild? row26369Orientation.signs box26369_8_gram48_run0 0 0 4 7 (-91561698861648) true = box26369_8_gram48_right := by decide +kernel

private def box26369_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram48_left.bind (run row26369Orientation.signs 26 0x21977196917691a5967492749283a1827642a93282714231964021404297a387a374927492839083827380734270327073407140))).map Grid.toRows)
private def box26369_8_gram49_run0 : Option (Grid 12) := box26369_8_gram49_run0Rows.map Grid.ofRows
private theorem box26369_8_gram49_run0_eq : (box26369_8_gram48_left.bind (run row26369Orientation.signs 26 0x21977196917691a5967492749283a1827642a93282714231964021404297a387a374927492839083827380734270327073407140)) = box26369_8_gram49_run0 := by decide +kernel

private theorem box26369_8_gram49_run : box26369_8_gram48_left.bind (run row26369Orientation.signs 26 0x21977196917691a5967492749283a1827642a93282714231964021404297a387a374927492839083827380734270327073407140) = box26369_8_gram49_run0 :=
  box26369_8_gram49_run0_eq

def box26369_8_gram49 : Tree 12 := .close 26 0x21977196917691a5967492749283a1827642a93282714231964021404297a387a374927492839083827380734270327073407140
private theorem box26369_8_gram49_checked : box26369_8_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram49_run (by decide +kernel)

private def box26369_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram48_right.bind (run row26369Orientation.signs 22 0xa953a982a382a832827098409340843080979087a395907480939072a932a387a37492838271327073407140))).map Grid.toRows)
private def box26369_8_gram50_run0 : Option (Grid 12) := box26369_8_gram50_run0Rows.map Grid.ofRows
private theorem box26369_8_gram50_run0_eq : (box26369_8_gram48_right.bind (run row26369Orientation.signs 22 0xa953a982a382a832827098409340843080979087a395907480939072a932a387a37492838271327073407140)) = box26369_8_gram50_run0 := by decide +kernel

private theorem box26369_8_gram50_run : box26369_8_gram48_right.bind (run row26369Orientation.signs 22 0xa953a982a382a832827098409340843080979087a395907480939072a932a387a37492838271327073407140) = box26369_8_gram50_run0 :=
  box26369_8_gram50_run0_eq

def box26369_8_gram50 : Tree 12 := .close 22 0xa953a982a382a832827098409340843080979087a395907480939072a932a387a37492838271327073407140
private theorem box26369_8_gram50_checked : box26369_8_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram50_run (by decide +kernel)

def box26369_8_gram48 : Tree 12 := .split 5 0x42312130327073407130 4 7 (-91561698861648) box26369_8_gram49 box26369_8_gram50
private theorem box26369_8_gram48_checked : box26369_8_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram48_run box26369_8_gram48_left_eq box26369_8_gram48_right_eq box26369_8_gram49_checked box26369_8_gram50_checked

private def box26369_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram47_right.bind (run row26369Orientation.signs 9 0x423182707130213080724270327073407320))).map Grid.toRows)
private def box26369_8_gram51_run0 : Option (Grid 12) := box26369_8_gram51_run0Rows.map Grid.ofRows
private theorem box26369_8_gram51_run0_eq : (box26369_8_gram47_right.bind (run row26369Orientation.signs 9 0x423182707130213080724270327073407320)) = box26369_8_gram51_run0 := by decide +kernel

private theorem box26369_8_gram51_run : box26369_8_gram47_right.bind (run row26369Orientation.signs 9 0x423182707130213080724270327073407320) = box26369_8_gram51_run0 :=
  box26369_8_gram51_run0_eq

private def box26369_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram51_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26369_8_gram51_left : Option (Grid 12) := box26369_8_gram51_leftRows.map Grid.ofRows
private theorem box26369_8_gram51_left_eq : splitChild? row26369Orientation.signs box26369_8_gram51_run0 0 0 4 7 (-91561698861648) false = box26369_8_gram51_left := by decide +kernel

private def box26369_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram51_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26369_8_gram51_right : Option (Grid 12) := box26369_8_gram51_rightRows.map Grid.ofRows
private theorem box26369_8_gram51_right_eq : splitChild? row26369Orientation.signs box26369_8_gram51_run0 0 0 4 7 (-91561698861648) true = box26369_8_gram51_right := by decide +kernel

private def box26369_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram51_left.bind (run row26369Orientation.signs 17 0xa1959174a982a18291828271a8217140214071304297927492838271327073407140))).map Grid.toRows)
private def box26369_8_gram52_run0 : Option (Grid 12) := box26369_8_gram52_run0Rows.map Grid.ofRows
private theorem box26369_8_gram52_run0_eq : (box26369_8_gram51_left.bind (run row26369Orientation.signs 17 0xa1959174a982a18291828271a8217140214071304297927492838271327073407140)) = box26369_8_gram52_run0 := by decide +kernel

private theorem box26369_8_gram52_run : box26369_8_gram51_left.bind (run row26369Orientation.signs 17 0xa1959174a982a18291828271a8217140214071304297927492838271327073407140) = box26369_8_gram52_run0 :=
  box26369_8_gram52_run0_eq

def box26369_8_gram52 : Tree 12 := .close 17 0xa1959174a982a18291828271a8217140214071304297927492838271327073407140
private theorem box26369_8_gram52_checked : box26369_8_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram52_run (by decide +kernel)

private def box26369_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram51_right.bind (run row26369Orientation.signs 26 0xa953a382a832a940a430a087a395a374a074a473a982a382a8729072807282712140a4974297a3879283a9828271327073407140))).map Grid.toRows)
private def box26369_8_gram53_run0 : Option (Grid 12) := box26369_8_gram53_run0Rows.map Grid.ofRows
private theorem box26369_8_gram53_run0_eq : (box26369_8_gram51_right.bind (run row26369Orientation.signs 26 0xa953a382a832a940a430a087a395a374a074a473a982a382a8729072807282712140a4974297a3879283a9828271327073407140)) = box26369_8_gram53_run0 := by decide +kernel

private theorem box26369_8_gram53_run : box26369_8_gram51_right.bind (run row26369Orientation.signs 26 0xa953a382a832a940a430a087a395a374a074a473a982a382a8729072807282712140a4974297a3879283a9828271327073407140) = box26369_8_gram53_run0 :=
  box26369_8_gram53_run0_eq

def box26369_8_gram53 : Tree 12 := .close 26 0xa953a382a832a940a430a087a395a374a074a473a982a382a8729072807282712140a4974297a3879283a9828271327073407140
private theorem box26369_8_gram53_checked : box26369_8_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram53_run (by decide +kernel)

def box26369_8_gram51 : Tree 12 := .split 9 0x423182707130213080724270327073407320 4 7 (-91561698861648) box26369_8_gram52 box26369_8_gram53
private theorem box26369_8_gram51_checked : box26369_8_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram51_run box26369_8_gram51_left_eq box26369_8_gram51_right_eq box26369_8_gram52_checked box26369_8_gram53_checked

def box26369_8_gram47 : Tree 12 := .split 2 0xa4977340 0 7 (184002584813056) box26369_8_gram48 box26369_8_gram51
private theorem box26369_8_gram47_checked : box26369_8_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box26369_8_gram47_run box26369_8_gram47_left_eq box26369_8_gram47_right_eq box26369_8_gram48_checked box26369_8_gram51_checked

private theorem box26369_8_gram54_run : box26369_8_gram46_right.bind (run row26369Orientation.signs 0 0x0) = box26369_8_gram46_right :=
  run_from_zero row26369Orientation.signs 0 box26369_8_gram46_right

private def box26369_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram46_right 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box26369_8_gram54_left : Option (Grid 12) := box26369_8_gram54_leftRows.map Grid.ofRows
private theorem box26369_8_gram54_left_eq : splitChild? row26369Orientation.signs box26369_8_gram46_right 0 0 0 7 (184002584813056) false = box26369_8_gram54_left := by decide +kernel

private def box26369_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_8_gram46_right 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box26369_8_gram54_right : Option (Grid 12) := box26369_8_gram54_rightRows.map Grid.ofRows
private theorem box26369_8_gram54_right_eq : splitChild? row26369Orientation.signs box26369_8_gram46_right 0 0 0 7 (184002584813056) true = box26369_8_gram54_right := by decide +kernel

private def box26369_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram54_left.bind (run row26369Orientation.signs 32 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a182907280728271218080939283a8729072807282712180827080939283907280728270809392838073a3729072807282713270734021409274427173418270427071407130))).map Grid.toRows)
private def box26369_8_gram55_run0 : Option (Grid 12) := box26369_8_gram55_run0Rows.map Grid.ofRows
private theorem box26369_8_gram55_run0_eq : (box26369_8_gram54_left.bind (run row26369Orientation.signs 32 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a182907280728271218080939283a8729072807282712180827080939283907280728270809392838073a3729072807282713270734021409274427173418270427071407130)) = box26369_8_gram55_run0 := by decide +kernel

private def box26369_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram55_run0.bind (run row26369Orientation.signs 24 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a18290728072))).map Grid.toRows)
private def box26369_8_gram55_run32 : Option (Grid 12) := box26369_8_gram55_run32Rows.map Grid.ofRows
private theorem box26369_8_gram55_run32_eq : (box26369_8_gram55_run0.bind (run row26369Orientation.signs 24 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a18290728072)) = box26369_8_gram55_run32 := by decide +kernel

private theorem box26369_8_gram55_run : box26369_8_gram54_left.bind (run row26369Orientation.signs 56 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a182907280728271218080939283a8729072807282712180827080939283907280728270809392838073a3729072807282713270734021409274427173418270427071407130) = box26369_8_gram55_run32 :=
  run_from_eq row26369Orientation.signs 32 24 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a182907280728271218080939283a8729072807282712180827080939283907280728270809392838073a3729072807282713270734021409274427173418270427071407130 box26369_8_gram55_run0_eq (box26369_8_gram55_run32_eq)

def box26369_8_gram55 : Tree 12 := .close 56 0xa983a953a982a832928182712180a387a3958093a9829072a832928182712180a38791a5a3958093a982a182907280728271218080939283a8729072807282712180827080939283907280728270809392838073a3729072807282713270734021409274427173418270427071407130
private theorem box26369_8_gram55_checked : box26369_8_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box26369_8_gram55_run (by decide +kernel)

private def box26369_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_8_gram54_right.bind (run row26369Orientation.signs 20 0xa395a983a395a932a387a832a395a98282712130a3879283a3728271827032707340714071307320))).map Grid.toRows)
private def box26369_8_gram56_run0 : Option (Grid 12) := box26369_8_gram56_run0Rows.map Grid.ofRows
private theorem box26369_8_gram56_run0_eq : (box26369_8_gram54_right.bind (run row26369Orientation.signs 20 0xa395a983a395a932a387a832a395a98282712130a3879283a3728271827032707340714071307320)) = box26369_8_gram56_run0 := by decide +kernel

private theorem box26369_8_gram56_run : box26369_8_gram54_right.bind (run row26369Orientation.signs 20 0xa395a983a395a932a387a832a395a98282712130a3879283a3728271827032707340714071307320) = box26369_8_gram56_run0 :=
  box26369_8_gram56_run0_eq

def box26369_8_gram56 : Tree 12 := .close 20 0xa395a983a395a932a387a832a395a98282712130a3879283a3728271827032707340714071307320
private theorem box26369_8_gram56_checked : box26369_8_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box26369_8_gram56_run (by decide +kernel)

def box26369_8_gram54 : Tree 12 := .split 0 0x0 0 7 (184002584813056) box26369_8_gram55 box26369_8_gram56
private theorem box26369_8_gram54_checked : box26369_8_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram54_run box26369_8_gram54_left_eq box26369_8_gram54_right_eq box26369_8_gram55_checked box26369_8_gram56_checked

def box26369_8_gram46 : Tree 12 := .split 2 0x80727320 4 7 (-68451477373796) box26369_8_gram47 box26369_8_gram54
private theorem box26369_8_gram46_checked : box26369_8_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram46_run box26369_8_gram46_left_eq box26369_8_gram46_right_eq box26369_8_gram47_checked box26369_8_gram54_checked

def box26369_8_gram34 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box26369_8_gram35 box26369_8_gram46
private theorem box26369_8_gram34_checked : box26369_8_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram34_run box26369_8_gram34_left_eq box26369_8_gram34_right_eq box26369_8_gram35_checked box26369_8_gram46_checked

def box26369_8_gram18 : Tree 12 := .split 0 0x0 4 7 (-114671920349500) box26369_8_gram19 box26369_8_gram34
private theorem box26369_8_gram18_checked : box26369_8_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_8_gram18_run box26369_8_gram18_left_eq box26369_8_gram18_right_eq box26369_8_gram19_checked box26369_8_gram34_checked

def box26369_8_gram0 : Tree 12 := .split 6 0x2160549391539043a8b26031 0 7 (114671920349500) box26369_8_gram1 box26369_8_gram18
private theorem box26369_8_gram0_checked : box26369_8_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_8_start = true :=
  Tree.checkToFrom_split_eq box26369_8_gram0_run box26369_8_gram0_left_eq box26369_8_gram0_right_eq box26369_8_gram1_checked box26369_8_gram18_checked

def box26369_8 : CoherenceTree 12 := .box box26369_8_gram0

theorem box26369_8_checked : box26369_8.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26369_8_gram0)
    box26369_8_start_eq box26369_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
