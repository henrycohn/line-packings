module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27133_5_start : Option (Grid 12) := box27133_5_startRows.map Grid.ofRows
private theorem box27133_5_start_eq : (some (angleStart row27133Pattern row27133Cuts (205635062673177, 206004498580110))) = box27133_5_start := by decide +kernel

private def box27133_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_start.bind (run row27133Orientation.signs 15 0x8043213032108493928190312130321093848493a053a043904121303210))).map Grid.toRows)
private def box27133_5_gram0_run0 : Option (Grid 12) := box27133_5_gram0_run0Rows.map Grid.ofRows
private theorem box27133_5_gram0_run0_eq : (box27133_5_start.bind (run row27133Orientation.signs 15 0x8043213032108493928190312130321093848493a053a043904121303210)) = box27133_5_gram0_run0 := by decide +kernel

private theorem box27133_5_gram0_run : box27133_5_start.bind (run row27133Orientation.signs 15 0x8043213032108493928190312130321093848493a053a043904121303210) = box27133_5_gram0_run0 :=
  box27133_5_gram0_run0_eq

private def box27133_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box27133_5_gram0_left : Option (Grid 12) := box27133_5_gram0_leftRows.map Grid.ofRows
private theorem box27133_5_gram0_left_eq : splitChild? row27133Orientation.signs box27133_5_gram0_run0 0 0 0 7 (112494026408898) false = box27133_5_gram0_left := by decide +kernel

private def box27133_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box27133_5_gram0_right : Option (Grid 12) := box27133_5_gram0_rightRows.map Grid.ofRows
private theorem box27133_5_gram0_right_eq : splitChild? row27133Orientation.signs box27133_5_gram0_run0 0 0 0 7 (112494026408898) true = box27133_5_gram0_right := by decide +kernel

private def box27133_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram0_left.bind (run row27133Orientation.signs 5 0x4230213032a0a0729072))).map Grid.toRows)
private def box27133_5_gram1_run0 : Option (Grid 12) := box27133_5_gram1_run0Rows.map Grid.ofRows
private theorem box27133_5_gram1_run0_eq : (box27133_5_gram0_left.bind (run row27133Orientation.signs 5 0x4230213032a0a0729072)) = box27133_5_gram1_run0 := by decide +kernel

private theorem box27133_5_gram1_run : box27133_5_gram0_left.bind (run row27133Orientation.signs 5 0x4230213032a0a0729072) = box27133_5_gram1_run0 :=
  box27133_5_gram1_run0_eq

private def box27133_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram1_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27133_5_gram1_left : Option (Grid 12) := box27133_5_gram1_leftRows.map Grid.ofRows
private theorem box27133_5_gram1_left_eq : splitChild? row27133Orientation.signs box27133_5_gram1_run0 0 0 4 7 (-112494026408898) false = box27133_5_gram1_left := by decide +kernel

private def box27133_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram1_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27133_5_gram1_right : Option (Grid 12) := box27133_5_gram1_rightRows.map Grid.ofRows
private theorem box27133_5_gram1_right_eq : splitChild? row27133Orientation.signs box27133_5_gram1_run0 0 0 4 7 (-112494026408898) true = box27133_5_gram1_right := by decide +kernel

private def box27133_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram1_left.bind (run row27133Orientation.signs 3 0x7094907270a4))).map Grid.toRows)
private def box27133_5_gram2_run0 : Option (Grid 12) := box27133_5_gram2_run0Rows.map Grid.ofRows
private theorem box27133_5_gram2_run0_eq : (box27133_5_gram1_left.bind (run row27133Orientation.signs 3 0x7094907270a4)) = box27133_5_gram2_run0 := by decide +kernel

private theorem box27133_5_gram2_run : box27133_5_gram1_left.bind (run row27133Orientation.signs 3 0x7094907270a4) = box27133_5_gram2_run0 :=
  box27133_5_gram2_run0_eq

def box27133_5_gram2 : Tree 12 := .close 3 0x7094907270a4
private theorem box27133_5_gram2_checked : box27133_5_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27133_5_gram2_run (by decide +kernel)

private def box27133_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram1_right.bind (run row27133Orientation.signs 10 0x307273427042423174a032a0a34042a7a097a974))).map Grid.toRows)
private def box27133_5_gram3_run0 : Option (Grid 12) := box27133_5_gram3_run0Rows.map Grid.ofRows
private theorem box27133_5_gram3_run0_eq : (box27133_5_gram1_right.bind (run row27133Orientation.signs 10 0x307273427042423174a032a0a34042a7a097a974)) = box27133_5_gram3_run0 := by decide +kernel

private theorem box27133_5_gram3_run : box27133_5_gram1_right.bind (run row27133Orientation.signs 10 0x307273427042423174a032a0a34042a7a097a974) = box27133_5_gram3_run0 :=
  box27133_5_gram3_run0_eq

def box27133_5_gram3 : Tree 12 := .close 10 0x307273427042423174a032a0a34042a7a097a974
private theorem box27133_5_gram3_checked : box27133_5_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27133_5_gram3_run (by decide +kernel)

def box27133_5_gram1 : Tree 12 := .split 5 0x4230213032a0a0729072 4 7 (-112494026408898) box27133_5_gram2 box27133_5_gram3
private theorem box27133_5_gram1_checked : box27133_5_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_5_gram1_run box27133_5_gram1_left_eq box27133_5_gram1_right_eq box27133_5_gram2_checked box27133_5_gram3_checked

private theorem box27133_5_gram4_run : box27133_5_gram0_right.bind (run row27133Orientation.signs 0 0x0) = box27133_5_gram0_right :=
  run_from_zero row27133Orientation.signs 0 box27133_5_gram0_right

private def box27133_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram0_right 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27133_5_gram4_left : Option (Grid 12) := box27133_5_gram4_leftRows.map Grid.ofRows
private theorem box27133_5_gram4_left_eq : splitChild? row27133Orientation.signs box27133_5_gram0_right 0 0 4 7 (-112494026408898) false = box27133_5_gram4_left := by decide +kernel

private def box27133_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram0_right 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27133_5_gram4_right : Option (Grid 12) := box27133_5_gram4_rightRows.map Grid.ofRows
private theorem box27133_5_gram4_right_eq : splitChild? row27133Orientation.signs box27133_5_gram0_right 0 0 4 7 (-112494026408898) true = box27133_5_gram4_right := by decide +kernel

private theorem box27133_5_gram5_run : box27133_5_gram4_left.bind (run row27133Orientation.signs 0 0x0) = box27133_5_gram4_left :=
  run_from_zero row27133Orientation.signs 0 box27133_5_gram4_left

private def box27133_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram4_left 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27133_5_gram5_left : Option (Grid 12) := box27133_5_gram5_leftRows.map Grid.ofRows
private theorem box27133_5_gram5_left_eq : splitChild? row27133Orientation.signs box27133_5_gram4_left 0 0 0 7 (159249262494504) false = box27133_5_gram5_left := by decide +kernel

private def box27133_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram4_left 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27133_5_gram5_right : Option (Grid 12) := box27133_5_gram5_rightRows.map Grid.ofRows
private theorem box27133_5_gram5_right_eq : splitChild? row27133Orientation.signs box27133_5_gram4_left 0 0 0 7 (159249262494504) true = box27133_5_gram5_right := by decide +kernel

private def box27133_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram5_left.bind (run row27133Orientation.signs 5 0x80438091849091409072))).map Grid.toRows)
private def box27133_5_gram6_run0 : Option (Grid 12) := box27133_5_gram6_run0Rows.map Grid.ofRows
private theorem box27133_5_gram6_run0_eq : (box27133_5_gram5_left.bind (run row27133Orientation.signs 5 0x80438091849091409072)) = box27133_5_gram6_run0 := by decide +kernel

private theorem box27133_5_gram6_run : box27133_5_gram5_left.bind (run row27133Orientation.signs 5 0x80438091849091409072) = box27133_5_gram6_run0 :=
  box27133_5_gram6_run0_eq

def box27133_5_gram6 : Tree 12 := .close 5 0x80438091849091409072
private theorem box27133_5_gram6_checked : box27133_5_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27133_5_gram6_run (by decide +kernel)

private def box27133_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram5_right.bind (run row27133Orientation.signs 32 0x809490848043849090729281903182708094938490729281827084308094903184308094938490729281903182708430938480919072928182708430809190729281827021308074327073407320))).map Grid.toRows)
private def box27133_5_gram7_run0 : Option (Grid 12) := box27133_5_gram7_run0Rows.map Grid.ofRows
private theorem box27133_5_gram7_run0_eq : (box27133_5_gram5_right.bind (run row27133Orientation.signs 32 0x809490848043849090729281903182708094938490729281827084308094903184308094938490729281903182708430938480919072928182708430809190729281827021308074327073407320)) = box27133_5_gram7_run0 := by decide +kernel

private def box27133_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram7_run0.bind (run row27133Orientation.signs 7 0x8094908480438490907292819031))).map Grid.toRows)
private def box27133_5_gram7_run32 : Option (Grid 12) := box27133_5_gram7_run32Rows.map Grid.ofRows
private theorem box27133_5_gram7_run32_eq : (box27133_5_gram7_run0.bind (run row27133Orientation.signs 7 0x8094908480438490907292819031)) = box27133_5_gram7_run32 := by decide +kernel

private theorem box27133_5_gram7_run : box27133_5_gram5_right.bind (run row27133Orientation.signs 39 0x809490848043849090729281903182708094938490729281827084308094903184308094938490729281903182708430938480919072928182708430809190729281827021308074327073407320) = box27133_5_gram7_run32 :=
  run_from_eq row27133Orientation.signs 32 7 0x809490848043849090729281903182708094938490729281827084308094903184308094938490729281903182708430938480919072928182708430809190729281827021308074327073407320 box27133_5_gram7_run0_eq (box27133_5_gram7_run32_eq)

def box27133_5_gram7 : Tree 12 := .close 39 0x809490848043849090729281903182708094938490729281827084308094903184308094938490729281903182708430938480919072928182708430809190729281827021308074327073407320
private theorem box27133_5_gram7_checked : box27133_5_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27133_5_gram7_run (by decide +kernel)

def box27133_5_gram5 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box27133_5_gram6 box27133_5_gram7
private theorem box27133_5_gram5_checked : box27133_5_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27133_5_gram5_run box27133_5_gram5_left_eq box27133_5_gram5_right_eq box27133_5_gram6_checked box27133_5_gram7_checked

private def box27133_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram4_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_5_gram8_run0 : Option (Grid 12) := box27133_5_gram8_run0Rows.map Grid.ofRows
private theorem box27133_5_gram8_run0_eq : (box27133_5_gram4_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_5_gram8_run0 := by decide +kernel

private theorem box27133_5_gram8_run : box27133_5_gram4_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_5_gram8_run0 :=
  box27133_5_gram8_run0_eq

private def box27133_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram8_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27133_5_gram8_left : Option (Grid 12) := box27133_5_gram8_leftRows.map Grid.ofRows
private theorem box27133_5_gram8_left_eq : splitChild? row27133Orientation.signs box27133_5_gram8_run0 0 0 0 7 (159249262494504) false = box27133_5_gram8_left := by decide +kernel

private def box27133_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram8_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27133_5_gram8_right : Option (Grid 12) := box27133_5_gram8_rightRows.map Grid.ofRows
private theorem box27133_5_gram8_right_eq : splitChild? row27133Orientation.signs box27133_5_gram8_run0 0 0 0 7 (159249262494504) true = box27133_5_gram8_right := by decide +kernel

private def box27133_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram8_left.bind (run row27133Orientation.signs 3 0xa097a0949072))).map Grid.toRows)
private def box27133_5_gram9_run0 : Option (Grid 12) := box27133_5_gram9_run0Rows.map Grid.ofRows
private theorem box27133_5_gram9_run0_eq : (box27133_5_gram8_left.bind (run row27133Orientation.signs 3 0xa097a0949072)) = box27133_5_gram9_run0 := by decide +kernel

private theorem box27133_5_gram9_run : box27133_5_gram8_left.bind (run row27133Orientation.signs 3 0xa097a0949072) = box27133_5_gram9_run0 :=
  box27133_5_gram9_run0_eq

def box27133_5_gram9 : Tree 12 := .close 3 0xa097a0949072
private theorem box27133_5_gram9_checked : box27133_5_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27133_5_gram9_run (by decide +kernel)

private def box27133_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram8_right.bind (run row27133Orientation.signs 23 0x80919031938490729281827084308091907292818270809190729281827080919072928182708091907292818270))).map Grid.toRows)
private def box27133_5_gram10_run0 : Option (Grid 12) := box27133_5_gram10_run0Rows.map Grid.ofRows
private theorem box27133_5_gram10_run0_eq : (box27133_5_gram8_right.bind (run row27133Orientation.signs 23 0x80919031938490729281827084308091907292818270809190729281827080919072928182708091907292818270)) = box27133_5_gram10_run0 := by decide +kernel

private theorem box27133_5_gram10_run : box27133_5_gram8_right.bind (run row27133Orientation.signs 23 0x80919031938490729281827084308091907292818270809190729281827080919072928182708091907292818270) = box27133_5_gram10_run0 :=
  box27133_5_gram10_run0_eq

private def box27133_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram10_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27133_5_gram10_left : Option (Grid 12) := box27133_5_gram10_leftRows.map Grid.ofRows
private theorem box27133_5_gram10_left_eq : splitChild? row27133Orientation.signs box27133_5_gram10_run0 0 0 4 7 (-65738790323292) false = box27133_5_gram10_left := by decide +kernel

private def box27133_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram10_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27133_5_gram10_right : Option (Grid 12) := box27133_5_gram10_rightRows.map Grid.ofRows
private theorem box27133_5_gram10_right_eq : splitChild? row27133Orientation.signs box27133_5_gram10_run0 0 0 4 7 (-65738790323292) true = box27133_5_gram10_right := by decide +kernel

private def box27133_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram10_left.bind (run row27133Orientation.signs 3 0x429792818270))).map Grid.toRows)
private def box27133_5_gram11_run0 : Option (Grid 12) := box27133_5_gram11_run0Rows.map Grid.ofRows
private theorem box27133_5_gram11_run0_eq : (box27133_5_gram10_left.bind (run row27133Orientation.signs 3 0x429792818270)) = box27133_5_gram11_run0 := by decide +kernel

private theorem box27133_5_gram11_run : box27133_5_gram10_left.bind (run row27133Orientation.signs 3 0x429792818270) = box27133_5_gram11_run0 :=
  box27133_5_gram11_run0_eq

private def box27133_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram11_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27133_5_gram11_left : Option (Grid 12) := box27133_5_gram11_leftRows.map Grid.ofRows
private theorem box27133_5_gram11_left_eq : splitChild? row27133Orientation.signs box27133_5_gram11_run0 0 0 0 7 (182626880537307) false = box27133_5_gram11_left := by decide +kernel

private def box27133_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_5_gram11_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27133_5_gram11_right : Option (Grid 12) := box27133_5_gram11_rightRows.map Grid.ofRows
private theorem box27133_5_gram11_right_eq : splitChild? row27133Orientation.signs box27133_5_gram11_run0 0 0 0 7 (182626880537307) true = box27133_5_gram11_right := by decide +kernel

private def box27133_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram11_left.bind (run row27133Orientation.signs 6 0x824142318270427032707340))).map Grid.toRows)
private def box27133_5_gram12_run0 : Option (Grid 12) := box27133_5_gram12_run0Rows.map Grid.ofRows
private theorem box27133_5_gram12_run0_eq : (box27133_5_gram11_left.bind (run row27133Orientation.signs 6 0x824142318270427032707340)) = box27133_5_gram12_run0 := by decide +kernel

private theorem box27133_5_gram12_run : box27133_5_gram11_left.bind (run row27133Orientation.signs 6 0x824142318270427032707340) = box27133_5_gram12_run0 :=
  box27133_5_gram12_run0_eq

def box27133_5_gram12 : Tree 12 := .close 6 0x824142318270427032707340
private theorem box27133_5_gram12_checked : box27133_5_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27133_5_gram12_run (by decide +kernel)

private def box27133_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram11_right.bind (run row27133Orientation.signs 11 0x21404230213032102143429192818270327073407320))).map Grid.toRows)
private def box27133_5_gram13_run0 : Option (Grid 12) := box27133_5_gram13_run0Rows.map Grid.ofRows
private theorem box27133_5_gram13_run0_eq : (box27133_5_gram11_right.bind (run row27133Orientation.signs 11 0x21404230213032102143429192818270327073407320)) = box27133_5_gram13_run0 := by decide +kernel

private theorem box27133_5_gram13_run : box27133_5_gram11_right.bind (run row27133Orientation.signs 11 0x21404230213032102143429192818270327073407320) = box27133_5_gram13_run0 :=
  box27133_5_gram13_run0_eq

def box27133_5_gram13 : Tree 12 := .close 11 0x21404230213032102143429192818270327073407320
private theorem box27133_5_gram13_checked : box27133_5_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27133_5_gram13_run (by decide +kernel)

def box27133_5_gram11 : Tree 12 := .split 3 0x429792818270 0 7 (182626880537307) box27133_5_gram12 box27133_5_gram13
private theorem box27133_5_gram11_checked : box27133_5_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27133_5_gram11_run box27133_5_gram11_left_eq box27133_5_gram11_right_eq box27133_5_gram12_checked box27133_5_gram13_checked

private def box27133_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_5_gram10_right.bind (run row27133Orientation.signs 13 0x3190934091409130931090a7a0949384a9749072928182708430))).map Grid.toRows)
private def box27133_5_gram14_run0 : Option (Grid 12) := box27133_5_gram14_run0Rows.map Grid.ofRows
private theorem box27133_5_gram14_run0_eq : (box27133_5_gram10_right.bind (run row27133Orientation.signs 13 0x3190934091409130931090a7a0949384a9749072928182708430)) = box27133_5_gram14_run0 := by decide +kernel

private theorem box27133_5_gram14_run : box27133_5_gram10_right.bind (run row27133Orientation.signs 13 0x3190934091409130931090a7a0949384a9749072928182708430) = box27133_5_gram14_run0 :=
  box27133_5_gram14_run0_eq

def box27133_5_gram14 : Tree 12 := .close 13 0x3190934091409130931090a7a0949384a9749072928182708430
private theorem box27133_5_gram14_checked : box27133_5_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27133_5_gram14_run (by decide +kernel)

def box27133_5_gram10 : Tree 12 := .split 23 0x80919031938490729281827084308091907292818270809190729281827080919072928182708091907292818270 4 7 (-65738790323292) box27133_5_gram11 box27133_5_gram14
private theorem box27133_5_gram10_checked : box27133_5_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27133_5_gram10_run box27133_5_gram10_left_eq box27133_5_gram10_right_eq box27133_5_gram11_checked box27133_5_gram14_checked

def box27133_5_gram8 : Tree 12 := .split 1 0xa974 0 7 (159249262494504) box27133_5_gram9 box27133_5_gram10
private theorem box27133_5_gram8_checked : box27133_5_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27133_5_gram8_run box27133_5_gram8_left_eq box27133_5_gram8_right_eq box27133_5_gram9_checked box27133_5_gram10_checked

def box27133_5_gram4 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box27133_5_gram5 box27133_5_gram8
private theorem box27133_5_gram4_checked : box27133_5_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_5_gram4_run box27133_5_gram4_left_eq box27133_5_gram4_right_eq box27133_5_gram5_checked box27133_5_gram8_checked

def box27133_5_gram0 : Tree 12 := .split 15 0x8043213032108493928190312130321093848493a053a043904121303210 0 7 (112494026408898) box27133_5_gram1 box27133_5_gram4
private theorem box27133_5_gram0_checked : box27133_5_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_5_start = true :=
  Tree.checkToFrom_split_eq box27133_5_gram0_run box27133_5_gram0_left_eq box27133_5_gram0_right_eq box27133_5_gram1_checked box27133_5_gram4_checked

def box27133_5 : CoherenceTree 12 := .box box27133_5_gram0

theorem box27133_5_checked : box27133_5.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27133_5_gram0)
    box27133_5_start_eq box27133_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
