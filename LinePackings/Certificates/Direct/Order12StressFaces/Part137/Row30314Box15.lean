module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30314_15_start : Option (Grid 12) := box30314_15_startRows.map Grid.ofRows
private theorem box30314_15_start_eq : (some (angleStart row30314Pattern row30314Cuts (209329421742506, 209698857649439))) = box30314_15_start := by decide +kernel

private def box30314_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_start.bind (run row30314Orientation.signs 1 0x6592))).map Grid.toRows)
private def box30314_15_gram0_run0 : Option (Grid 12) := box30314_15_gram0_run0Rows.map Grid.ofRows
private theorem box30314_15_gram0_run0_eq : (box30314_15_start.bind (run row30314Orientation.signs 1 0x6592)) = box30314_15_gram0_run0 := by decide +kernel

private theorem box30314_15_gram0_run : box30314_15_start.bind (run row30314Orientation.signs 1 0x6592) = box30314_15_gram0_run0 :=
  box30314_15_gram0_run0_eq

private def box30314_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram0_run0 0 0 8 9 (113967486704656) false).map Grid.toRows)
private def box30314_15_gram0_left : Option (Grid 12) := box30314_15_gram0_leftRows.map Grid.ofRows
private theorem box30314_15_gram0_left_eq : splitChild? row30314Orientation.signs box30314_15_gram0_run0 0 0 8 9 (113967486704656) false = box30314_15_gram0_left := by decide +kernel

private def box30314_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram0_run0 0 0 8 9 (113967486704656) true).map Grid.toRows)
private def box30314_15_gram0_right : Option (Grid 12) := box30314_15_gram0_rightRows.map Grid.ofRows
private theorem box30314_15_gram0_right_eq : splitChild? row30314Orientation.signs box30314_15_gram0_run0 0 0 8 9 (113967486704656) true = box30314_15_gram0_right := by decide +kernel

private theorem box30314_15_gram1_run : box30314_15_gram0_left.bind (run row30314Orientation.signs 0 0x0) = box30314_15_gram0_left :=
  run_from_zero row30314Orientation.signs 0 box30314_15_gram0_left

private def box30314_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram0_left 0 0 9 10 (115906242516301) false).map Grid.toRows)
private def box30314_15_gram1_left : Option (Grid 12) := box30314_15_gram1_leftRows.map Grid.ofRows
private theorem box30314_15_gram1_left_eq : splitChild? row30314Orientation.signs box30314_15_gram0_left 0 0 9 10 (115906242516301) false = box30314_15_gram1_left := by decide +kernel

private def box30314_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram0_left 0 0 9 10 (115906242516301) true).map Grid.toRows)
private def box30314_15_gram1_right : Option (Grid 12) := box30314_15_gram1_rightRows.map Grid.ofRows
private theorem box30314_15_gram1_right_eq : splitChild? row30314Orientation.signs box30314_15_gram0_left 0 0 9 10 (115906242516301) true = box30314_15_gram1_right := by decide +kernel

private def box30314_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_15_gram2_run0 : Option (Grid 12) := box30314_15_gram2_run0Rows.map Grid.ofRows
private theorem box30314_15_gram2_run0_eq : (box30314_15_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_15_gram2_run0 := by decide +kernel

private theorem box30314_15_gram2_run : box30314_15_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_15_gram2_run0 :=
  box30314_15_gram2_run0_eq

private def box30314_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram2_run0 0 0 8 9 (71921929329129) false).map Grid.toRows)
private def box30314_15_gram2_left : Option (Grid 12) := box30314_15_gram2_leftRows.map Grid.ofRows
private theorem box30314_15_gram2_left_eq : splitChild? row30314Orientation.signs box30314_15_gram2_run0 0 0 8 9 (71921929329129) false = box30314_15_gram2_left := by decide +kernel

private def box30314_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram2_run0 0 0 8 9 (71921929329129) true).map Grid.toRows)
private def box30314_15_gram2_right : Option (Grid 12) := box30314_15_gram2_rightRows.map Grid.ofRows
private theorem box30314_15_gram2_right_eq : splitChild? row30314Orientation.signs box30314_15_gram2_run0 0 0 8 9 (71921929329129) true = box30314_15_gram2_right := by decide +kernel

private def box30314_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498))).map Grid.toRows)
private def box30314_15_gram3_run0 : Option (Grid 12) := box30314_15_gram3_run0Rows.map Grid.ofRows
private theorem box30314_15_gram3_run0_eq : (box30314_15_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498)) = box30314_15_gram3_run0 := by decide +kernel

private theorem box30314_15_gram3_run : box30314_15_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498) = box30314_15_gram3_run0 :=
  box30314_15_gram3_run0_eq

def box30314_15_gram3 : Tree 12 := .close 2 0xb984b498
private theorem box30314_15_gram3_checked : box30314_15_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_15_gram3_run (by decide +kernel)

private def box30314_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram2_right.bind (run row30314Orientation.signs 3 0x86a9b498a398))).map Grid.toRows)
private def box30314_15_gram4_run0 : Option (Grid 12) := box30314_15_gram4_run0Rows.map Grid.ofRows
private theorem box30314_15_gram4_run0_eq : (box30314_15_gram2_right.bind (run row30314Orientation.signs 3 0x86a9b498a398)) = box30314_15_gram4_run0 := by decide +kernel

private theorem box30314_15_gram4_run : box30314_15_gram2_right.bind (run row30314Orientation.signs 3 0x86a9b498a398) = box30314_15_gram4_run0 :=
  box30314_15_gram4_run0_eq

private def box30314_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram4_run0 0 0 9 10 (74830063046596) false).map Grid.toRows)
private def box30314_15_gram4_left : Option (Grid 12) := box30314_15_gram4_leftRows.map Grid.ofRows
private theorem box30314_15_gram4_left_eq : splitChild? row30314Orientation.signs box30314_15_gram4_run0 0 0 9 10 (74830063046596) false = box30314_15_gram4_left := by decide +kernel

private def box30314_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram4_run0 0 0 9 10 (74830063046596) true).map Grid.toRows)
private def box30314_15_gram4_right : Option (Grid 12) := box30314_15_gram4_rightRows.map Grid.ofRows
private theorem box30314_15_gram4_right_eq : splitChild? row30314Orientation.signs box30314_15_gram4_run0 0 0 9 10 (74830063046596) true = box30314_15_gram4_right := by decide +kernel

private def box30314_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram4_left.bind (run row30314Orientation.signs 29 0x8176719561b363726172b13287a13120321086a975a981a963a8a39831a7b29672a521a5a1957195a975b1948194312075a921a991a5a29591a4))).map Grid.toRows)
private def box30314_15_gram5_run0 : Option (Grid 12) := box30314_15_gram5_run0Rows.map Grid.ofRows
private theorem box30314_15_gram5_run0_eq : (box30314_15_gram4_left.bind (run row30314Orientation.signs 29 0x8176719561b363726172b13287a13120321086a975a981a963a8a39831a7b29672a521a5a1957195a975b1948194312075a921a991a5a29591a4)) = box30314_15_gram5_run0 := by decide +kernel

private theorem box30314_15_gram5_run : box30314_15_gram4_left.bind (run row30314Orientation.signs 29 0x8176719561b363726172b13287a13120321086a975a981a963a8a39831a7b29672a521a5a1957195a975b1948194312075a921a991a5a29591a4) = box30314_15_gram5_run0 :=
  box30314_15_gram5_run0_eq

def box30314_15_gram5 : Tree 12 := .close 29 0x8176719561b363726172b13287a13120321086a975a981a963a8a39831a7b29672a521a5a1957195a975b1948194312075a921a991a5a29591a4
private theorem box30314_15_gram5_checked : box30314_15_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_15_gram5_run (by decide +kernel)

private def box30314_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram4_right.bind (run row30314Orientation.signs 8 0xb29696a464b842b986a964a921a9b296))).map Grid.toRows)
private def box30314_15_gram6_run0 : Option (Grid 12) := box30314_15_gram6_run0Rows.map Grid.ofRows
private theorem box30314_15_gram6_run0_eq : (box30314_15_gram4_right.bind (run row30314Orientation.signs 8 0xb29696a464b842b986a964a921a9b296)) = box30314_15_gram6_run0 := by decide +kernel

private theorem box30314_15_gram6_run : box30314_15_gram4_right.bind (run row30314Orientation.signs 8 0xb29696a464b842b986a964a921a9b296) = box30314_15_gram6_run0 :=
  box30314_15_gram6_run0_eq

private def box30314_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram6_run0 0 0 8 9 (92944708016892) false).map Grid.toRows)
private def box30314_15_gram6_left : Option (Grid 12) := box30314_15_gram6_leftRows.map Grid.ofRows
private theorem box30314_15_gram6_left_eq : splitChild? row30314Orientation.signs box30314_15_gram6_run0 0 0 8 9 (92944708016892) false = box30314_15_gram6_left := by decide +kernel

private def box30314_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram6_run0 0 0 8 9 (92944708016892) true).map Grid.toRows)
private def box30314_15_gram6_right : Option (Grid 12) := box30314_15_gram6_rightRows.map Grid.ofRows
private theorem box30314_15_gram6_right_eq : splitChild? row30314Orientation.signs box30314_15_gram6_run0 0 0 8 9 (92944708016892) true = box30314_15_gram6_right := by decide +kernel

private def box30314_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498))).map Grid.toRows)
private def box30314_15_gram7_run0 : Option (Grid 12) := box30314_15_gram7_run0Rows.map Grid.ofRows
private theorem box30314_15_gram7_run0_eq : (box30314_15_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498)) = box30314_15_gram7_run0 := by decide +kernel

private theorem box30314_15_gram7_run : box30314_15_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498) = box30314_15_gram7_run0 :=
  box30314_15_gram7_run0_eq

private def box30314_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram7_run0 0 0 9 10 (95368152781448) false).map Grid.toRows)
private def box30314_15_gram7_left : Option (Grid 12) := box30314_15_gram7_leftRows.map Grid.ofRows
private theorem box30314_15_gram7_left_eq : splitChild? row30314Orientation.signs box30314_15_gram7_run0 0 0 9 10 (95368152781448) false = box30314_15_gram7_left := by decide +kernel

private def box30314_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram7_run0 0 0 9 10 (95368152781448) true).map Grid.toRows)
private def box30314_15_gram7_right : Option (Grid 12) := box30314_15_gram7_rightRows.map Grid.ofRows
private theorem box30314_15_gram7_right_eq : splitChild? row30314Orientation.signs box30314_15_gram7_run0 0 0 9 10 (95368152781448) true = box30314_15_gram7_right := by decide +kernel

private def box30314_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram7_left.bind (run row30314Orientation.signs 32 0x8152825121948152825182b6b29442512194425142a68294219464a16172615265a142a661a4617464726152425172a571952185829481942194425175a954a921a982a642a691a5a29591a4))).map Grid.toRows)
private def box30314_15_gram8_run0 : Option (Grid 12) := box30314_15_gram8_run0Rows.map Grid.ofRows
private theorem box30314_15_gram8_run0_eq : (box30314_15_gram7_left.bind (run row30314Orientation.signs 32 0x8152825121948152825182b6b29442512194425142a68294219464a16172615265a142a661a4617464726152425172a571952185829481942194425175a954a921a982a642a691a5a29591a4)) = box30314_15_gram8_run0 := by decide +kernel

private def box30314_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram8_run0.bind (run row30314Orientation.signs 6 0x8152825121948152825182b6))).map Grid.toRows)
private def box30314_15_gram8_run32 : Option (Grid 12) := box30314_15_gram8_run32Rows.map Grid.ofRows
private theorem box30314_15_gram8_run32_eq : (box30314_15_gram8_run0.bind (run row30314Orientation.signs 6 0x8152825121948152825182b6)) = box30314_15_gram8_run32 := by decide +kernel

private theorem box30314_15_gram8_run : box30314_15_gram7_left.bind (run row30314Orientation.signs 38 0x8152825121948152825182b6b29442512194425142a68294219464a16172615265a142a661a4617464726152425172a571952185829481942194425175a954a921a982a642a691a5a29591a4) = box30314_15_gram8_run32 :=
  run_from_eq row30314Orientation.signs 32 6 0x8152825121948152825182b6b29442512194425142a68294219464a16172615265a142a661a4617464726152425172a571952185829481942194425175a954a921a982a642a691a5a29591a4 box30314_15_gram8_run0_eq (box30314_15_gram8_run32_eq)

private def box30314_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram8_run32 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box30314_15_gram8_left : Option (Grid 12) := box30314_15_gram8_leftRows.map Grid.ofRows
private theorem box30314_15_gram8_left_eq : splitChild? row30314Orientation.signs box30314_15_gram8_run32 0 0 8 9 (82433318673010) false = box30314_15_gram8_left := by decide +kernel

private def box30314_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram8_run32 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box30314_15_gram8_right : Option (Grid 12) := box30314_15_gram8_rightRows.map Grid.ofRows
private theorem box30314_15_gram8_right_eq : splitChild? row30314Orientation.signs box30314_15_gram8_run32 0 0 8 9 (82433318673010) true = box30314_15_gram8_right := by decide +kernel

private def box30314_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram8_left.bind (run row30314Orientation.signs 11 0x9821219882b6b294918481528251425185a954b8b498))).map Grid.toRows)
private def box30314_15_gram9_run0 : Option (Grid 12) := box30314_15_gram9_run0Rows.map Grid.ofRows
private theorem box30314_15_gram9_run0_eq : (box30314_15_gram8_left.bind (run row30314Orientation.signs 11 0x9821219882b6b294918481528251425185a954b8b498)) = box30314_15_gram9_run0 := by decide +kernel

private theorem box30314_15_gram9_run : box30314_15_gram8_left.bind (run row30314Orientation.signs 11 0x9821219882b6b294918481528251425185a954b8b498) = box30314_15_gram9_run0 :=
  box30314_15_gram9_run0_eq

def box30314_15_gram9 : Tree 12 := .close 11 0x9821219882b6b294918481528251425185a954b8b498
private theorem box30314_15_gram9_checked : box30314_15_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box30314_15_gram9_run (by decide +kernel)

private def box30314_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram8_right.bind (run row30314Orientation.signs 32 0x43213120321031a84298219882b6b2a6a286a295ba94b294819491849182815286a19281825142513120321054b831a8b498a498a3984398a195218581946194918481528251))).map Grid.toRows)
private def box30314_15_gram10_run0 : Option (Grid 12) := box30314_15_gram10_run0Rows.map Grid.ofRows
private theorem box30314_15_gram10_run0_eq : (box30314_15_gram8_right.bind (run row30314Orientation.signs 32 0x43213120321031a84298219882b6b2a6a286a295ba94b294819491849182815286a19281825142513120321054b831a8b498a498a3984398a195218581946194918481528251)) = box30314_15_gram10_run0 := by decide +kernel

private def box30314_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram10_run0.bind (run row30314Orientation.signs 3 0x432131203210))).map Grid.toRows)
private def box30314_15_gram10_run32 : Option (Grid 12) := box30314_15_gram10_run32Rows.map Grid.ofRows
private theorem box30314_15_gram10_run32_eq : (box30314_15_gram10_run0.bind (run row30314Orientation.signs 3 0x432131203210)) = box30314_15_gram10_run32 := by decide +kernel

private theorem box30314_15_gram10_run : box30314_15_gram8_right.bind (run row30314Orientation.signs 35 0x43213120321031a84298219882b6b2a6a286a295ba94b294819491849182815286a19281825142513120321054b831a8b498a498a3984398a195218581946194918481528251) = box30314_15_gram10_run32 :=
  run_from_eq row30314Orientation.signs 32 3 0x43213120321031a84298219882b6b2a6a286a295ba94b294819491849182815286a19281825142513120321054b831a8b498a498a3984398a195218581946194918481528251 box30314_15_gram10_run0_eq (box30314_15_gram10_run32_eq)

def box30314_15_gram10 : Tree 12 := .close 35 0x43213120321031a84298219882b6b2a6a286a295ba94b294819491849182815286a19281825142513120321054b831a8b498a498a3984398a195218581946194918481528251
private theorem box30314_15_gram10_checked : box30314_15_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box30314_15_gram10_run (by decide +kernel)

def box30314_15_gram8 : Tree 12 := .split 38 0x8152825121948152825182b6b29442512194425142a68294219464a16172615265a142a661a4617464726152425172a571952185829481942194425175a954a921a982a642a691a5a29591a4 8 9 (82433318673010) box30314_15_gram9 box30314_15_gram10
private theorem box30314_15_gram8_checked : box30314_15_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box30314_15_gram8_run box30314_15_gram8_left_eq box30314_15_gram8_right_eq box30314_15_gram9_checked box30314_15_gram10_checked

private def box30314_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram7_right.bind (run row30314Orientation.signs 22 0x82b6b2944251312021944251219442512194425142a6b29696a443b964b893a753a786a975a964a954a9a398))).map Grid.toRows)
private def box30314_15_gram11_run0 : Option (Grid 12) := box30314_15_gram11_run0Rows.map Grid.ofRows
private theorem box30314_15_gram11_run0_eq : (box30314_15_gram7_right.bind (run row30314Orientation.signs 22 0x82b6b2944251312021944251219442512194425142a6b29696a443b964b893a753a786a975a964a954a9a398)) = box30314_15_gram11_run0 := by decide +kernel

private theorem box30314_15_gram11_run : box30314_15_gram7_right.bind (run row30314Orientation.signs 22 0x82b6b2944251312021944251219442512194425142a6b29696a443b964b893a753a786a975a964a954a9a398) = box30314_15_gram11_run0 :=
  box30314_15_gram11_run0_eq

private def box30314_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram11_run0 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box30314_15_gram11_left : Option (Grid 12) := box30314_15_gram11_leftRows.map Grid.ofRows
private theorem box30314_15_gram11_left_eq : splitChild? row30314Orientation.signs box30314_15_gram11_run0 0 0 8 9 (82433318673010) false = box30314_15_gram11_left := by decide +kernel

private def box30314_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram11_run0 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box30314_15_gram11_right : Option (Grid 12) := box30314_15_gram11_rightRows.map Grid.ofRows
private theorem box30314_15_gram11_right_eq : splitChild? row30314Orientation.signs box30314_15_gram11_run0 0 0 8 9 (82433318673010) true = box30314_15_gram11_right := by decide +kernel

private def box30314_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram11_left.bind (run row30314Orientation.signs 32 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b29482942194425131203210429882b63195b294829461942194918481526152425163984398429893a782b6b29482942194425187a954b863a8b498b398a3985398))).map Grid.toRows)
private def box30314_15_gram12_run0 : Option (Grid 12) := box30314_15_gram12_run0Rows.map Grid.ofRows
private theorem box30314_15_gram12_run0_eq : (box30314_15_gram11_left.bind (run row30314Orientation.signs 32 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b29482942194425131203210429882b63195b294829461942194918481526152425163984398429893a782b6b29482942194425187a954b863a8b498b398a3985398)) = box30314_15_gram12_run0 := by decide +kernel

private def box30314_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram12_run0.bind (run row30314Orientation.signs 32 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b294))).map Grid.toRows)
private def box30314_15_gram12_run32 : Option (Grid 12) := box30314_15_gram12_run32Rows.map Grid.ofRows
private theorem box30314_15_gram12_run32_eq : (box30314_15_gram12_run0.bind (run row30314Orientation.signs 32 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b294)) = box30314_15_gram12_run32 := by decide +kernel

private def box30314_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram12_run32.bind (run row30314Orientation.signs 32 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b131203210))).map Grid.toRows)
private def box30314_15_gram12_run64 : Option (Grid 12) := box30314_15_gram12_run64Rows.map Grid.ofRows
private theorem box30314_15_gram12_run64_eq : (box30314_15_gram12_run32.bind (run row30314Orientation.signs 32 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b131203210)) = box30314_15_gram12_run64 := by decide +kernel

private def box30314_15_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram12_run64.bind (run row30314Orientation.signs 6 0xa194a164916496b361b331b2))).map Grid.toRows)
private def box30314_15_gram12_run96 : Option (Grid 12) := box30314_15_gram12_run96Rows.map Grid.ofRows
private theorem box30314_15_gram12_run96_eq : (box30314_15_gram12_run64.bind (run row30314Orientation.signs 6 0xa194a164916496b361b331b2)) = box30314_15_gram12_run96 := by decide +kernel

private theorem box30314_15_gram12_run : box30314_15_gram11_left.bind (run row30314Orientation.signs 102 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b29482942194425131203210429882b63195b294829461942194918481526152425163984398429893a782b6b29482942194425187a954b863a8b498b398a3985398) = box30314_15_gram12_run96 :=
  run_from_eq row30314Orientation.signs 32 70 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b29482942194425131203210429882b63195b294829461942194918481526152425163984398429893a782b6b29482942194425187a954b863a8b498b398a3985398 box30314_15_gram12_run0_eq (run_from_eq row30314Orientation.signs 32 38 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b294 box30314_15_gram12_run32_eq (run_from_eq row30314Orientation.signs 32 6 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b131203210 box30314_15_gram12_run64_eq (box30314_15_gram12_run96_eq)))

def box30314_15_gram12 : Tree 12 := .close 102 0xa194a164916496b361b331b29382b362615265326432b13263b132b14251b2313120321063983176217671957285b1946194918496b365b3b2637263b163716381526152653263b13120321082b6b2948294b19421949184318465b3b2636392538281526152425131203210429882b6b29482942194318465b363928152425131203210429882b67195b29482942194425131203210429882b63195b294829461942194918481526152425163984398429893a782b6b29482942194425187a954b863a8b498b398a3985398
private theorem box30314_15_gram12_checked : box30314_15_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_15_gram12_run (by decide +kernel)

private def box30314_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram11_right.bind (run row30314Orientation.signs 32 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132321096b864b863a8b3984398429893a782b6b296319596a4b2948294b184918465b3815242513120321086a964b854b863a8b498b398a3985398218582948194))).map Grid.toRows)
private def box30314_15_gram13_run0 : Option (Grid 12) := box30314_15_gram13_run0Rows.map Grid.ofRows
private theorem box30314_15_gram13_run0_eq : (box30314_15_gram11_right.bind (run row30314Orientation.signs 32 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132321096b864b863a8b3984398429893a782b6b296319596a4b2948294b184918465b3815242513120321086a964b854b863a8b498b398a3985398218582948194)) = box30314_15_gram13_run0 := by decide +kernel

private def box30314_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram13_run0.bind (run row30314Orientation.signs 28 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132))).map Grid.toRows)
private def box30314_15_gram13_run32 : Option (Grid 12) := box30314_15_gram13_run32Rows.map Grid.ofRows
private theorem box30314_15_gram13_run32_eq : (box30314_15_gram13_run0.bind (run row30314Orientation.signs 28 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132)) = box30314_15_gram13_run32 := by decide +kernel

private theorem box30314_15_gram13_run : box30314_15_gram11_right.bind (run row30314Orientation.signs 60 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132321096b864b863a8b3984398429893a782b6b296319596a4b2948294b184918465b3815242513120321086a964b854b863a8b498b398a3985398218582948194) = box30314_15_gram13_run32 :=
  run_from_eq row30314Orientation.signs 32 28 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132321096b864b863a8b3984398429893a782b6b296319596a4b2948294b184918465b3815242513120321086a964b854b863a8b498b398a3985398218582948194 box30314_15_gram13_run0_eq (box30314_15_gram13_run32_eq)

def box30314_15_gram13 : Tree 12 := .close 60 0x31b6b19491646492918281526152653263b142513120321054b8219882b6b296b294b19461949184318496b365b3b593639281526152b132321096b864b863a8b3984398429893a782b6b296319596a4b2948294b184918465b3815242513120321086a964b854b863a8b498b398a3985398218582948194
private theorem box30314_15_gram13_checked : box30314_15_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_15_gram13_run (by decide +kernel)

def box30314_15_gram11 : Tree 12 := .split 22 0x82b6b2944251312021944251219442512194425142a6b29696a443b964b893a753a786a975a964a954a9a398 8 9 (82433318673010) box30314_15_gram12 box30314_15_gram13
private theorem box30314_15_gram11_checked : box30314_15_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30314_15_gram11_run box30314_15_gram11_left_eq box30314_15_gram11_right_eq box30314_15_gram12_checked box30314_15_gram13_checked

def box30314_15_gram7 : Tree 12 := .split 2 0x54b8b498 9 10 (95368152781448) box30314_15_gram8 box30314_15_gram11
private theorem box30314_15_gram7_checked : box30314_15_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_15_gram7_run box30314_15_gram7_left_eq box30314_15_gram7_right_eq box30314_15_gram8_checked box30314_15_gram11_checked

private def box30314_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram6_right.bind (run row30314Orientation.signs 11 0x96b864b8219882a642a686a964b854b8b498a3988194))).map Grid.toRows)
private def box30314_15_gram14_run0 : Option (Grid 12) := box30314_15_gram14_run0Rows.map Grid.ofRows
private theorem box30314_15_gram14_run0_eq : (box30314_15_gram6_right.bind (run row30314Orientation.signs 11 0x96b864b8219882a642a686a964b854b8b498a3988194)) = box30314_15_gram14_run0 := by decide +kernel

private theorem box30314_15_gram14_run : box30314_15_gram6_right.bind (run row30314Orientation.signs 11 0x96b864b8219882a642a686a964b854b8b498a3988194) = box30314_15_gram14_run0 :=
  box30314_15_gram14_run0_eq

private def box30314_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram14_run0 0 0 9 10 (95368152781448) false).map Grid.toRows)
private def box30314_15_gram14_left : Option (Grid 12) := box30314_15_gram14_leftRows.map Grid.ofRows
private theorem box30314_15_gram14_left_eq : splitChild? row30314Orientation.signs box30314_15_gram14_run0 0 0 9 10 (95368152781448) false = box30314_15_gram14_left := by decide +kernel

private def box30314_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_15_gram14_run0 0 0 9 10 (95368152781448) true).map Grid.toRows)
private def box30314_15_gram14_right : Option (Grid 12) := box30314_15_gram14_rightRows.map Grid.ofRows
private theorem box30314_15_gram14_right_eq : splitChild? row30314Orientation.signs box30314_15_gram14_run0 0 0 9 10 (95368152781448) true = box30314_15_gram14_right := by decide +kernel

private def box30314_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram14_left.bind (run row30314Orientation.signs 31 0x81b6b19481946194918491826472617281526152b132825142513120321031a8319872a5719521858294b19481942194425175a954a982a691a5a29591a4))).map Grid.toRows)
private def box30314_15_gram15_run0 : Option (Grid 12) := box30314_15_gram15_run0Rows.map Grid.ofRows
private theorem box30314_15_gram15_run0_eq : (box30314_15_gram14_left.bind (run row30314Orientation.signs 31 0x81b6b19481946194918491826472617281526152b132825142513120321031a8319872a5719521858294b19481942194425175a954a982a691a5a29591a4)) = box30314_15_gram15_run0 := by decide +kernel

private theorem box30314_15_gram15_run : box30314_15_gram14_left.bind (run row30314Orientation.signs 31 0x81b6b19481946194918491826472617281526152b132825142513120321031a8319872a5719521858294b19481942194425175a954a982a691a5a29591a4) = box30314_15_gram15_run0 :=
  box30314_15_gram15_run0_eq

def box30314_15_gram15 : Tree 12 := .close 31 0x81b6b19481946194918491826472617281526152b132825142513120321031a8319872a5719521858294b19481942194425175a954a982a691a5a29591a4
private theorem box30314_15_gram15_checked : box30314_15_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_15_gram15_run (by decide +kernel)

private def box30314_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram14_right.bind (run row30314Orientation.signs 23 0x926464929642425196b864b854b742a6218582942194b793425186a975a964a954a9b39893a7829696a421944251))).map Grid.toRows)
private def box30314_15_gram16_run0 : Option (Grid 12) := box30314_15_gram16_run0Rows.map Grid.ofRows
private theorem box30314_15_gram16_run0_eq : (box30314_15_gram14_right.bind (run row30314Orientation.signs 23 0x926464929642425196b864b854b742a6218582942194b793425186a975a964a954a9b39893a7829696a421944251)) = box30314_15_gram16_run0 := by decide +kernel

private theorem box30314_15_gram16_run : box30314_15_gram14_right.bind (run row30314Orientation.signs 23 0x926464929642425196b864b854b742a6218582942194b793425186a975a964a954a9b39893a7829696a421944251) = box30314_15_gram16_run0 :=
  box30314_15_gram16_run0_eq

def box30314_15_gram16 : Tree 12 := .close 23 0x926464929642425196b864b854b742a6218582942194b793425186a975a964a954a9b39893a7829696a421944251
private theorem box30314_15_gram16_checked : box30314_15_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_15_gram16_run (by decide +kernel)

def box30314_15_gram14 : Tree 12 := .split 11 0x96b864b8219882a642a686a964b854b8b498a3988194 9 10 (95368152781448) box30314_15_gram15 box30314_15_gram16
private theorem box30314_15_gram14_checked : box30314_15_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30314_15_gram14_run box30314_15_gram14_left_eq box30314_15_gram14_right_eq box30314_15_gram15_checked box30314_15_gram16_checked

def box30314_15_gram6 : Tree 12 := .split 8 0xb29696a464b842b986a964a921a9b296 8 9 (92944708016892) box30314_15_gram7 box30314_15_gram14
private theorem box30314_15_gram6_checked : box30314_15_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_15_gram6_run box30314_15_gram6_left_eq box30314_15_gram6_right_eq box30314_15_gram7_checked box30314_15_gram14_checked

def box30314_15_gram4 : Tree 12 := .split 3 0x86a9b498a398 9 10 (74830063046596) box30314_15_gram5 box30314_15_gram6
private theorem box30314_15_gram4_checked : box30314_15_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_15_gram4_run box30314_15_gram4_left_eq box30314_15_gram4_right_eq box30314_15_gram5_checked box30314_15_gram6_checked

def box30314_15_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (71921929329129) box30314_15_gram3 box30314_15_gram4
private theorem box30314_15_gram2_checked : box30314_15_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_15_gram2_run box30314_15_gram2_left_eq box30314_15_gram2_right_eq box30314_15_gram3_checked box30314_15_gram4_checked

private def box30314_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram1_right.bind (run row30314Orientation.signs 32 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba946194219465925492615265a1425192a591a461942194549221ba75a954a993a742a6a496b296a2964296a19596a461a4a96464b8b19486a9b4a964a9a39863b7a39791a4ba94))).map Grid.toRows)
private def box30314_15_gram17_run0 : Option (Grid 12) := box30314_15_gram17_run0Rows.map Grid.ofRows
private theorem box30314_15_gram17_run0_eq : (box30314_15_gram1_right.bind (run row30314Orientation.signs 32 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba946194219465925492615265a1425192a591a461942194549221ba75a954a993a742a6a496b296a2964296a19596a461a4a96464b8b19486a9b4a964a9a39863b7a39791a4ba94)) = box30314_15_gram17_run0 := by decide +kernel

private def box30314_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram17_run0.bind (run row30314Orientation.signs 32 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba94619421946592))).map Grid.toRows)
private def box30314_15_gram17_run32 : Option (Grid 12) := box30314_15_gram17_run32Rows.map Grid.ofRows
private theorem box30314_15_gram17_run32_eq : (box30314_15_gram17_run0.bind (run row30314Orientation.signs 32 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba94619421946592)) = box30314_15_gram17_run32 := by decide +kernel

private def box30314_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram17_run32.bind (run row30314Orientation.signs 6 0x9164916261529642653265a1))).map Grid.toRows)
private def box30314_15_gram17_run64 : Option (Grid 12) := box30314_15_gram17_run64Rows.map Grid.ofRows
private theorem box30314_15_gram17_run64_eq : (box30314_15_gram17_run32.bind (run row30314Orientation.signs 6 0x9164916261529642653265a1)) = box30314_15_gram17_run64 := by decide +kernel

private theorem box30314_15_gram17_run : box30314_15_gram1_right.bind (run row30314Orientation.signs 70 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba946194219465925492615265a1425192a591a461942194549221ba75a954a993a742a6a496b296a2964296a19596a461a4a96464b8b19486a9b4a964a9a39863b7a39791a4ba94) = box30314_15_gram17_run64 :=
  run_from_eq row30314Orientation.signs 32 38 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba946194219465925492615265a1425192a591a461942194549221ba75a954a993a742a6a496b296a2964296a19596a461a4a96464b8b19486a9b4a964a9a39863b7a39791a4ba94 box30314_15_gram17_run0_eq (run_from_eq row30314Orientation.signs 32 6 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba94619421946592 box30314_15_gram17_run32_eq (box30314_15_gram17_run64_eq))

def box30314_15_gram17 : Tree 12 := .close 70 0x9164916261529642653265a14251532153203120321031ba63a853a742a691a621a6a19561945492639291626152a3b165a14251a24150213120321031baa19596a4b1a4ba946194219465925492615265a1425192a591a461942194549221ba75a954a993a742a6a496b296a2964296a19596a461a4a96464b8b19486a9b4a964a9a39863b7a39791a4ba94
private theorem box30314_15_gram17_checked : box30314_15_gram17.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box30314_15_gram17_run (by decide +kernel)

def box30314_15_gram1 : Tree 12 := .split 0 0x0 9 10 (115906242516301) box30314_15_gram2 box30314_15_gram17
private theorem box30314_15_gram1_checked : box30314_15_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_15_gram1_run box30314_15_gram1_left_eq box30314_15_gram1_right_eq box30314_15_gram2_checked box30314_15_gram17_checked

private def box30314_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_15_gram0_right.bind (run row30314Orientation.signs 16 0x52818251218585938293215331a893858194985353a77598a398539882959185))).map Grid.toRows)
private def box30314_15_gram18_run0 : Option (Grid 12) := box30314_15_gram18_run0Rows.map Grid.ofRows
private theorem box30314_15_gram18_run0_eq : (box30314_15_gram0_right.bind (run row30314Orientation.signs 16 0x52818251218585938293215331a893858194985353a77598a398539882959185)) = box30314_15_gram18_run0 := by decide +kernel

private theorem box30314_15_gram18_run : box30314_15_gram0_right.bind (run row30314Orientation.signs 16 0x52818251218585938293215331a893858194985353a77598a398539882959185) = box30314_15_gram18_run0 :=
  box30314_15_gram18_run0_eq

def box30314_15_gram18 : Tree 12 := .close 16 0x52818251218585938293215331a893858194985353a77598a398539882959185
private theorem box30314_15_gram18_checked : box30314_15_gram18.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box30314_15_gram18_run (by decide +kernel)

def box30314_15_gram0 : Tree 12 := .split 1 0x6592 8 9 (113967486704656) box30314_15_gram1 box30314_15_gram18
private theorem box30314_15_gram0_checked : box30314_15_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_15_start = true :=
  Tree.checkToFrom_split_eq box30314_15_gram0_run box30314_15_gram0_left_eq box30314_15_gram0_right_eq box30314_15_gram1_checked box30314_15_gram18_checked

def box30314_15 : CoherenceTree 12 := .box box30314_15_gram0

theorem box30314_15_checked : box30314_15.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30314_15_gram0)
    box30314_15_start_eq box30314_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
