module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12864_9_start : Option (Grid 12) := box12864_9_startRows.map Grid.ofRows
private theorem box12864_9_start_eq : (some (angleStart row12864Pattern row12864Cuts (207112806300908, 207482242207841))) = box12864_9_start := by decide +kernel

private def box12864_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_start.bind (run row12864Orientation.signs 19 0x91a221303210ba752130321075ba8295ba7540312130321075ba85b743b763b4b17321303210))).map Grid.toRows)
private def box12864_9_gram0_run0 : Option (Grid 12) := box12864_9_gram0_run0Rows.map Grid.ofRows
private theorem box12864_9_gram0_run0_eq : (box12864_9_start.bind (run row12864Orientation.signs 19 0x91a221303210ba752130321075ba8295ba7540312130321075ba85b743b763b4b17321303210)) = box12864_9_gram0_run0 := by decide +kernel

private theorem box12864_9_gram0_run : box12864_9_start.bind (run row12864Orientation.signs 19 0x91a221303210ba752130321075ba8295ba7540312130321075ba85b743b763b4b17321303210) = box12864_9_gram0_run0 :=
  box12864_9_gram0_run0_eq

private def box12864_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram0_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box12864_9_gram0_left : Option (Grid 12) := box12864_9_gram0_leftRows.map Grid.ofRows
private theorem box12864_9_gram0_left_eq : splitChild? row12864Orientation.signs box12864_9_gram0_run0 0 0 4 6 (-115399824534878) false = box12864_9_gram0_left := by decide +kernel

private def box12864_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram0_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box12864_9_gram0_right : Option (Grid 12) := box12864_9_gram0_rightRows.map Grid.ofRows
private theorem box12864_9_gram0_right_eq : splitChild? row12864Orientation.signs box12864_9_gram0_run0 0 0 4 6 (-115399824534878) true = box12864_9_gram0_right := by decide +kernel

private def box12864_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram0_left.bind (run row12864Orientation.signs 3 0x403143b663b4))).map Grid.toRows)
private def box12864_9_gram1_run0 : Option (Grid 12) := box12864_9_gram1_run0Rows.map Grid.ofRows
private theorem box12864_9_gram1_run0_eq : (box12864_9_gram0_left.bind (run row12864Orientation.signs 3 0x403143b663b4)) = box12864_9_gram1_run0 := by decide +kernel

private theorem box12864_9_gram1_run : box12864_9_gram0_left.bind (run row12864Orientation.signs 3 0x403143b663b4) = box12864_9_gram1_run0 :=
  box12864_9_gram1_run0_eq

private def box12864_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram1_run0 0 0 5 6 (76214010964716) false).map Grid.toRows)
private def box12864_9_gram1_left : Option (Grid 12) := box12864_9_gram1_leftRows.map Grid.ofRows
private theorem box12864_9_gram1_left_eq : splitChild? row12864Orientation.signs box12864_9_gram1_run0 0 0 5 6 (76214010964716) false = box12864_9_gram1_left := by decide +kernel

private def box12864_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram1_run0 0 0 5 6 (76214010964716) true).map Grid.toRows)
private def box12864_9_gram1_right : Option (Grid 12) := box12864_9_gram1_rightRows.map Grid.ofRows
private theorem box12864_9_gram1_right_eq : splitChild? row12864Orientation.signs box12864_9_gram1_run0 0 0 5 6 (76214010964716) true = box12864_9_gram1_right := by decide +kernel

private def box12864_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram1_left.bind (run row12864Orientation.signs 25 0x42baa2b5ba75426565b2ba4275ba42bab265426565b2ba75b26565b2ba4275bab265426565b2ba4242bab265426565b2b265))).map Grid.toRows)
private def box12864_9_gram2_run0 : Option (Grid 12) := box12864_9_gram2_run0Rows.map Grid.ofRows
private theorem box12864_9_gram2_run0_eq : (box12864_9_gram1_left.bind (run row12864Orientation.signs 25 0x42baa2b5ba75426565b2ba4275ba42bab265426565b2ba75b26565b2ba4275bab265426565b2ba4242bab265426565b2b265)) = box12864_9_gram2_run0 := by decide +kernel

private theorem box12864_9_gram2_run : box12864_9_gram1_left.bind (run row12864Orientation.signs 25 0x42baa2b5ba75426565b2ba4275ba42bab265426565b2ba75b26565b2ba4275bab265426565b2ba4242bab265426565b2b265) = box12864_9_gram2_run0 :=
  box12864_9_gram2_run0_eq

private def box12864_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram2_run0 0 0 4 6 (-161220154509909) false).map Grid.toRows)
private def box12864_9_gram2_left : Option (Grid 12) := box12864_9_gram2_leftRows.map Grid.ofRows
private theorem box12864_9_gram2_left_eq : splitChild? row12864Orientation.signs box12864_9_gram2_run0 0 0 4 6 (-161220154509909) false = box12864_9_gram2_left := by decide +kernel

private def box12864_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram2_run0 0 0 4 6 (-161220154509909) true).map Grid.toRows)
private def box12864_9_gram2_right : Option (Grid 12) := box12864_9_gram2_rightRows.map Grid.ofRows
private theorem box12864_9_gram2_right_eq : splitChild? row12864Orientation.signs box12864_9_gram2_run0 0 0 4 6 (-161220154509909) true = box12864_9_gram2_right := by decide +kernel

private def box12864_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram2_left.bind (run row12864Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12864_9_gram3_run0 : Option (Grid 12) := box12864_9_gram3_run0Rows.map Grid.ofRows
private theorem box12864_9_gram3_run0_eq : (box12864_9_gram2_left.bind (run row12864Orientation.signs 1 0x6042)) = box12864_9_gram3_run0 := by decide +kernel

private theorem box12864_9_gram3_run : box12864_9_gram2_left.bind (run row12864Orientation.signs 1 0x6042) = box12864_9_gram3_run0 :=
  box12864_9_gram3_run0_eq

def box12864_9_gram3 : Tree 12 := .close 1 0x6042
private theorem box12864_9_gram3_checked : box12864_9_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram3_run (by decide +kernel)

private def box12864_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram2_right.bind (run row12864Orientation.signs 32 0xb64343b2b43243212130321021b661b4b463b162b34243212130321021b661b4b164b1a22130321021a9ba756194a96491a2a67175baa2b5b4a561b46194a964b364a654b1a291a2ba42))).map Grid.toRows)
private def box12864_9_gram4_run0 : Option (Grid 12) := box12864_9_gram4_run0Rows.map Grid.ofRows
private theorem box12864_9_gram4_run0_eq : (box12864_9_gram2_right.bind (run row12864Orientation.signs 32 0xb64343b2b43243212130321021b661b4b463b162b34243212130321021b661b4b164b1a22130321021a9ba756194a96491a2a67175baa2b5b4a561b46194a964b364a654b1a291a2ba42)) = box12864_9_gram4_run0 := by decide +kernel

private def box12864_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram4_run0.bind (run row12864Orientation.signs 5 0xb64343b2b43243212130))).map Grid.toRows)
private def box12864_9_gram4_run32 : Option (Grid 12) := box12864_9_gram4_run32Rows.map Grid.ofRows
private theorem box12864_9_gram4_run32_eq : (box12864_9_gram4_run0.bind (run row12864Orientation.signs 5 0xb64343b2b43243212130)) = box12864_9_gram4_run32 := by decide +kernel

private theorem box12864_9_gram4_run : box12864_9_gram2_right.bind (run row12864Orientation.signs 37 0xb64343b2b43243212130321021b661b4b463b162b34243212130321021b661b4b164b1a22130321021a9ba756194a96491a2a67175baa2b5b4a561b46194a964b364a654b1a291a2ba42) = box12864_9_gram4_run32 :=
  run_from_eq row12864Orientation.signs 32 5 0xb64343b2b43243212130321021b661b4b463b162b34243212130321021b661b4b164b1a22130321021a9ba756194a96491a2a67175baa2b5b4a561b46194a964b364a654b1a291a2ba42 box12864_9_gram4_run0_eq (box12864_9_gram4_run32_eq)

def box12864_9_gram4 : Tree 12 := .close 37 0xb64343b2b43243212130321021b661b4b463b162b34243212130321021b661b4b164b1a22130321021a9ba756194a96491a2a67175baa2b5b4a561b46194a964b364a654b1a291a2ba42
private theorem box12864_9_gram4_checked : box12864_9_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram4_run (by decide +kernel)

def box12864_9_gram2 : Tree 12 := .split 25 0x42baa2b5ba75426565b2ba4275ba42bab265426565b2ba75b26565b2ba4275bab265426565b2ba4242bab265426565b2b265 4 6 (-161220154509909) box12864_9_gram3 box12864_9_gram4
private theorem box12864_9_gram2_checked : box12864_9_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram2_run box12864_9_gram2_left_eq box12864_9_gram2_right_eq box12864_9_gram3_checked box12864_9_gram4_checked

private def box12864_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram1_right.bind (run row12864Orientation.signs 15 0x321021a93265a9645364a654645365435362324043b77465426565a45364))).map Grid.toRows)
private def box12864_9_gram5_run0 : Option (Grid 12) := box12864_9_gram5_run0Rows.map Grid.ofRows
private theorem box12864_9_gram5_run0_eq : (box12864_9_gram1_right.bind (run row12864Orientation.signs 15 0x321021a93265a9645364a654645365435362324043b77465426565a45364)) = box12864_9_gram5_run0 := by decide +kernel

private theorem box12864_9_gram5_run : box12864_9_gram1_right.bind (run row12864Orientation.signs 15 0x321021a93265a9645364a654645365435362324043b77465426565a45364) = box12864_9_gram5_run0 :=
  box12864_9_gram5_run0_eq

def box12864_9_gram5 : Tree 12 := .close 15 0x321021a93265a9645364a654645365435362324043b77465426565a45364
private theorem box12864_9_gram5_checked : box12864_9_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram5_run (by decide +kernel)

def box12864_9_gram1 : Tree 12 := .split 3 0x403143b663b4 5 6 (76214010964716) box12864_9_gram2 box12864_9_gram5
private theorem box12864_9_gram1_checked : box12864_9_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram1_run box12864_9_gram1_left_eq box12864_9_gram1_right_eq box12864_9_gram2_checked box12864_9_gram5_checked

private theorem box12864_9_gram6_run : box12864_9_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_9_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_9_gram0_right

private def box12864_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram0_right 0 0 5 6 (102884888789238) false).map Grid.toRows)
private def box12864_9_gram6_left : Option (Grid 12) := box12864_9_gram6_leftRows.map Grid.ofRows
private theorem box12864_9_gram6_left_eq : splitChild? row12864Orientation.signs box12864_9_gram0_right 0 0 5 6 (102884888789238) false = box12864_9_gram6_left := by decide +kernel

private def box12864_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram0_right 0 0 5 6 (102884888789238) true).map Grid.toRows)
private def box12864_9_gram6_right : Option (Grid 12) := box12864_9_gram6_rightRows.map Grid.ofRows
private theorem box12864_9_gram6_right_eq : splitChild? row12864Orientation.signs box12864_9_gram0_right 0 0 5 6 (102884888789238) true = box12864_9_gram6_right := by decide +kernel

private theorem box12864_9_gram7_run : box12864_9_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_9_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_9_gram6_left

private def box12864_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram6_left 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box12864_9_gram7_left : Option (Grid 12) := box12864_9_gram7_leftRows.map Grid.ofRows
private theorem box12864_9_gram7_left_eq : splitChild? row12864Orientation.signs box12864_9_gram6_left 0 0 4 6 (-69358615698396) false = box12864_9_gram7_left := by decide +kernel

private def box12864_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram6_left 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box12864_9_gram7_right : Option (Grid 12) := box12864_9_gram7_rightRows.map Grid.ofRows
private theorem box12864_9_gram7_right_eq : splitChild? row12864Orientation.signs box12864_9_gram6_left 0 0 4 6 (-69358615698396) true = box12864_9_gram7_right := by decide +kernel

private theorem box12864_9_gram8_run : box12864_9_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_9_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_9_gram7_left

private def box12864_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram7_left 0 0 5 6 (63101147825576) false).map Grid.toRows)
private def box12864_9_gram8_left : Option (Grid 12) := box12864_9_gram8_leftRows.map Grid.ofRows
private theorem box12864_9_gram8_left_eq : splitChild? row12864Orientation.signs box12864_9_gram7_left 0 0 5 6 (63101147825576) false = box12864_9_gram8_left := by decide +kernel

private def box12864_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram7_left 0 0 5 6 (63101147825576) true).map Grid.toRows)
private def box12864_9_gram8_right : Option (Grid 12) := box12864_9_gram8_rightRows.map Grid.ofRows
private theorem box12864_9_gram8_right_eq : splitChild? row12864Orientation.signs box12864_9_gram7_left 0 0 5 6 (63101147825576) true = box12864_9_gram8_right := by decide +kernel

private def box12864_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram8_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_9_gram9_run0 : Option (Grid 12) := box12864_9_gram9_run0Rows.map Grid.ofRows
private theorem box12864_9_gram9_run0_eq : (box12864_9_gram8_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_9_gram9_run0 := by decide +kernel

private theorem box12864_9_gram9_run : box12864_9_gram8_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_9_gram9_run0 :=
  box12864_9_gram9_run0_eq

def box12864_9_gram9 : Tree 12 := .close 1 0xb265
private theorem box12864_9_gram9_checked : box12864_9_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram9_run (by decide +kernel)

private def box12864_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram8_right.bind (run row12864Orientation.signs 12 0xa671619491a2a964a67161b46194b1a291a2b265a964a654))).map Grid.toRows)
private def box12864_9_gram10_run0 : Option (Grid 12) := box12864_9_gram10_run0Rows.map Grid.ofRows
private theorem box12864_9_gram10_run0_eq : (box12864_9_gram8_right.bind (run row12864Orientation.signs 12 0xa671619491a2a964a67161b46194b1a291a2b265a964a654)) = box12864_9_gram10_run0 := by decide +kernel

private theorem box12864_9_gram10_run : box12864_9_gram8_right.bind (run row12864Orientation.signs 12 0xa671619491a2a964a67161b46194b1a291a2b265a964a654) = box12864_9_gram10_run0 :=
  box12864_9_gram10_run0_eq

private def box12864_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram10_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box12864_9_gram10_left : Option (Grid 12) := box12864_9_gram10_leftRows.map Grid.ofRows
private theorem box12864_9_gram10_left_eq : splitChild? row12864Orientation.signs box12864_9_gram10_run0 0 0 4 6 (-92379220116637) false = box12864_9_gram10_left := by decide +kernel

private def box12864_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram10_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box12864_9_gram10_right : Option (Grid 12) := box12864_9_gram10_rightRows.map Grid.ofRows
private theorem box12864_9_gram10_right_eq : splitChild? row12864Orientation.signs box12864_9_gram10_run0 0 0 4 6 (-92379220116637) true = box12864_9_gram10_right := by decide +kernel

private def box12864_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram10_left.bind (run row12864Orientation.signs 22 0x312021b661b4b162615251322130321021b6b164516461a253626152a6712130321021a963b46194a9645164))).map Grid.toRows)
private def box12864_9_gram11_run0 : Option (Grid 12) := box12864_9_gram11_run0Rows.map Grid.ofRows
private theorem box12864_9_gram11_run0_eq : (box12864_9_gram10_left.bind (run row12864Orientation.signs 22 0x312021b661b4b162615251322130321021b6b164516461a253626152a6712130321021a963b46194a9645164)) = box12864_9_gram11_run0 := by decide +kernel

private theorem box12864_9_gram11_run : box12864_9_gram10_left.bind (run row12864Orientation.signs 22 0x312021b661b4b162615251322130321021b6b164516461a253626152a6712130321021a963b46194a9645164) = box12864_9_gram11_run0 :=
  box12864_9_gram11_run0_eq

def box12864_9_gram11 : Tree 12 := .close 22 0x312021b661b4b162615251322130321021b6b164516461a253626152a6712130321021a963b46194a9645164
private theorem box12864_9_gram11_checked : box12864_9_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram11_run (by decide +kernel)

private def box12864_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram10_right.bind (run row12864Orientation.signs 6 0x2130321021a9a964a6716194))).map Grid.toRows)
private def box12864_9_gram12_run0 : Option (Grid 12) := box12864_9_gram12_run0Rows.map Grid.ofRows
private theorem box12864_9_gram12_run0_eq : (box12864_9_gram10_right.bind (run row12864Orientation.signs 6 0x2130321021a9a964a6716194)) = box12864_9_gram12_run0 := by decide +kernel

private theorem box12864_9_gram12_run : box12864_9_gram10_right.bind (run row12864Orientation.signs 6 0x2130321021a9a964a6716194) = box12864_9_gram12_run0 :=
  box12864_9_gram12_run0_eq

private def box12864_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram12_run0 0 0 5 6 (82993018307407) false).map Grid.toRows)
private def box12864_9_gram12_left : Option (Grid 12) := box12864_9_gram12_leftRows.map Grid.ofRows
private theorem box12864_9_gram12_left_eq : splitChild? row12864Orientation.signs box12864_9_gram12_run0 0 0 5 6 (82993018307407) false = box12864_9_gram12_left := by decide +kernel

private def box12864_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram12_run0 0 0 5 6 (82993018307407) true).map Grid.toRows)
private def box12864_9_gram12_right : Option (Grid 12) := box12864_9_gram12_rightRows.map Grid.ofRows
private theorem box12864_9_gram12_right_eq : splitChild? row12864Orientation.signs box12864_9_gram12_run0 0 0 5 6 (82993018307407) true = box12864_9_gram12_right := by decide +kernel

private def box12864_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram12_left.bind (run row12864Orientation.signs 21 0xa1655162a6712130321021a6a26565a4a1645164a6712130321061a7a1642130321021a961a7a964a654))).map Grid.toRows)
private def box12864_9_gram13_run0 : Option (Grid 12) := box12864_9_gram13_run0Rows.map Grid.ofRows
private theorem box12864_9_gram13_run0_eq : (box12864_9_gram12_left.bind (run row12864Orientation.signs 21 0xa1655162a6712130321021a6a26565a4a1645164a6712130321061a7a1642130321021a961a7a964a654)) = box12864_9_gram13_run0 := by decide +kernel

private theorem box12864_9_gram13_run : box12864_9_gram12_left.bind (run row12864Orientation.signs 21 0xa1655162a6712130321021a6a26565a4a1645164a6712130321061a7a1642130321021a961a7a964a654) = box12864_9_gram13_run0 :=
  box12864_9_gram13_run0_eq

def box12864_9_gram13 : Tree 12 := .close 21 0xa1655162a6712130321021a6a26565a4a1645164a6712130321061a7a1642130321021a961a7a964a654
private theorem box12864_9_gram13_checked : box12864_9_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram13_run (by decide +kernel)

private def box12864_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram12_right.bind (run row12864Orientation.signs 6 0x63b461b4b1a25362b465b265))).map Grid.toRows)
private def box12864_9_gram14_run0 : Option (Grid 12) := box12864_9_gram14_run0Rows.map Grid.ofRows
private theorem box12864_9_gram14_run0_eq : (box12864_9_gram12_right.bind (run row12864Orientation.signs 6 0x63b461b4b1a25362b465b265)) = box12864_9_gram14_run0 := by decide +kernel

private theorem box12864_9_gram14_run : box12864_9_gram12_right.bind (run row12864Orientation.signs 6 0x63b461b4b1a25362b465b265) = box12864_9_gram14_run0 :=
  box12864_9_gram14_run0_eq

private def box12864_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram14_run0 0 0 4 6 (-80868917907517) false).map Grid.toRows)
private def box12864_9_gram14_left : Option (Grid 12) := box12864_9_gram14_leftRows.map Grid.ofRows
private theorem box12864_9_gram14_left_eq : splitChild? row12864Orientation.signs box12864_9_gram14_run0 0 0 4 6 (-80868917907517) false = box12864_9_gram14_left := by decide +kernel

private def box12864_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram14_run0 0 0 4 6 (-80868917907517) true).map Grid.toRows)
private def box12864_9_gram14_right : Option (Grid 12) := box12864_9_gram14_rightRows.map Grid.ofRows
private theorem box12864_9_gram14_right_eq : splitChild? row12864Orientation.signs box12864_9_gram14_run0 0 0 4 6 (-80868917907517) true = box12864_9_gram14_right := by decide +kernel

private def box12864_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram14_left.bind (run row12864Orientation.signs 7 0x53626352321021a9a9645364a654))).map Grid.toRows)
private def box12864_9_gram15_run0 : Option (Grid 12) := box12864_9_gram15_run0Rows.map Grid.ofRows
private theorem box12864_9_gram15_run0_eq : (box12864_9_gram14_left.bind (run row12864Orientation.signs 7 0x53626352321021a9a9645364a654)) = box12864_9_gram15_run0 := by decide +kernel

private theorem box12864_9_gram15_run : box12864_9_gram14_left.bind (run row12864Orientation.signs 7 0x53626352321021a9a9645364a654) = box12864_9_gram15_run0 :=
  box12864_9_gram15_run0_eq

def box12864_9_gram15 : Tree 12 := .close 7 0x53626352321021a9a9645364a654
private theorem box12864_9_gram15_checked : box12864_9_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram15_run (by decide +kernel)

private def box12864_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram14_right.bind (run row12864Orientation.signs 19 0x6532321021b6b164635461a25362a6712130321021a9a29592656194a96495645364a164a654))).map Grid.toRows)
private def box12864_9_gram16_run0 : Option (Grid 12) := box12864_9_gram16_run0Rows.map Grid.ofRows
private theorem box12864_9_gram16_run0_eq : (box12864_9_gram14_right.bind (run row12864Orientation.signs 19 0x6532321021b6b164635461a25362a6712130321021a9a29592656194a96495645364a164a654)) = box12864_9_gram16_run0 := by decide +kernel

private theorem box12864_9_gram16_run : box12864_9_gram14_right.bind (run row12864Orientation.signs 19 0x6532321021b6b164635461a25362a6712130321021a9a29592656194a96495645364a164a654) = box12864_9_gram16_run0 :=
  box12864_9_gram16_run0_eq

def box12864_9_gram16 : Tree 12 := .close 19 0x6532321021b6b164635461a25362a6712130321021a9a29592656194a96495645364a164a654
private theorem box12864_9_gram16_checked : box12864_9_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram16_run (by decide +kernel)

def box12864_9_gram14 : Tree 12 := .split 6 0x63b461b4b1a25362b465b265 4 6 (-80868917907517) box12864_9_gram15 box12864_9_gram16
private theorem box12864_9_gram14_checked : box12864_9_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram14_run box12864_9_gram14_left_eq box12864_9_gram14_right_eq box12864_9_gram15_checked box12864_9_gram16_checked

def box12864_9_gram12 : Tree 12 := .split 6 0x2130321021a9a964a6716194 5 6 (82993018307407) box12864_9_gram13 box12864_9_gram14
private theorem box12864_9_gram12_checked : box12864_9_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram12_run box12864_9_gram12_left_eq box12864_9_gram12_right_eq box12864_9_gram13_checked box12864_9_gram14_checked

def box12864_9_gram10 : Tree 12 := .split 12 0xa671619491a2a964a67161b46194b1a291a2b265a964a654 4 6 (-92379220116637) box12864_9_gram11 box12864_9_gram12
private theorem box12864_9_gram10_checked : box12864_9_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram10_run box12864_9_gram10_left_eq box12864_9_gram10_right_eq box12864_9_gram11_checked box12864_9_gram12_checked

def box12864_9_gram8 : Tree 12 := .split 0 0x0 5 6 (63101147825576) box12864_9_gram9 box12864_9_gram10
private theorem box12864_9_gram8_checked : box12864_9_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram8_run box12864_9_gram8_left_eq box12864_9_gram8_right_eq box12864_9_gram9_checked box12864_9_gram10_checked

private theorem box12864_9_gram17_run : box12864_9_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_9_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_9_gram7_right

private def box12864_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram7_right 0 0 5 6 (63101147825576) false).map Grid.toRows)
private def box12864_9_gram17_left : Option (Grid 12) := box12864_9_gram17_leftRows.map Grid.ofRows
private theorem box12864_9_gram17_left_eq : splitChild? row12864Orientation.signs box12864_9_gram7_right 0 0 5 6 (63101147825576) false = box12864_9_gram17_left := by decide +kernel

private def box12864_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram7_right 0 0 5 6 (63101147825576) true).map Grid.toRows)
private def box12864_9_gram17_right : Option (Grid 12) := box12864_9_gram17_rightRows.map Grid.ofRows
private theorem box12864_9_gram17_right_eq : splitChild? row12864Orientation.signs box12864_9_gram7_right 0 0 5 6 (63101147825576) true = box12864_9_gram17_right := by decide +kernel

private def box12864_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram17_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_9_gram18_run0 : Option (Grid 12) := box12864_9_gram18_run0Rows.map Grid.ofRows
private theorem box12864_9_gram18_run0_eq : (box12864_9_gram17_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_9_gram18_run0 := by decide +kernel

private theorem box12864_9_gram18_run : box12864_9_gram17_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_9_gram18_run0 :=
  box12864_9_gram18_run0_eq

def box12864_9_gram18 : Tree 12 := .close 1 0xb265
private theorem box12864_9_gram18_checked : box12864_9_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram18_run (by decide +kernel)

private def box12864_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram17_right.bind (run row12864Orientation.signs 3 0xb1a242b6b265))).map Grid.toRows)
private def box12864_9_gram19_run0 : Option (Grid 12) := box12864_9_gram19_run0Rows.map Grid.ofRows
private theorem box12864_9_gram19_run0_eq : (box12864_9_gram17_right.bind (run row12864Orientation.signs 3 0xb1a242b6b265)) = box12864_9_gram19_run0 := by decide +kernel

private theorem box12864_9_gram19_run : box12864_9_gram17_right.bind (run row12864Orientation.signs 3 0xb1a242b6b265) = box12864_9_gram19_run0 :=
  box12864_9_gram19_run0_eq

private def box12864_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram19_run0 0 0 4 6 (-46338011280155) false).map Grid.toRows)
private def box12864_9_gram19_left : Option (Grid 12) := box12864_9_gram19_leftRows.map Grid.ofRows
private theorem box12864_9_gram19_left_eq : splitChild? row12864Orientation.signs box12864_9_gram19_run0 0 0 4 6 (-46338011280155) false = box12864_9_gram19_left := by decide +kernel

private def box12864_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram19_run0 0 0 4 6 (-46338011280155) true).map Grid.toRows)
private def box12864_9_gram19_right : Option (Grid 12) := box12864_9_gram19_rightRows.map Grid.ofRows
private theorem box12864_9_gram19_right_eq : splitChild? row12864Orientation.signs box12864_9_gram19_run0 0 0 4 6 (-46338011280155) true = box12864_9_gram19_right := by decide +kernel

private def box12864_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram19_left.bind (run row12864Orientation.signs 26 0x40314320a964a67140314320619491a240314320a964a6714031432061a7619491a2a6714031432061b46194a964a65440314320))).map Grid.toRows)
private def box12864_9_gram20_run0 : Option (Grid 12) := box12864_9_gram20_run0Rows.map Grid.ofRows
private theorem box12864_9_gram20_run0_eq : (box12864_9_gram19_left.bind (run row12864Orientation.signs 26 0x40314320a964a67140314320619491a240314320a964a6714031432061a7619491a2a6714031432061b46194a964a65440314320)) = box12864_9_gram20_run0 := by decide +kernel

private theorem box12864_9_gram20_run : box12864_9_gram19_left.bind (run row12864Orientation.signs 26 0x40314320a964a67140314320619491a240314320a964a6714031432061a7619491a2a6714031432061b46194a964a65440314320) = box12864_9_gram20_run0 :=
  box12864_9_gram20_run0_eq

private def box12864_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram20_run0 0 0 5 6 (82993018307407) false).map Grid.toRows)
private def box12864_9_gram20_left : Option (Grid 12) := box12864_9_gram20_leftRows.map Grid.ofRows
private theorem box12864_9_gram20_left_eq : splitChild? row12864Orientation.signs box12864_9_gram20_run0 0 0 5 6 (82993018307407) false = box12864_9_gram20_left := by decide +kernel

private def box12864_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram20_run0 0 0 5 6 (82993018307407) true).map Grid.toRows)
private def box12864_9_gram20_right : Option (Grid 12) := box12864_9_gram20_rightRows.map Grid.ofRows
private theorem box12864_9_gram20_right_eq : splitChild? row12864Orientation.signs box12864_9_gram20_run0 0 0 5 6 (82993018307407) true = box12864_9_gram20_right := by decide +kernel

private def box12864_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram20_left.bind (run row12864Orientation.signs 32 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a671905163a761a7a1946194a964916451644031a32121304320321061a791652165a1645164b062b9525042a67190414031432061a7b265426595a46194a964a65491a2))).map Grid.toRows)
private def box12864_9_gram21_run0 : Option (Grid 12) := box12864_9_gram21_run0Rows.map Grid.ofRows
private theorem box12864_9_gram21_run0_eq : (box12864_9_gram20_left.bind (run row12864Orientation.signs 32 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a671905163a761a7a1946194a964916451644031a32121304320321061a791652165a1645164b062b9525042a67190414031432061a7b265426595a46194a964a65491a2)) = box12864_9_gram21_run0 := by decide +kernel

private def box12864_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram21_run0.bind (run row12864Orientation.signs 21 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a6719051))).map Grid.toRows)
private def box12864_9_gram21_run32 : Option (Grid 12) := box12864_9_gram21_run32Rows.map Grid.ofRows
private theorem box12864_9_gram21_run32_eq : (box12864_9_gram21_run0.bind (run row12864Orientation.signs 21 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a6719051)) = box12864_9_gram21_run32 := by decide +kernel

private theorem box12864_9_gram21_run : box12864_9_gram20_left.bind (run row12864Orientation.signs 53 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a671905163a761a7a1946194a964916451644031a32121304320321061a791652165a1645164b062b9525042a67190414031432061a7b265426595a46194a964a65491a2) = box12864_9_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 21 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a671905163a761a7a1946194a964916451644031a32121304320321061a791652165a1645164b062b9525042a67190414031432061a7b265426595a46194a964a65491a2 box12864_9_gram21_run0_eq (box12864_9_gram21_run32_eq)

def box12864_9_gram21 : Tree 12 := .close 53 0x6075706570b465a460b250b2b06275a1a6717561b09874a671a6b96595a4a964a16451646043a671905163a761a7a1946194a964916451644031a32121304320321061a791652165a1645164b062b9525042a67190414031432061a7b265426595a46194a964a65491a2
private theorem box12864_9_gram21_checked : box12864_9_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram21_run (by decide +kernel)

private def box12864_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram20_right.bind (run row12864Orientation.signs 32 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a671324140312130432063956194516491a25362514232414031213043206395619491a25362324140312130432063b4a964a67132414031432085b68695b465b265426561949564536491a240314320))).map Grid.toRows)
private def box12864_9_gram22_run0 : Option (Grid 12) := box12864_9_gram22_run0Rows.map Grid.ofRows
private theorem box12864_9_gram22_run0_eq : (box12864_9_gram20_right.bind (run row12864Orientation.signs 32 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a671324140312130432063956194516491a25362514232414031213043206395619491a25362324140312130432063b4a964a67132414031432085b68695b465b265426561949564536491a240314320)) = box12864_9_gram22_run0 := by decide +kernel

private def box12864_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram22_run0.bind (run row12864Orientation.signs 32 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a6713241403121304320639561945164))).map Grid.toRows)
private def box12864_9_gram22_run32 : Option (Grid 12) := box12864_9_gram22_run32Rows.map Grid.ofRows
private theorem box12864_9_gram22_run32_eq : (box12864_9_gram22_run0.bind (run row12864Orientation.signs 32 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a6713241403121304320639561945164)) = box12864_9_gram22_run32 := by decide +kernel

private def box12864_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram22_run32.bind (run row12864Orientation.signs 32 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165))).map Grid.toRows)
private def box12864_9_gram22_run64 : Option (Grid 12) := box12864_9_gram22_run64Rows.map Grid.ofRows
private theorem box12864_9_gram22_run64_eq : (box12864_9_gram22_run32.bind (run row12864Orientation.signs 32 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165)) = box12864_9_gram22_run64 := by decide +kernel

private def box12864_9_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram22_run64.bind (run row12864Orientation.signs 2 0x82508520))).map Grid.toRows)
private def box12864_9_gram22_run96 : Option (Grid 12) := box12864_9_gram22_run96Rows.map Grid.ofRows
private theorem box12864_9_gram22_run96_eq : (box12864_9_gram22_run64.bind (run row12864Orientation.signs 2 0x82508520)) = box12864_9_gram22_run96 := by decide +kernel

private theorem box12864_9_gram22_run : box12864_9_gram20_right.bind (run row12864Orientation.signs 98 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a671324140312130432063956194516491a25362514232414031213043206395619491a25362324140312130432063b4a964a67132414031432085b68695b465b265426561949564536491a240314320) = box12864_9_gram22_run96 :=
  run_from_eq row12864Orientation.signs 32 66 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a671324140312130432063956194516491a25362514232414031213043206395619491a25362324140312130432063b4a964a67132414031432085b68695b465b265426561949564536491a240314320 box12864_9_gram22_run0_eq (run_from_eq row12864Orientation.signs 32 34 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a6713241403121304320639561945164 box12864_9_gram22_run32_eq (run_from_eq row12864Orientation.signs 32 2 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165 box12864_9_gram22_run64_eq (box12864_9_gram22_run96_eq)))

def box12864_9_gram22 : Tree 12 := .close 98 0x82508520508785b682b686b58695857387535362506275a18571705182312130321063752165a164817387536043536251625062615275a1a67121304320321063952165a1645164604353626152a67140312130321063952165a164516453626152a6713241213043206395a164516453626152a671324140312130432063956194516491a25362514232414031213043206395619491a25362324140312130432063b4a964a67132414031432085b68695b465b265426561949564536491a240314320
private theorem box12864_9_gram22_checked : box12864_9_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram22_run (by decide +kernel)

def box12864_9_gram20 : Tree 12 := .split 26 0x40314320a964a67140314320619491a240314320a964a6714031432061a7619491a2a6714031432061b46194a964a65440314320 5 6 (82993018307407) box12864_9_gram21 box12864_9_gram22
private theorem box12864_9_gram20_checked : box12864_9_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram20_run box12864_9_gram20_left_eq box12864_9_gram20_right_eq box12864_9_gram21_checked box12864_9_gram22_checked

private def box12864_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram19_right.bind (run row12864Orientation.signs 32 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043324140312130432063a732414031a3212130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b3645364a65440314320))).map Grid.toRows)
private def box12864_9_gram23_run0 : Option (Grid 12) := box12864_9_gram23_run0Rows.map Grid.ofRows
private theorem box12864_9_gram23_run0_eq : (box12864_9_gram19_right.bind (run row12864Orientation.signs 32 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043324140312130432063a732414031a3212130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b3645364a65440314320)) = box12864_9_gram23_run0 := by decide +kernel

private def box12864_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram23_run0.bind (run row12864Orientation.signs 20 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043))).map Grid.toRows)
private def box12864_9_gram23_run32 : Option (Grid 12) := box12864_9_gram23_run32Rows.map Grid.ofRows
private theorem box12864_9_gram23_run32_eq : (box12864_9_gram23_run0.bind (run row12864Orientation.signs 20 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043)) = box12864_9_gram23_run32 := by decide +kernel

private theorem box12864_9_gram23_run : box12864_9_gram19_right.bind (run row12864Orientation.signs 52 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043324140312130432063a732414031a3212130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b3645364a65440314320) = box12864_9_gram23_run32 :=
  run_from_eq row12864Orientation.signs 32 20 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043324140312130432063a732414031a3212130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b3645364a65440314320 box12864_9_gram23_run0_eq (box12864_9_gram23_run32_eq)

private def box12864_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram23_run32 0 0 5 6 (82993018307407) false).map Grid.toRows)
private def box12864_9_gram23_left : Option (Grid 12) := box12864_9_gram23_leftRows.map Grid.ofRows
private theorem box12864_9_gram23_left_eq : splitChild? row12864Orientation.signs box12864_9_gram23_run32 0 0 5 6 (82993018307407) false = box12864_9_gram23_left := by decide +kernel

private def box12864_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram23_run32 0 0 5 6 (82993018307407) true).map Grid.toRows)
private def box12864_9_gram23_right : Option (Grid 12) := box12864_9_gram23_rightRows.map Grid.ofRows
private theorem box12864_9_gram23_right_eq : splitChild? row12864Orientation.signs box12864_9_gram23_run32 0 0 5 6 (82993018307407) true = box12864_9_gram23_right := by decide +kernel

private def box12864_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram23_left.bind (run row12864Orientation.signs 32 0x8753536285718751324185b0859090b89065b9a4516487b3b04390436043b362b0625062b95275a1904160414031402121402130432063a761a7b465b265426595a4a9645164a654604332414031402121304320))).map Grid.toRows)
private def box12864_9_gram24_run0 : Option (Grid 12) := box12864_9_gram24_run0Rows.map Grid.ofRows
private theorem box12864_9_gram24_run0_eq : (box12864_9_gram23_left.bind (run row12864Orientation.signs 32 0x8753536285718751324185b0859090b89065b9a4516487b3b04390436043b362b0625062b95275a1904160414031402121402130432063a761a7b465b265426595a4a9645164a654604332414031402121304320)) = box12864_9_gram24_run0 := by decide +kernel

private def box12864_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram24_run0.bind (run row12864Orientation.signs 10 0x8753536285718751324185b0859090b89065b9a4))).map Grid.toRows)
private def box12864_9_gram24_run32 : Option (Grid 12) := box12864_9_gram24_run32Rows.map Grid.ofRows
private theorem box12864_9_gram24_run32_eq : (box12864_9_gram24_run0.bind (run row12864Orientation.signs 10 0x8753536285718751324185b0859090b89065b9a4)) = box12864_9_gram24_run32 := by decide +kernel

private theorem box12864_9_gram24_run : box12864_9_gram23_left.bind (run row12864Orientation.signs 42 0x8753536285718751324185b0859090b89065b9a4516487b3b04390436043b362b0625062b95275a1904160414031402121402130432063a761a7b465b265426595a4a9645164a654604332414031402121304320) = box12864_9_gram24_run32 :=
  run_from_eq row12864Orientation.signs 32 10 0x8753536285718751324185b0859090b89065b9a4516487b3b04390436043b362b0625062b95275a1904160414031402121402130432063a761a7b465b265426595a4a9645164a654604332414031402121304320 box12864_9_gram24_run0_eq (box12864_9_gram24_run32_eq)

def box12864_9_gram24 : Tree 12 := .close 42 0x8753536285718751324185b0859090b89065b9a4516487b3b04390436043b362b0625062b95275a1904160414031402121402130432063a761a7b465b265426595a4a9645164a654604332414031402121304320
private theorem box12864_9_gram24_checked : box12864_9_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram24_run (by decide +kernel)

private def box12864_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram23_right.bind (run row12864Orientation.signs 32 0x807575838573875353625062324160414031402185b063402140213043208573b04360435362b0625062615275a13241403140212140432085b68695b465b265426553645164))).map Grid.toRows)
private def box12864_9_gram25_run0 : Option (Grid 12) := box12864_9_gram25_run0Rows.map Grid.ofRows
private theorem box12864_9_gram25_run0_eq : (box12864_9_gram23_right.bind (run row12864Orientation.signs 32 0x807575838573875353625062324160414031402185b063402140213043208573b04360435362b0625062615275a13241403140212140432085b68695b465b265426553645164)) = box12864_9_gram25_run0 := by decide +kernel

private def box12864_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram25_run0.bind (run row12864Orientation.signs 3 0x807575838573))).map Grid.toRows)
private def box12864_9_gram25_run32 : Option (Grid 12) := box12864_9_gram25_run32Rows.map Grid.ofRows
private theorem box12864_9_gram25_run32_eq : (box12864_9_gram25_run0.bind (run row12864Orientation.signs 3 0x807575838573)) = box12864_9_gram25_run32 := by decide +kernel

private theorem box12864_9_gram25_run : box12864_9_gram23_right.bind (run row12864Orientation.signs 35 0x807575838573875353625062324160414031402185b063402140213043208573b04360435362b0625062615275a13241403140212140432085b68695b465b265426553645164) = box12864_9_gram25_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0x807575838573875353625062324160414031402185b063402140213043208573b04360435362b0625062615275a13241403140212140432085b68695b465b265426553645164 box12864_9_gram25_run0_eq (box12864_9_gram25_run32_eq)

def box12864_9_gram25 : Tree 12 := .close 35 0x807575838573875353625062324160414031402185b063402140213043208573b04360435362b0625062615275a13241403140212140432085b68695b465b265426553645164
private theorem box12864_9_gram25_checked : box12864_9_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram25_run (by decide +kernel)

def box12864_9_gram23 : Tree 12 := .split 52 0x324140312130432063a732414031a321214021304320512050623241403140212140213043206043324140312130432063a732414031a3212130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b3645364a65440314320 5 6 (82993018307407) box12864_9_gram24 box12864_9_gram25
private theorem box12864_9_gram23_checked : box12864_9_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram23_run box12864_9_gram23_left_eq box12864_9_gram23_right_eq box12864_9_gram24_checked box12864_9_gram25_checked

def box12864_9_gram19 : Tree 12 := .split 3 0xb1a242b6b265 4 6 (-46338011280155) box12864_9_gram20 box12864_9_gram23
private theorem box12864_9_gram19_checked : box12864_9_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram19_run box12864_9_gram19_left_eq box12864_9_gram19_right_eq box12864_9_gram20_checked box12864_9_gram23_checked

def box12864_9_gram17 : Tree 12 := .split 0 0x0 5 6 (63101147825576) box12864_9_gram18 box12864_9_gram19
private theorem box12864_9_gram17_checked : box12864_9_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram17_run box12864_9_gram17_left_eq box12864_9_gram17_right_eq box12864_9_gram18_checked box12864_9_gram19_checked

def box12864_9_gram7 : Tree 12 := .split 0 0x0 4 6 (-69358615698396) box12864_9_gram8 box12864_9_gram17
private theorem box12864_9_gram7_checked : box12864_9_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram7_run box12864_9_gram7_left_eq box12864_9_gram7_right_eq box12864_9_gram8_checked box12864_9_gram17_checked

private def box12864_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram6_right.bind (run row12864Orientation.signs 1 0x8695))).map Grid.toRows)
private def box12864_9_gram26_run0 : Option (Grid 12) := box12864_9_gram26_run0Rows.map Grid.ofRows
private theorem box12864_9_gram26_run0_eq : (box12864_9_gram6_right.bind (run row12864Orientation.signs 1 0x8695)) = box12864_9_gram26_run0 := by decide +kernel

private theorem box12864_9_gram26_run : box12864_9_gram6_right.bind (run row12864Orientation.signs 1 0x8695) = box12864_9_gram26_run0 :=
  box12864_9_gram26_run0_eq

private def box12864_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram26_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box12864_9_gram26_left : Option (Grid 12) := box12864_9_gram26_leftRows.map Grid.ofRows
private theorem box12864_9_gram26_left_eq : splitChild? row12864Orientation.signs box12864_9_gram26_run0 0 0 4 6 (-69358615698396) false = box12864_9_gram26_left := by decide +kernel

private def box12864_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram26_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box12864_9_gram26_right : Option (Grid 12) := box12864_9_gram26_rightRows.map Grid.ofRows
private theorem box12864_9_gram26_right_eq : splitChild? row12864Orientation.signs box12864_9_gram26_run0 0 0 4 6 (-69358615698396) true = box12864_9_gram26_right := by decide +kernel

private def box12864_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram26_left.bind (run row12864Orientation.signs 13 0x74a575a474a575a474a575a491a274a57465b26565a4a964a654))).map Grid.toRows)
private def box12864_9_gram27_run0 : Option (Grid 12) := box12864_9_gram27_run0Rows.map Grid.ofRows
private theorem box12864_9_gram27_run0_eq : (box12864_9_gram26_left.bind (run row12864Orientation.signs 13 0x74a575a474a575a474a575a491a274a57465b26565a4a964a654)) = box12864_9_gram27_run0 := by decide +kernel

private theorem box12864_9_gram27_run : box12864_9_gram26_left.bind (run row12864Orientation.signs 13 0x74a575a474a575a474a575a491a274a57465b26565a4a964a654) = box12864_9_gram27_run0 :=
  box12864_9_gram27_run0_eq

private def box12864_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram27_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box12864_9_gram27_left : Option (Grid 12) := box12864_9_gram27_leftRows.map Grid.ofRows
private theorem box12864_9_gram27_left_eq : splitChild? row12864Orientation.signs box12864_9_gram27_run0 0 0 4 6 (-92379220116637) false = box12864_9_gram27_left := by decide +kernel

private def box12864_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram27_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box12864_9_gram27_right : Option (Grid 12) := box12864_9_gram27_rightRows.map Grid.ofRows
private theorem box12864_9_gram27_right_eq : splitChild? row12864Orientation.signs box12864_9_gram27_run0 0 0 4 6 (-92379220116637) true = box12864_9_gram27_right := by decide +kernel

private def box12864_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram27_left.bind (run row12864Orientation.signs 1 0x7465))).map Grid.toRows)
private def box12864_9_gram28_run0 : Option (Grid 12) := box12864_9_gram28_run0Rows.map Grid.ofRows
private theorem box12864_9_gram28_run0_eq : (box12864_9_gram27_left.bind (run row12864Orientation.signs 1 0x7465)) = box12864_9_gram28_run0 := by decide +kernel

private theorem box12864_9_gram28_run : box12864_9_gram27_left.bind (run row12864Orientation.signs 1 0x7465) = box12864_9_gram28_run0 :=
  box12864_9_gram28_run0_eq

def box12864_9_gram28 : Tree 12 := .close 1 0x7465
private theorem box12864_9_gram28_checked : box12864_9_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram28_run (by decide +kernel)

private def box12864_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram27_right.bind (run row12864Orientation.signs 12 0x536263526532321021a663b461b461945364a654b1a25362))).map Grid.toRows)
private def box12864_9_gram29_run0 : Option (Grid 12) := box12864_9_gram29_run0Rows.map Grid.ofRows
private theorem box12864_9_gram29_run0_eq : (box12864_9_gram27_right.bind (run row12864Orientation.signs 12 0x536263526532321021a663b461b461945364a654b1a25362)) = box12864_9_gram29_run0 := by decide +kernel

private theorem box12864_9_gram29_run : box12864_9_gram27_right.bind (run row12864Orientation.signs 12 0x536263526532321021a663b461b461945364a654b1a25362) = box12864_9_gram29_run0 :=
  box12864_9_gram29_run0_eq

def box12864_9_gram29 : Tree 12 := .close 12 0x536263526532321021a663b461b461945364a654b1a25362
private theorem box12864_9_gram29_checked : box12864_9_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram29_run (by decide +kernel)

def box12864_9_gram27 : Tree 12 := .split 13 0x74a575a474a575a474a575a491a274a57465b26565a4a964a654 4 6 (-92379220116637) box12864_9_gram28 box12864_9_gram29
private theorem box12864_9_gram27_checked : box12864_9_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram27_run box12864_9_gram27_left_eq box12864_9_gram27_right_eq box12864_9_gram28_checked box12864_9_gram29_checked

private def box12864_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram26_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_9_gram30_run0 : Option (Grid 12) := box12864_9_gram30_run0Rows.map Grid.ofRows
private theorem box12864_9_gram30_run0_eq : (box12864_9_gram26_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_9_gram30_run0 := by decide +kernel

private theorem box12864_9_gram30_run : box12864_9_gram26_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_9_gram30_run0 :=
  box12864_9_gram30_run0_eq

private def box12864_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram30_run0 0 0 5 6 (135396203095531) false).map Grid.toRows)
private def box12864_9_gram30_left : Option (Grid 12) := box12864_9_gram30_leftRows.map Grid.ofRows
private theorem box12864_9_gram30_left_eq : splitChild? row12864Orientation.signs box12864_9_gram30_run0 0 0 5 6 (135396203095531) false = box12864_9_gram30_left := by decide +kernel

private def box12864_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram30_run0 0 0 5 6 (135396203095531) true).map Grid.toRows)
private def box12864_9_gram30_right : Option (Grid 12) := box12864_9_gram30_rightRows.map Grid.ofRows
private theorem box12864_9_gram30_right_eq : splitChild? row12864Orientation.signs box12864_9_gram30_run0 0 0 5 6 (135396203095531) true = box12864_9_gram30_right := by decide +kernel

private def box12864_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram30_left.bind (run row12864Orientation.signs 2 0x85b6b265))).map Grid.toRows)
private def box12864_9_gram31_run0 : Option (Grid 12) := box12864_9_gram31_run0Rows.map Grid.ofRows
private theorem box12864_9_gram31_run0_eq : (box12864_9_gram30_left.bind (run row12864Orientation.signs 2 0x85b6b265)) = box12864_9_gram31_run0 := by decide +kernel

private theorem box12864_9_gram31_run : box12864_9_gram30_left.bind (run row12864Orientation.signs 2 0x85b6b265) = box12864_9_gram31_run0 :=
  box12864_9_gram31_run0_eq

private def box12864_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram31_run0 0 0 4 6 (-46338011280155) false).map Grid.toRows)
private def box12864_9_gram31_left : Option (Grid 12) := box12864_9_gram31_leftRows.map Grid.ofRows
private theorem box12864_9_gram31_left_eq : splitChild? row12864Orientation.signs box12864_9_gram31_run0 0 0 4 6 (-46338011280155) false = box12864_9_gram31_left := by decide +kernel

private def box12864_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram31_run0 0 0 4 6 (-46338011280155) true).map Grid.toRows)
private def box12864_9_gram31_right : Option (Grid 12) := box12864_9_gram31_rightRows.map Grid.ofRows
private theorem box12864_9_gram31_right_eq : splitChild? row12864Orientation.signs box12864_9_gram31_run0 0 0 4 6 (-46338011280155) true = box12864_9_gram31_right := by decide +kernel

private def box12864_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram31_left.bind (run row12864Orientation.signs 8 0x61b4b1a2619491a2a964b3645364a654))).map Grid.toRows)
private def box12864_9_gram32_run0 : Option (Grid 12) := box12864_9_gram32_run0Rows.map Grid.ofRows
private theorem box12864_9_gram32_run0_eq : (box12864_9_gram31_left.bind (run row12864Orientation.signs 8 0x61b4b1a2619491a2a964b3645364a654)) = box12864_9_gram32_run0 := by decide +kernel

private theorem box12864_9_gram32_run : box12864_9_gram31_left.bind (run row12864Orientation.signs 8 0x61b4b1a2619491a2a964b3645364a654) = box12864_9_gram32_run0 :=
  box12864_9_gram32_run0_eq

private def box12864_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram32_run0 0 0 5 6 (119140545942384) false).map Grid.toRows)
private def box12864_9_gram32_left : Option (Grid 12) := box12864_9_gram32_leftRows.map Grid.ofRows
private theorem box12864_9_gram32_left_eq : splitChild? row12864Orientation.signs box12864_9_gram32_run0 0 0 5 6 (119140545942384) false = box12864_9_gram32_left := by decide +kernel

private def box12864_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_9_gram32_run0 0 0 5 6 (119140545942384) true).map Grid.toRows)
private def box12864_9_gram32_right : Option (Grid 12) := box12864_9_gram32_rightRows.map Grid.ofRows
private theorem box12864_9_gram32_right_eq : splitChild? row12864Orientation.signs box12864_9_gram32_run0 0 0 5 6 (119140545942384) true = box12864_9_gram32_right := by decide +kernel

private def box12864_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram32_left.bind (run row12864Orientation.signs 32 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320a8b7426563b432414031432085b642b686b5b465b2655164a654))).map Grid.toRows)
private def box12864_9_gram33_run0 : Option (Grid 12) := box12864_9_gram33_run0Rows.map Grid.ofRows
private theorem box12864_9_gram33_run0_eq : (box12864_9_gram32_left.bind (run row12864Orientation.signs 32 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320a8b7426563b432414031432085b642b686b5b465b2655164a654)) = box12864_9_gram33_run0 := by decide +kernel

private def box12864_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram33_run0.bind (run row12864Orientation.signs 23 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b6))).map Grid.toRows)
private def box12864_9_gram33_run32 : Option (Grid 12) := box12864_9_gram33_run32Rows.map Grid.ofRows
private theorem box12864_9_gram33_run32_eq : (box12864_9_gram33_run0.bind (run row12864Orientation.signs 23 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b6)) = box12864_9_gram33_run32 := by decide +kernel

private theorem box12864_9_gram33_run : box12864_9_gram32_left.bind (run row12864Orientation.signs 55 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320a8b7426563b432414031432085b642b686b5b465b2655164a654) = box12864_9_gram33_run32 :=
  run_from_eq row12864Orientation.signs 32 23 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320a8b7426563b432414031432085b642b686b5b465b2655164a654 box12864_9_gram33_run0_eq (box12864_9_gram33_run32_eq)

def box12864_9_gram33 : Tree 12 := .close 55 0x81323241823121304320321082b621b686b532b5b18381a2a89253626152b342324140312130432051b785b682b621a686b56395a164b1a253626152324140312130432051b76395b1a253623241403121304320a8b7426563b432414031432085b642b686b5b465b2655164a654
private theorem box12864_9_gram33_checked : box12864_9_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12864_9_gram33_run (by decide +kernel)

private def box12864_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram32_right.bind (run row12864Orientation.signs 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654))).map Grid.toRows)
private def box12864_9_gram34_run0 : Option (Grid 12) := box12864_9_gram34_run0Rows.map Grid.ofRows
private theorem box12864_9_gram34_run0_eq : (box12864_9_gram32_right.bind (run row12864Orientation.signs 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654)) = box12864_9_gram34_run0 := by decide +kernel

private theorem box12864_9_gram34_run : box12864_9_gram32_right.bind (run row12864Orientation.signs 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654) = box12864_9_gram34_run0 :=
  box12864_9_gram34_run0_eq

def box12864_9_gram34 : Tree 12 := .close 15 0xb43243212130321042bab38742b621a68796b4a586959765b265ba64a654
private theorem box12864_9_gram34_checked : box12864_9_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram34_run (by decide +kernel)

def box12864_9_gram32 : Tree 12 := .split 8 0x61b4b1a2619491a2a964b3645364a654 5 6 (119140545942384) box12864_9_gram33 box12864_9_gram34
private theorem box12864_9_gram32_checked : box12864_9_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram32_run box12864_9_gram32_left_eq box12864_9_gram32_right_eq box12864_9_gram33_checked box12864_9_gram34_checked

private def box12864_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram31_right.bind (run row12864Orientation.signs 32 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a13241403140212150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_9_gram35_run0 : Option (Grid 12) := box12864_9_gram35_run0Rows.map Grid.ofRows
private theorem box12864_9_gram35_run0_eq : (box12864_9_gram31_right.bind (run row12864Orientation.signs 32 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a13241403140212150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_9_gram35_run0 := by decide +kernel

private def box12864_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram35_run0.bind (run row12864Orientation.signs 31 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a132414031402121502130432051206395))).map Grid.toRows)
private def box12864_9_gram35_run32 : Option (Grid 12) := box12864_9_gram35_run32Rows.map Grid.ofRows
private theorem box12864_9_gram35_run32_eq : (box12864_9_gram35_run0.bind (run row12864Orientation.signs 31 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a132414031402121502130432051206395)) = box12864_9_gram35_run32 := by decide +kernel

private theorem box12864_9_gram35_run : box12864_9_gram31_right.bind (run row12864Orientation.signs 63 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a13241403140212150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_9_gram35_run32 :=
  run_from_eq row12864Orientation.signs 32 31 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a13241403140212150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_9_gram35_run0_eq (box12864_9_gram35_run32_eq)

def box12864_9_gram35 : Tree 12 := .close 63 0x508785b686b586957085857387535362506275a185b075805120321063957085b064875360435362b062506275a13241403140212150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_9_gram35_checked : box12864_9_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram35_run (by decide +kernel)

def box12864_9_gram31 : Tree 12 := .split 2 0x85b6b265 4 6 (-46338011280155) box12864_9_gram32 box12864_9_gram35
private theorem box12864_9_gram31_checked : box12864_9_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box12864_9_gram31_run box12864_9_gram31_left_eq box12864_9_gram31_right_eq box12864_9_gram32_checked box12864_9_gram35_checked

private def box12864_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_9_gram30_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265))).map Grid.toRows)
private def box12864_9_gram36_run0 : Option (Grid 12) := box12864_9_gram36_run0Rows.map Grid.ofRows
private theorem box12864_9_gram36_run0_eq : (box12864_9_gram30_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265)) = box12864_9_gram36_run0 := by decide +kernel

private theorem box12864_9_gram36_run : box12864_9_gram30_right.bind (run row12864Orientation.signs 12 0x823121308120321082b7218782b6879672b586959765b265) = box12864_9_gram36_run0 :=
  box12864_9_gram36_run0_eq

def box12864_9_gram36 : Tree 12 := .close 12 0x823121308120321082b7218782b6879672b586959765b265
private theorem box12864_9_gram36_checked : box12864_9_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box12864_9_gram36_run (by decide +kernel)

def box12864_9_gram30 : Tree 12 := .split 1 0x65a4 5 6 (135396203095531) box12864_9_gram31 box12864_9_gram36
private theorem box12864_9_gram30_checked : box12864_9_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram30_run box12864_9_gram30_left_eq box12864_9_gram30_right_eq box12864_9_gram31_checked box12864_9_gram36_checked

def box12864_9_gram26 : Tree 12 := .split 1 0x8695 4 6 (-69358615698396) box12864_9_gram27 box12864_9_gram30
private theorem box12864_9_gram26_checked : box12864_9_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram26_run box12864_9_gram26_left_eq box12864_9_gram26_right_eq box12864_9_gram27_checked box12864_9_gram30_checked

def box12864_9_gram6 : Tree 12 := .split 0 0x0 5 6 (102884888789238) box12864_9_gram7 box12864_9_gram26
private theorem box12864_9_gram6_checked : box12864_9_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_9_gram6_run box12864_9_gram6_left_eq box12864_9_gram6_right_eq box12864_9_gram7_checked box12864_9_gram26_checked

def box12864_9_gram0 : Tree 12 := .split 19 0x91a221303210ba752130321075ba8295ba7540312130321075ba85b743b763b4b17321303210 4 6 (-115399824534878) box12864_9_gram1 box12864_9_gram6
private theorem box12864_9_gram0_checked : box12864_9_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_9_start = true :=
  Tree.checkToFrom_split_eq box12864_9_gram0_run box12864_9_gram0_left_eq box12864_9_gram0_right_eq box12864_9_gram1_checked box12864_9_gram6_checked

def box12864_9 : CoherenceTree 12 := .box box12864_9_gram0

theorem box12864_9_checked : box12864_9.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12864_9_gram0)
    box12864_9_start_eq box12864_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
