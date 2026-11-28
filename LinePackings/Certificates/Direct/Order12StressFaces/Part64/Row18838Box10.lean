module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18838_10_start : Option (Grid 12) := box18838_10_startRows.map Grid.ofRows
private theorem box18838_10_start_eq : (some (angleStart row18838Pattern row18838Cuts (207482242207841, 207851678114774))) = box18838_10_start := by decide +kernel

private def box18838_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_start.bind (run row18838Orientation.signs 21 0x21532130321021532130321021532130321021532130321021532130321021303210a386926321533260))).map Grid.toRows)
private def box18838_10_gram0_run0 : Option (Grid 12) := box18838_10_gram0_run0Rows.map Grid.ofRows
private theorem box18838_10_gram0_run0_eq : (box18838_10_start.bind (run row18838Orientation.signs 21 0x21532130321021532130321021532130321021532130321021532130321021303210a386926321533260)) = box18838_10_gram0_run0 := by decide +kernel

private theorem box18838_10_gram0_run : box18838_10_start.bind (run row18838Orientation.signs 21 0x21532130321021532130321021532130321021532130321021532130321021303210a386926321533260) = box18838_10_gram0_run0 :=
  box18838_10_gram0_run0_eq

private def box18838_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram0_run0 0 0 8 9 (113523452323222) false).map Grid.toRows)
private def box18838_10_gram0_left : Option (Grid 12) := box18838_10_gram0_leftRows.map Grid.ofRows
private theorem box18838_10_gram0_left_eq : splitChild? row18838Orientation.signs box18838_10_gram0_run0 0 0 8 9 (113523452323222) false = box18838_10_gram0_left := by decide +kernel

private def box18838_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram0_run0 0 0 8 9 (113523452323222) true).map Grid.toRows)
private def box18838_10_gram0_right : Option (Grid 12) := box18838_10_gram0_rightRows.map Grid.ofRows
private theorem box18838_10_gram0_right_eq : splitChild? row18838Orientation.signs box18838_10_gram0_run0 0 0 8 9 (113523452323222) true = box18838_10_gram0_right := by decide +kernel

private def box18838_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram0_left.bind (run row18838Orientation.signs 5 0xa365a265653260323210))).map Grid.toRows)
private def box18838_10_gram1_run0 : Option (Grid 12) := box18838_10_gram1_run0Rows.map Grid.ofRows
private theorem box18838_10_gram1_run0_eq : (box18838_10_gram0_left.bind (run row18838Orientation.signs 5 0xa365a265653260323210)) = box18838_10_gram1_run0 := by decide +kernel

private theorem box18838_10_gram1_run : box18838_10_gram0_left.bind (run row18838Orientation.signs 5 0xa365a265653260323210) = box18838_10_gram1_run0 :=
  box18838_10_gram1_run0_eq

private def box18838_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram1_run0 0 0 7 8 (115619683091268) false).map Grid.toRows)
private def box18838_10_gram1_left : Option (Grid 12) := box18838_10_gram1_leftRows.map Grid.ofRows
private theorem box18838_10_gram1_left_eq : splitChild? row18838Orientation.signs box18838_10_gram1_run0 0 0 7 8 (115619683091268) false = box18838_10_gram1_left := by decide +kernel

private def box18838_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram1_run0 0 0 7 8 (115619683091268) true).map Grid.toRows)
private def box18838_10_gram1_right : Option (Grid 12) := box18838_10_gram1_rightRows.map Grid.ofRows
private theorem box18838_10_gram1_right_eq : splitChild? row18838Orientation.signs box18838_10_gram1_run0 0 0 7 8 (115619683091268) true = box18838_10_gram1_right := by decide +kernel

private def box18838_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_10_gram2_run0 : Option (Grid 12) := box18838_10_gram2_run0Rows.map Grid.ofRows
private theorem box18838_10_gram2_run0_eq : (box18838_10_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_10_gram2_run0 := by decide +kernel

private theorem box18838_10_gram2_run : box18838_10_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_10_gram2_run0 :=
  box18838_10_gram2_run0_eq

private def box18838_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram2_run0 0 0 8 9 (68964585593736) false).map Grid.toRows)
private def box18838_10_gram2_left : Option (Grid 12) := box18838_10_gram2_leftRows.map Grid.ofRows
private theorem box18838_10_gram2_left_eq : splitChild? row18838Orientation.signs box18838_10_gram2_run0 0 0 8 9 (68964585593736) false = box18838_10_gram2_left := by decide +kernel

private def box18838_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram2_run0 0 0 8 9 (68964585593736) true).map Grid.toRows)
private def box18838_10_gram2_right : Option (Grid 12) := box18838_10_gram2_rightRows.map Grid.ofRows
private theorem box18838_10_gram2_right_eq : splitChild? row18838Orientation.signs box18838_10_gram2_run0 0 0 8 9 (68964585593736) true = box18838_10_gram2_right := by decide +kernel

private def box18838_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram2_left.bind (run row18838Orientation.signs 4 0x9684649898646498))).map Grid.toRows)
private def box18838_10_gram3_run0 : Option (Grid 12) := box18838_10_gram3_run0Rows.map Grid.ofRows
private theorem box18838_10_gram3_run0_eq : (box18838_10_gram2_left.bind (run row18838Orientation.signs 4 0x9684649898646498)) = box18838_10_gram3_run0 := by decide +kernel

private theorem box18838_10_gram3_run : box18838_10_gram2_left.bind (run row18838Orientation.signs 4 0x9684649898646498) = box18838_10_gram3_run0 :=
  box18838_10_gram3_run0_eq

def box18838_10_gram3 : Tree 12 := .close 4 0x9684649898646498
private theorem box18838_10_gram3_checked : box18838_10_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram3_run (by decide +kernel)

private theorem box18838_10_gram4_run : box18838_10_gram2_right.bind (run row18838Orientation.signs 0 0x0) = box18838_10_gram2_right :=
  run_from_zero row18838Orientation.signs 0 box18838_10_gram2_right

private def box18838_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram2_right 0 0 7 8 (72108931745805) false).map Grid.toRows)
private def box18838_10_gram4_left : Option (Grid 12) := box18838_10_gram4_leftRows.map Grid.ofRows
private theorem box18838_10_gram4_left_eq : splitChild? row18838Orientation.signs box18838_10_gram2_right 0 0 7 8 (72108931745805) false = box18838_10_gram4_left := by decide +kernel

private def box18838_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram2_right 0 0 7 8 (72108931745805) true).map Grid.toRows)
private def box18838_10_gram4_right : Option (Grid 12) := box18838_10_gram4_rightRows.map Grid.ofRows
private theorem box18838_10_gram4_right_eq : splitChild? row18838Orientation.signs box18838_10_gram2_right 0 0 7 8 (72108931745805) true = box18838_10_gram4_right := by decide +kernel

private def box18838_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram4_left.bind (run row18838Orientation.signs 9 0x987474819871819791879184718481748173))).map Grid.toRows)
private def box18838_10_gram5_run0 : Option (Grid 12) := box18838_10_gram5_run0Rows.map Grid.ofRows
private theorem box18838_10_gram5_run0_eq : (box18838_10_gram4_left.bind (run row18838Orientation.signs 9 0x987474819871819791879184718481748173)) = box18838_10_gram5_run0 := by decide +kernel

private theorem box18838_10_gram5_run : box18838_10_gram4_left.bind (run row18838Orientation.signs 9 0x987474819871819791879184718481748173) = box18838_10_gram5_run0 :=
  box18838_10_gram5_run0_eq

def box18838_10_gram5 : Tree 12 := .close 9 0x987474819871819791879184718481748173
private theorem box18838_10_gram5_checked : box18838_10_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram5_run (by decide +kernel)

private def box18838_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram4_right.bind (run row18838Orientation.signs 1 0xb387))).map Grid.toRows)
private def box18838_10_gram6_run0 : Option (Grid 12) := box18838_10_gram6_run0Rows.map Grid.ofRows
private theorem box18838_10_gram6_run0_eq : (box18838_10_gram4_right.bind (run row18838Orientation.signs 1 0xb387)) = box18838_10_gram6_run0 := by decide +kernel

private theorem box18838_10_gram6_run : box18838_10_gram4_right.bind (run row18838Orientation.signs 1 0xb387) = box18838_10_gram6_run0 :=
  box18838_10_gram6_run0_eq

private def box18838_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram6_run0 0 0 8 9 (91244018958479) false).map Grid.toRows)
private def box18838_10_gram6_left : Option (Grid 12) := box18838_10_gram6_leftRows.map Grid.ofRows
private theorem box18838_10_gram6_left_eq : splitChild? row18838Orientation.signs box18838_10_gram6_run0 0 0 8 9 (91244018958479) false = box18838_10_gram6_left := by decide +kernel

private def box18838_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram6_run0 0 0 8 9 (91244018958479) true).map Grid.toRows)
private def box18838_10_gram6_right : Option (Grid 12) := box18838_10_gram6_rightRows.map Grid.ofRows
private theorem box18838_10_gram6_right_eq : splitChild? row18838Orientation.signs box18838_10_gram6_run0 0 0 8 9 (91244018958479) true = box18838_10_gram6_right := by decide +kernel

private def box18838_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram6_left.bind (run row18838Orientation.signs 4 0x6120618460846498))).map Grid.toRows)
private def box18838_10_gram7_run0 : Option (Grid 12) := box18838_10_gram7_run0Rows.map Grid.ofRows
private theorem box18838_10_gram7_run0_eq : (box18838_10_gram6_left.bind (run row18838Orientation.signs 4 0x6120618460846498)) = box18838_10_gram7_run0 := by decide +kernel

private theorem box18838_10_gram7_run : box18838_10_gram6_left.bind (run row18838Orientation.signs 4 0x6120618460846498) = box18838_10_gram7_run0 :=
  box18838_10_gram7_run0_eq

private def box18838_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram7_run0 0 0 7 8 (93864307418536) false).map Grid.toRows)
private def box18838_10_gram7_left : Option (Grid 12) := box18838_10_gram7_leftRows.map Grid.ofRows
private theorem box18838_10_gram7_left_eq : splitChild? row18838Orientation.signs box18838_10_gram7_run0 0 0 7 8 (93864307418536) false = box18838_10_gram7_left := by decide +kernel

private def box18838_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram7_run0 0 0 7 8 (93864307418536) true).map Grid.toRows)
private def box18838_10_gram7_right : Option (Grid 12) := box18838_10_gram7_rightRows.map Grid.ofRows
private theorem box18838_10_gram7_right_eq : splitChild? row18838Orientation.signs box18838_10_gram7_run0 0 0 7 8 (93864307418536) true = box18838_10_gram7_right := by decide +kernel

private def box18838_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram7_left.bind (run row18838Orientation.signs 12 0x326163212130612032106184817421637498618481748173))).map Grid.toRows)
private def box18838_10_gram8_run0 : Option (Grid 12) := box18838_10_gram8_run0Rows.map Grid.ofRows
private theorem box18838_10_gram8_run0_eq : (box18838_10_gram7_left.bind (run row18838Orientation.signs 12 0x326163212130612032106184817421637498618481748173)) = box18838_10_gram8_run0 := by decide +kernel

private theorem box18838_10_gram8_run : box18838_10_gram7_left.bind (run row18838Orientation.signs 12 0x326163212130612032106184817421637498618481748173) = box18838_10_gram8_run0 :=
  box18838_10_gram8_run0_eq

def box18838_10_gram8 : Tree 12 := .close 12 0x326163212130612032106184817421637498618481748173
private theorem box18838_10_gram8_checked : box18838_10_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram8_run (by decide +kernel)

private def box18838_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram7_right.bind (run row18838Orientation.signs 2 0xa798b387))).map Grid.toRows)
private def box18838_10_gram9_run0 : Option (Grid 12) := box18838_10_gram9_run0Rows.map Grid.ofRows
private theorem box18838_10_gram9_run0_eq : (box18838_10_gram7_right.bind (run row18838Orientation.signs 2 0xa798b387)) = box18838_10_gram9_run0 := by decide +kernel

private theorem box18838_10_gram9_run : box18838_10_gram7_right.bind (run row18838Orientation.signs 2 0xa798b387) = box18838_10_gram9_run0 :=
  box18838_10_gram9_run0_eq

private def box18838_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram9_run0 0 0 8 9 (80104302276107) false).map Grid.toRows)
private def box18838_10_gram9_left : Option (Grid 12) := box18838_10_gram9_leftRows.map Grid.ofRows
private theorem box18838_10_gram9_left_eq : splitChild? row18838Orientation.signs box18838_10_gram9_run0 0 0 8 9 (80104302276107) false = box18838_10_gram9_left := by decide +kernel

private def box18838_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram9_run0 0 0 8 9 (80104302276107) true).map Grid.toRows)
private def box18838_10_gram9_right : Option (Grid 12) := box18838_10_gram9_rightRows.map Grid.ofRows
private theorem box18838_10_gram9_right_eq : splitChild? row18838Orientation.signs box18838_10_gram9_run0 0 0 8 9 (80104302276107) true = box18838_10_gram9_right := by decide +kernel

private theorem box18838_10_gram10_run : box18838_10_gram9_left.bind (run row18838Orientation.signs 0 0x0) = box18838_10_gram9_left :=
  run_from_zero row18838Orientation.signs 0 box18838_10_gram9_left

private def box18838_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram9_left 0 0 7 8 (104741995254902) false).map Grid.toRows)
private def box18838_10_gram10_left : Option (Grid 12) := box18838_10_gram10_leftRows.map Grid.ofRows
private theorem box18838_10_gram10_left_eq : splitChild? row18838Orientation.signs box18838_10_gram9_left 0 0 7 8 (104741995254902) false = box18838_10_gram10_left := by decide +kernel

private def box18838_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram9_left 0 0 7 8 (104741995254902) true).map Grid.toRows)
private def box18838_10_gram10_right : Option (Grid 12) := box18838_10_gram10_rightRows.map Grid.ofRows
private theorem box18838_10_gram10_right_eq : splitChild? row18838Orientation.signs box18838_10_gram9_left 0 0 7 8 (104741995254902) true = box18838_10_gram10_right := by decide +kernel

private def box18838_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram10_left.bind (run row18838Orientation.signs 14 0x632121306120321021a6a16561848174a163a2537498a3b7b3878173))).map Grid.toRows)
private def box18838_10_gram11_run0 : Option (Grid 12) := box18838_10_gram11_run0Rows.map Grid.ofRows
private theorem box18838_10_gram11_run0_eq : (box18838_10_gram10_left.bind (run row18838Orientation.signs 14 0x632121306120321021a6a16561848174a163a2537498a3b7b3878173)) = box18838_10_gram11_run0 := by decide +kernel

private theorem box18838_10_gram11_run : box18838_10_gram10_left.bind (run row18838Orientation.signs 14 0x632121306120321021a6a16561848174a163a2537498a3b7b3878173) = box18838_10_gram11_run0 :=
  box18838_10_gram11_run0_eq

def box18838_10_gram11 : Tree 12 := .close 14 0x632121306120321021a6a16561848174a163a2537498a3b7b3878173
private theorem box18838_10_gram11_checked : box18838_10_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram11_run (by decide +kernel)

private def box18838_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram10_right.bind (run row18838Orientation.signs 14 0x3241213032a64296928692a382a3a653a25393a8a8b7a3b743b7b387))).map Grid.toRows)
private def box18838_10_gram12_run0 : Option (Grid 12) := box18838_10_gram12_run0Rows.map Grid.ofRows
private theorem box18838_10_gram12_run0_eq : (box18838_10_gram10_right.bind (run row18838Orientation.signs 14 0x3241213032a64296928692a382a3a653a25393a8a8b7a3b743b7b387)) = box18838_10_gram12_run0 := by decide +kernel

private theorem box18838_10_gram12_run : box18838_10_gram10_right.bind (run row18838Orientation.signs 14 0x3241213032a64296928692a382a3a653a25393a8a8b7a3b743b7b387) = box18838_10_gram12_run0 :=
  box18838_10_gram12_run0_eq

def box18838_10_gram12 : Tree 12 := .close 14 0x3241213032a64296928692a382a3a653a25393a8a8b7a3b743b7b387
private theorem box18838_10_gram12_checked : box18838_10_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram12_run (by decide +kernel)

def box18838_10_gram10 : Tree 12 := .split 0 0x0 7 8 (104741995254902) box18838_10_gram11 box18838_10_gram12
private theorem box18838_10_gram10_checked : box18838_10_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box18838_10_gram10_run box18838_10_gram10_left_eq box18838_10_gram10_right_eq box18838_10_gram11_checked box18838_10_gram12_checked

private def box18838_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram9_right.bind (run row18838Orientation.signs 8 0xa163a25361326120a3b76084a7986498))).map Grid.toRows)
private def box18838_10_gram13_run0 : Option (Grid 12) := box18838_10_gram13_run0Rows.map Grid.ofRows
private theorem box18838_10_gram13_run0_eq : (box18838_10_gram9_right.bind (run row18838Orientation.signs 8 0xa163a25361326120a3b76084a7986498)) = box18838_10_gram13_run0 := by decide +kernel

private theorem box18838_10_gram13_run : box18838_10_gram9_right.bind (run row18838Orientation.signs 8 0xa163a25361326120a3b76084a7986498) = box18838_10_gram13_run0 :=
  box18838_10_gram13_run0_eq

private def box18838_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram13_run0 0 0 7 8 (104741995254902) false).map Grid.toRows)
private def box18838_10_gram13_left : Option (Grid 12) := box18838_10_gram13_leftRows.map Grid.ofRows
private theorem box18838_10_gram13_left_eq : splitChild? row18838Orientation.signs box18838_10_gram13_run0 0 0 7 8 (104741995254902) false = box18838_10_gram13_left := by decide +kernel

private def box18838_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram13_run0 0 0 7 8 (104741995254902) true).map Grid.toRows)
private def box18838_10_gram13_right : Option (Grid 12) := box18838_10_gram13_rightRows.map Grid.ofRows
private theorem box18838_10_gram13_right_eq : splitChild? row18838Orientation.signs box18838_10_gram13_run0 0 0 7 8 (104741995254902) true = box18838_10_gram13_right := by decide +kernel

private def box18838_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram13_left.bind (run row18838Orientation.signs 25 0x321032a921a69286a365a16565a392a382a3a263a163a253653261322130321093a8a8b7a3b7b38721a6a165618481748173))).map Grid.toRows)
private def box18838_10_gram14_run0 : Option (Grid 12) := box18838_10_gram14_run0Rows.map Grid.ofRows
private theorem box18838_10_gram14_run0_eq : (box18838_10_gram13_left.bind (run row18838Orientation.signs 25 0x321032a921a69286a365a16565a392a382a3a263a163a253653261322130321093a8a8b7a3b7b38721a6a165618481748173)) = box18838_10_gram14_run0 := by decide +kernel

private theorem box18838_10_gram14_run : box18838_10_gram13_left.bind (run row18838Orientation.signs 25 0x321032a921a69286a365a16565a392a382a3a263a163a253653261322130321093a8a8b7a3b7b38721a6a165618481748173) = box18838_10_gram14_run0 :=
  box18838_10_gram14_run0_eq

def box18838_10_gram14 : Tree 12 := .close 25 0x321032a921a69286a365a16565a392a382a3a263a163a253653261322130321093a8a8b7a3b7b38721a6a165618481748173
private theorem box18838_10_gram14_checked : box18838_10_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram14_run (by decide +kernel)

private def box18838_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram13_right.bind (run row18838Orientation.signs 8 0x32a9928682a3a253a8b7a3b7b3879387))).map Grid.toRows)
private def box18838_10_gram15_run0 : Option (Grid 12) := box18838_10_gram15_run0Rows.map Grid.ofRows
private theorem box18838_10_gram15_run0_eq : (box18838_10_gram13_right.bind (run row18838Orientation.signs 8 0x32a9928682a3a253a8b7a3b7b3879387)) = box18838_10_gram15_run0 := by decide +kernel

private theorem box18838_10_gram15_run : box18838_10_gram13_right.bind (run row18838Orientation.signs 8 0x32a9928682a3a253a8b7a3b7b3879387) = box18838_10_gram15_run0 :=
  box18838_10_gram15_run0_eq

def box18838_10_gram15 : Tree 12 := .close 8 0x32a9928682a3a253a8b7a3b7b3879387
private theorem box18838_10_gram15_checked : box18838_10_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram15_run (by decide +kernel)

def box18838_10_gram13 : Tree 12 := .split 8 0xa163a25361326120a3b76084a7986498 7 8 (104741995254902) box18838_10_gram14 box18838_10_gram15
private theorem box18838_10_gram13_checked : box18838_10_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box18838_10_gram13_run box18838_10_gram13_left_eq box18838_10_gram13_right_eq box18838_10_gram14_checked box18838_10_gram15_checked

def box18838_10_gram9 : Tree 12 := .split 2 0xa798b387 8 9 (80104302276107) box18838_10_gram10 box18838_10_gram13
private theorem box18838_10_gram9_checked : box18838_10_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_10_gram9_run box18838_10_gram9_left_eq box18838_10_gram9_right_eq box18838_10_gram10_checked box18838_10_gram13_checked

def box18838_10_gram7 : Tree 12 := .split 4 0x6120618460846498 7 8 (93864307418536) box18838_10_gram8 box18838_10_gram9
private theorem box18838_10_gram7_checked : box18838_10_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_10_gram7_run box18838_10_gram7_left_eq box18838_10_gram7_right_eq box18838_10_gram8_checked box18838_10_gram9_checked

private def box18838_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram6_right.bind (run row18838Orientation.signs 32 0x7632769172613261723163212130321071a972a8a1659184617482a32163a25365326132a89176913210a197819691846174726321637691213032108196918461742163769181966174613276916120a3b761846084a7987698649882969184))).map Grid.toRows)
private def box18838_10_gram16_run0 : Option (Grid 12) := box18838_10_gram16_run0Rows.map Grid.ofRows
private theorem box18838_10_gram16_run0_eq : (box18838_10_gram6_right.bind (run row18838Orientation.signs 32 0x7632769172613261723163212130321071a972a8a1659184617482a32163a25365326132a89176913210a197819691846174726321637691213032108196918461742163769181966174613276916120a3b761846084a7987698649882969184)) = box18838_10_gram16_run0 := by decide +kernel

private def box18838_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram16_run0.bind (run row18838Orientation.signs 16 0x7632769172613261723163212130321071a972a8a1659184617482a32163a253))).map Grid.toRows)
private def box18838_10_gram16_run32 : Option (Grid 12) := box18838_10_gram16_run32Rows.map Grid.ofRows
private theorem box18838_10_gram16_run32_eq : (box18838_10_gram16_run0.bind (run row18838Orientation.signs 16 0x7632769172613261723163212130321071a972a8a1659184617482a32163a253)) = box18838_10_gram16_run32 := by decide +kernel

private theorem box18838_10_gram16_run : box18838_10_gram6_right.bind (run row18838Orientation.signs 48 0x7632769172613261723163212130321071a972a8a1659184617482a32163a25365326132a89176913210a197819691846174726321637691213032108196918461742163769181966174613276916120a3b761846084a7987698649882969184) = box18838_10_gram16_run32 :=
  run_from_eq row18838Orientation.signs 32 16 0x7632769172613261723163212130321071a972a8a1659184617482a32163a25365326132a89176913210a197819691846174726321637691213032108196918461742163769181966174613276916120a3b761846084a7987698649882969184 box18838_10_gram16_run0_eq (box18838_10_gram16_run32_eq)

def box18838_10_gram16 : Tree 12 := .close 48 0x7632769172613261723163212130321071a972a8a1659184617482a32163a25365326132a89176913210a197819691846174726321637691213032108196918461742163769181966174613276916120a3b761846084a7987698649882969184
private theorem box18838_10_gram16_checked : box18838_10_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram16_run (by decide +kernel)

def box18838_10_gram6 : Tree 12 := .split 1 0xb387 8 9 (91244018958479) box18838_10_gram7 box18838_10_gram16
private theorem box18838_10_gram6_checked : box18838_10_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_10_gram6_run box18838_10_gram6_left_eq box18838_10_gram6_right_eq box18838_10_gram7_checked box18838_10_gram16_checked

def box18838_10_gram4 : Tree 12 := .split 0 0x0 7 8 (72108931745805) box18838_10_gram5 box18838_10_gram6
private theorem box18838_10_gram4_checked : box18838_10_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_10_gram4_run box18838_10_gram4_left_eq box18838_10_gram4_right_eq box18838_10_gram5_checked box18838_10_gram6_checked

def box18838_10_gram2 : Tree 12 := .split 1 0x8173 8 9 (68964585593736) box18838_10_gram3 box18838_10_gram4
private theorem box18838_10_gram2_checked : box18838_10_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_10_gram2_run box18838_10_gram2_left_eq box18838_10_gram2_right_eq box18838_10_gram3_checked box18838_10_gram4_checked

private theorem box18838_10_gram17_run : box18838_10_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_10_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_10_gram1_right

private def box18838_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram1_right 0 0 8 9 (68964585593736) false).map Grid.toRows)
private def box18838_10_gram17_left : Option (Grid 12) := box18838_10_gram17_leftRows.map Grid.ofRows
private theorem box18838_10_gram17_left_eq : splitChild? row18838Orientation.signs box18838_10_gram1_right 0 0 8 9 (68964585593736) false = box18838_10_gram17_left := by decide +kernel

private def box18838_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram1_right 0 0 8 9 (68964585593736) true).map Grid.toRows)
private def box18838_10_gram17_right : Option (Grid 12) := box18838_10_gram17_rightRows.map Grid.ofRows
private theorem box18838_10_gram17_right_eq : splitChild? row18838Orientation.signs box18838_10_gram1_right 0 0 8 9 (68964585593736) true = box18838_10_gram17_right := by decide +kernel

private def box18838_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram17_left.bind (run row18838Orientation.signs 4 0x9684649898646498))).map Grid.toRows)
private def box18838_10_gram18_run0 : Option (Grid 12) := box18838_10_gram18_run0Rows.map Grid.ofRows
private theorem box18838_10_gram18_run0_eq : (box18838_10_gram17_left.bind (run row18838Orientation.signs 4 0x9684649898646498)) = box18838_10_gram18_run0 := by decide +kernel

private theorem box18838_10_gram18_run : box18838_10_gram17_left.bind (run row18838Orientation.signs 4 0x9684649898646498) = box18838_10_gram18_run0 :=
  box18838_10_gram18_run0_eq

def box18838_10_gram18 : Tree 12 := .close 4 0x9684649898646498
private theorem box18838_10_gram18_checked : box18838_10_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram18_run (by decide +kernel)

private def box18838_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram17_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_10_gram19_run0 : Option (Grid 12) := box18838_10_gram19_run0Rows.map Grid.ofRows
private theorem box18838_10_gram19_run0_eq : (box18838_10_gram17_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_10_gram19_run0 := by decide +kernel

private theorem box18838_10_gram19_run : box18838_10_gram17_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_10_gram19_run0 :=
  box18838_10_gram19_run0_eq

private def box18838_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram19_run0 0 0 7 8 (159102525794840) false).map Grid.toRows)
private def box18838_10_gram19_left : Option (Grid 12) := box18838_10_gram19_leftRows.map Grid.ofRows
private theorem box18838_10_gram19_left_eq : splitChild? row18838Orientation.signs box18838_10_gram19_run0 0 0 7 8 (159102525794840) false = box18838_10_gram19_left := by decide +kernel

private def box18838_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram19_run0 0 0 7 8 (159102525794840) true).map Grid.toRows)
private def box18838_10_gram19_right : Option (Grid 12) := box18838_10_gram19_rightRows.map Grid.ofRows
private theorem box18838_10_gram19_right_eq : splitChild? row18838Orientation.signs box18838_10_gram19_run0 0 0 7 8 (159102525794840) true = box18838_10_gram19_right := by decide +kernel

private theorem box18838_10_gram20_run : box18838_10_gram19_left.bind (run row18838Orientation.signs 0 0x0) = box18838_10_gram19_left :=
  run_from_zero row18838Orientation.signs 0 box18838_10_gram19_left

private def box18838_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram19_left 0 0 8 9 (91244018958479) false).map Grid.toRows)
private def box18838_10_gram20_left : Option (Grid 12) := box18838_10_gram20_leftRows.map Grid.ofRows
private theorem box18838_10_gram20_left_eq : splitChild? row18838Orientation.signs box18838_10_gram19_left 0 0 8 9 (91244018958479) false = box18838_10_gram20_left := by decide +kernel

private def box18838_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram19_left 0 0 8 9 (91244018958479) true).map Grid.toRows)
private def box18838_10_gram20_right : Option (Grid 12) := box18838_10_gram20_rightRows.map Grid.ofRows
private theorem box18838_10_gram20_right_eq : splitChild? row18838Orientation.signs box18838_10_gram19_left 0 0 8 9 (91244018958479) true = box18838_10_gram20_right := by decide +kernel

private theorem box18838_10_gram21_run : box18838_10_gram20_left.bind (run row18838Orientation.signs 0 0x0) = box18838_10_gram20_left :=
  run_from_zero row18838Orientation.signs 0 box18838_10_gram20_left

private def box18838_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram20_left 0 0 7 8 (137361104443054) false).map Grid.toRows)
private def box18838_10_gram21_left : Option (Grid 12) := box18838_10_gram21_leftRows.map Grid.ofRows
private theorem box18838_10_gram21_left_eq : splitChild? row18838Orientation.signs box18838_10_gram20_left 0 0 7 8 (137361104443054) false = box18838_10_gram21_left := by decide +kernel

private def box18838_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_10_gram20_left 0 0 7 8 (137361104443054) true).map Grid.toRows)
private def box18838_10_gram21_right : Option (Grid 12) := box18838_10_gram21_rightRows.map Grid.ofRows
private theorem box18838_10_gram21_right_eq : splitChild? row18838Orientation.signs box18838_10_gram20_left 0 0 7 8 (137361104443054) true = box18838_10_gram21_right := by decide +kernel

private def box18838_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram21_left.bind (run row18838Orientation.signs 10 0x312032a932a6928682a3a25393a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_10_gram22_run0 : Option (Grid 12) := box18838_10_gram22_run0Rows.map Grid.ofRows
private theorem box18838_10_gram22_run0_eq : (box18838_10_gram21_left.bind (run row18838Orientation.signs 10 0x312032a932a6928682a3a25393a8a8b7a3b7b387)) = box18838_10_gram22_run0 := by decide +kernel

private theorem box18838_10_gram22_run : box18838_10_gram21_left.bind (run row18838Orientation.signs 10 0x312032a932a6928682a3a25393a8a8b7a3b7b387) = box18838_10_gram22_run0 :=
  box18838_10_gram22_run0_eq

def box18838_10_gram22 : Tree 12 := .close 10 0x312032a932a6928682a3a25393a8a8b7a3b7b387
private theorem box18838_10_gram22_checked : box18838_10_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box18838_10_gram22_run (by decide +kernel)

private def box18838_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram21_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_10_gram23_run0 : Option (Grid 12) := box18838_10_gram23_run0Rows.map Grid.ofRows
private theorem box18838_10_gram23_run0_eq : (box18838_10_gram21_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_10_gram23_run0 := by decide +kernel

private theorem box18838_10_gram23_run : box18838_10_gram21_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_10_gram23_run0 :=
  box18838_10_gram23_run0_eq

def box18838_10_gram23 : Tree 12 := .close 1 0x9087
private theorem box18838_10_gram23_checked : box18838_10_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram23_run (by decide +kernel)

def box18838_10_gram21 : Tree 12 := .split 0 0x0 7 8 (137361104443054) box18838_10_gram22 box18838_10_gram23
private theorem box18838_10_gram21_checked : box18838_10_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box18838_10_gram21_run box18838_10_gram21_left_eq box18838_10_gram21_right_eq box18838_10_gram22_checked box18838_10_gram23_checked

private def box18838_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram20_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_10_gram24_run0 : Option (Grid 12) := box18838_10_gram24_run0Rows.map Grid.ofRows
private theorem box18838_10_gram24_run0_eq : (box18838_10_gram20_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_10_gram24_run0 := by decide +kernel

private theorem box18838_10_gram24_run : box18838_10_gram20_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_10_gram24_run0 :=
  box18838_10_gram24_run0_eq

def box18838_10_gram24 : Tree 12 := .close 1 0x9087
private theorem box18838_10_gram24_checked : box18838_10_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram24_run (by decide +kernel)

def box18838_10_gram20 : Tree 12 := .split 0 0x0 8 9 (91244018958479) box18838_10_gram21 box18838_10_gram24
private theorem box18838_10_gram20_checked : box18838_10_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box18838_10_gram20_run box18838_10_gram20_left_eq box18838_10_gram20_right_eq box18838_10_gram21_checked box18838_10_gram24_checked

private def box18838_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram19_right.bind (run row18838Orientation.signs 2 0x98767684))).map Grid.toRows)
private def box18838_10_gram25_run0 : Option (Grid 12) := box18838_10_gram25_run0Rows.map Grid.ofRows
private theorem box18838_10_gram25_run0_eq : (box18838_10_gram19_right.bind (run row18838Orientation.signs 2 0x98767684)) = box18838_10_gram25_run0 := by decide +kernel

private theorem box18838_10_gram25_run : box18838_10_gram19_right.bind (run row18838Orientation.signs 2 0x98767684) = box18838_10_gram25_run0 :=
  box18838_10_gram25_run0_eq

def box18838_10_gram25 : Tree 12 := .close 2 0x98767684
private theorem box18838_10_gram25_checked : box18838_10_gram25.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram25_run (by decide +kernel)

def box18838_10_gram19 : Tree 12 := .split 1 0xa798 7 8 (159102525794840) box18838_10_gram20 box18838_10_gram25
private theorem box18838_10_gram19_checked : box18838_10_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box18838_10_gram19_run box18838_10_gram19_left_eq box18838_10_gram19_right_eq box18838_10_gram20_checked box18838_10_gram25_checked

def box18838_10_gram17 : Tree 12 := .split 0 0x0 8 9 (68964585593736) box18838_10_gram18 box18838_10_gram19
private theorem box18838_10_gram17_checked : box18838_10_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_10_gram17_run box18838_10_gram17_left_eq box18838_10_gram17_right_eq box18838_10_gram18_checked box18838_10_gram19_checked

def box18838_10_gram1 : Tree 12 := .split 5 0xa365a265653260323210 7 8 (115619683091268) box18838_10_gram2 box18838_10_gram17
private theorem box18838_10_gram1_checked : box18838_10_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_10_gram1_run box18838_10_gram1_left_eq box18838_10_gram1_right_eq box18838_10_gram2_checked box18838_10_gram17_checked

private def box18838_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram0_right.bind (run row18838Orientation.signs 32 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a8938193a25361526532923021309320321093a864989286908498a382a3a893a253215321303210a3b7a265215321303210a798b398a39893869083215321303210))).map Grid.toRows)
private def box18838_10_gram26_run0 : Option (Grid 12) := box18838_10_gram26_run0Rows.map Grid.ofRows
private theorem box18838_10_gram26_run0_eq : (box18838_10_gram0_right.bind (run row18838Orientation.signs 32 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a8938193a25361526532923021309320321093a864989286908498a382a3a893a253215321303210a3b7a265215321303210a798b398a39893869083215321303210)) = box18838_10_gram26_run0 := by decide +kernel

private def box18838_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_10_gram26_run0.bind (run row18838Orientation.signs 17 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a893))).map Grid.toRows)
private def box18838_10_gram26_run32 : Option (Grid 12) := box18838_10_gram26_run32Rows.map Grid.ofRows
private theorem box18838_10_gram26_run32_eq : (box18838_10_gram26_run0.bind (run row18838Orientation.signs 17 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a893)) = box18838_10_gram26_run32 := by decide +kernel

private theorem box18838_10_gram26_run : box18838_10_gram0_right.bind (run row18838Orientation.signs 49 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a8938193a25361526532923021309320321093a864989286908498a382a3a893a253215321303210a3b7a265215321303210a798b398a39893869083215321303210) = box18838_10_gram26_run32 :=
  run_from_eq row18838Orientation.signs 32 17 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a8938193a25361526532923021309320321093a864989286908498a382a3a893a253215321303210a3b7a265215321303210a798b398a39893869083215321303210 box18838_10_gram26_run0_eq (box18838_10_gram26_run32_eq)

def box18838_10_gram26 : Tree 12 := .close 49 0x81949132813232912130321093a8a398a3978296819692866194918498a382a3a8938193a25361526532923021309320321093a864989286908498a382a3a893a253215321303210a3b7a265215321303210a798b398a39893869083215321303210
private theorem box18838_10_gram26_checked : box18838_10_gram26.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_10_gram26_run (by decide +kernel)

def box18838_10_gram0 : Tree 12 := .split 21 0x21532130321021532130321021532130321021532130321021532130321021303210a386926321533260 8 9 (113523452323222) box18838_10_gram1 box18838_10_gram26
private theorem box18838_10_gram0_checked : box18838_10_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_10_start = true :=
  Tree.checkToFrom_split_eq box18838_10_gram0_run box18838_10_gram0_left_eq box18838_10_gram0_right_eq box18838_10_gram1_checked box18838_10_gram26_checked

def box18838_10 : CoherenceTree 12 := .box box18838_10_gram0

theorem box18838_10_checked : box18838_10.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18838_10_gram0)
    box18838_10_start_eq box18838_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
