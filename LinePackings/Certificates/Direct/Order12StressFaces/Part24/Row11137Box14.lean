module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11137_14_start : Option (Grid 12) := box11137_14_startRows.map Grid.ofRows
private theorem box11137_14_start_eq : (some (angleStart row11137Pattern row11137Cuts (208959985835573, 209329421742506))) = box11137_14_start := by decide +kernel

private def box11137_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_start.bind (run row11137Orientation.signs 12 0x95b795a7b3a793a753a7ba75b38493846384b184a083a142))).map Grid.toRows)
private def box11137_14_gram0_run0 : Option (Grid 12) := box11137_14_gram0_run0Rows.map Grid.ofRows
private theorem box11137_14_gram0_run0_eq : (box11137_14_start.bind (run row11137Orientation.signs 12 0x95b795a7b3a793a753a7ba75b38493846384b184a083a142)) = box11137_14_gram0_run0 := by decide +kernel

private theorem box11137_14_gram0_run : box11137_14_start.bind (run row11137Orientation.signs 12 0x95b795a7b3a793a753a7ba75b38493846384b184a083a142) = box11137_14_gram0_run0 :=
  box11137_14_gram0_run0_eq

private def box11137_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram0_run0 0 0 1 10 (103092474057217) false).map Grid.toRows)
private def box11137_14_gram0_left : Option (Grid 12) := box11137_14_gram0_leftRows.map Grid.ofRows
private theorem box11137_14_gram0_left_eq : splitChild? row11137Orientation.signs box11137_14_gram0_run0 0 0 1 10 (103092474057217) false = box11137_14_gram0_left := by decide +kernel

private def box11137_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram0_run0 0 0 1 10 (103092474057217) true).map Grid.toRows)
private def box11137_14_gram0_right : Option (Grid 12) := box11137_14_gram0_rightRows.map Grid.ofRows
private theorem box11137_14_gram0_right_eq : splitChild? row11137Orientation.signs box11137_14_gram0_run0 0 0 1 10 (103092474057217) true = box11137_14_gram0_right := by decide +kernel

private def box11137_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram0_left.bind (run row11137Orientation.signs 2 0x81a771a3))).map Grid.toRows)
private def box11137_14_gram1_run0 : Option (Grid 12) := box11137_14_gram1_run0Rows.map Grid.ofRows
private theorem box11137_14_gram1_run0_eq : (box11137_14_gram0_left.bind (run row11137Orientation.signs 2 0x81a771a3)) = box11137_14_gram1_run0 := by decide +kernel

private theorem box11137_14_gram1_run : box11137_14_gram0_left.bind (run row11137Orientation.signs 2 0x81a771a3) = box11137_14_gram1_run0 :=
  box11137_14_gram1_run0_eq

private def box11137_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram1_run0 0 0 1 10 (74962332405096) false).map Grid.toRows)
private def box11137_14_gram1_left : Option (Grid 12) := box11137_14_gram1_leftRows.map Grid.ofRows
private theorem box11137_14_gram1_left_eq : splitChild? row11137Orientation.signs box11137_14_gram1_run0 0 0 1 10 (74962332405096) false = box11137_14_gram1_left := by decide +kernel

private def box11137_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram1_run0 0 0 1 10 (74962332405096) true).map Grid.toRows)
private def box11137_14_gram1_right : Option (Grid 12) := box11137_14_gram1_rightRows.map Grid.ofRows
private theorem box11137_14_gram1_right_eq : splitChild? row11137Orientation.signs box11137_14_gram1_run0 0 0 1 10 (74962332405096) true = box11137_14_gram1_right := by decide +kernel

private def box11137_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram1_left.bind (run row11137Orientation.signs 4 0xa63163a7a671a641))).map Grid.toRows)
private def box11137_14_gram2_run0 : Option (Grid 12) := box11137_14_gram2_run0Rows.map Grid.ofRows
private theorem box11137_14_gram2_run0_eq : (box11137_14_gram1_left.bind (run row11137Orientation.signs 4 0xa63163a7a671a641)) = box11137_14_gram2_run0 := by decide +kernel

private theorem box11137_14_gram2_run : box11137_14_gram1_left.bind (run row11137Orientation.signs 4 0xa63163a7a671a641) = box11137_14_gram2_run0 :=
  box11137_14_gram2_run0_eq

def box11137_14_gram2 : Tree 12 := .close 4 0xa63163a7a671a641
private theorem box11137_14_gram2_checked : box11137_14_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram2_run (by decide +kernel)

private def box11137_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram1_right.bind (run row11137Orientation.signs 32 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b49351a021a0ba974386a9649164a643a24393a1b3a8b39898a786a793a763a7ba97438661a4a9649164a643a67163a791a774a661a47183a671867181a371a3a031))).map Grid.toRows)
private def box11137_14_gram3_run0 : Option (Grid 12) := box11137_14_gram3_run0Rows.map Grid.ofRows
private theorem box11137_14_gram3_run0_eq : (box11137_14_gram1_right.bind (run row11137Orientation.signs 32 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b49351a021a0ba974386a9649164a643a24393a1b3a8b39898a786a793a763a7ba97438661a4a9649164a643a67163a791a774a661a47183a671867181a371a3a031)) = box11137_14_gram3_run0 := by decide +kernel

private def box11137_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram3_run0.bind (run row11137Orientation.signs 13 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b493))).map Grid.toRows)
private def box11137_14_gram3_run32 : Option (Grid 12) := box11137_14_gram3_run32Rows.map Grid.ofRows
private theorem box11137_14_gram3_run32_eq : (box11137_14_gram3_run0.bind (run row11137Orientation.signs 13 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b493)) = box11137_14_gram3_run32 := by decide +kernel

private theorem box11137_14_gram3_run : box11137_14_gram1_right.bind (run row11137Orientation.signs 45 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b49351a021a0ba974386a9649164a643a24393a1b3a8b39898a786a793a763a7ba97438661a4a9649164a643a67163a791a774a661a47183a671867181a371a3a031) = box11137_14_gram3_run32 :=
  run_from_eq row11137Orientation.signs 32 13 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b49351a021a0ba974386a9649164a643a24393a1b3a8b39898a786a793a763a7ba97438661a4a9649164a643a67163a791a774a661a47183a671867181a371a3a031 box11137_14_gram3_run0_eq (box11137_14_gram3_run32_eq)

private def box11137_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram3_run32 0 0 1 10 (89027403231156) false).map Grid.toRows)
private def box11137_14_gram3_left : Option (Grid 12) := box11137_14_gram3_leftRows.map Grid.ofRows
private theorem box11137_14_gram3_left_eq : splitChild? row11137Orientation.signs box11137_14_gram3_run32 0 0 1 10 (89027403231156) false = box11137_14_gram3_left := by decide +kernel

private def box11137_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram3_run32 0 0 1 10 (89027403231156) true).map Grid.toRows)
private def box11137_14_gram3_right : Option (Grid 12) := box11137_14_gram3_rightRows.map Grid.ofRows
private theorem box11137_14_gram3_right_eq : splitChild? row11137Orientation.signs box11137_14_gram3_run32 0 0 1 10 (89027403231156) true = box11137_14_gram3_right := by decide +kernel

private def box11137_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram3_left.bind (run row11137Orientation.signs 15 0x403143b9b39898a793a7a964976497a374a393a143a140a1a671a641a031))).map Grid.toRows)
private def box11137_14_gram4_run0 : Option (Grid 12) := box11137_14_gram4_run0Rows.map Grid.ofRows
private theorem box11137_14_gram4_run0_eq : (box11137_14_gram3_left.bind (run row11137Orientation.signs 15 0x403143b9b39898a793a7a964976497a374a393a143a140a1a671a641a031)) = box11137_14_gram4_run0 := by decide +kernel

private theorem box11137_14_gram4_run : box11137_14_gram3_left.bind (run row11137Orientation.signs 15 0x403143b9b39898a793a7a964976497a374a393a143a140a1a671a641a031) = box11137_14_gram4_run0 :=
  box11137_14_gram4_run0_eq

def box11137_14_gram4 : Tree 12 := .close 15 0x403143b9b39898a793a7a964976497a374a393a143a140a1a671a641a031
private theorem box11137_14_gram4_checked : box11137_14_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram4_run (by decide +kernel)

private def box11137_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram3_right.bind (run row11137Orientation.signs 28 0xa210a2b5b2a521a5ba52ba71b271a2717261a25151a021a050a995b751b7b197a2b572b5b194976474a371a3b493b24343a190a1a0313210))).map Grid.toRows)
private def box11137_14_gram5_run0 : Option (Grid 12) := box11137_14_gram5_run0Rows.map Grid.ofRows
private theorem box11137_14_gram5_run0_eq : (box11137_14_gram3_right.bind (run row11137Orientation.signs 28 0xa210a2b5b2a521a5ba52ba71b271a2717261a25151a021a050a995b751b7b197a2b572b5b194976474a371a3b493b24343a190a1a0313210)) = box11137_14_gram5_run0 := by decide +kernel

private theorem box11137_14_gram5_run : box11137_14_gram3_right.bind (run row11137Orientation.signs 28 0xa210a2b5b2a521a5ba52ba71b271a2717261a25151a021a050a995b751b7b197a2b572b5b194976474a371a3b493b24343a190a1a0313210) = box11137_14_gram5_run0 :=
  box11137_14_gram5_run0_eq

def box11137_14_gram5 : Tree 12 := .close 28 0xa210a2b5b2a521a5ba52ba71b271a2717261a25151a021a050a995b751b7b197a2b572b5b194976474a371a3b493b24343a190a1a0313210
private theorem box11137_14_gram5_checked : box11137_14_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram5_run (by decide +kernel)

def box11137_14_gram3 : Tree 12 := .split 45 0x21a0a2b5b243321021a0a2b5b243321021a0a2b5b2433210b49351a021a0ba974386a9649164a643a24393a1b3a8b39898a786a793a763a7ba97438661a4a9649164a643a67163a791a774a661a47183a671867181a371a3a031 1 10 (89027403231156) box11137_14_gram4 box11137_14_gram5
private theorem box11137_14_gram3_checked : box11137_14_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram3_run box11137_14_gram3_left_eq box11137_14_gram3_right_eq box11137_14_gram4_checked box11137_14_gram5_checked

def box11137_14_gram1 : Tree 12 := .split 2 0x81a771a3 1 10 (74962332405096) box11137_14_gram2 box11137_14_gram3
private theorem box11137_14_gram1_checked : box11137_14_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram1_run box11137_14_gram1_left_eq box11137_14_gram1_right_eq box11137_14_gram2_checked box11137_14_gram3_checked

private def box11137_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram0_right.bind (run row11137Orientation.signs 3 0x321081a351a3))).map Grid.toRows)
private def box11137_14_gram6_run0 : Option (Grid 12) := box11137_14_gram6_run0Rows.map Grid.ofRows
private theorem box11137_14_gram6_run0_eq : (box11137_14_gram0_right.bind (run row11137Orientation.signs 3 0x321081a351a3)) = box11137_14_gram6_run0 := by decide +kernel

private theorem box11137_14_gram6_run : box11137_14_gram0_right.bind (run row11137Orientation.signs 3 0x321081a351a3) = box11137_14_gram6_run0 :=
  box11137_14_gram6_run0_eq

private def box11137_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram6_run0 0 0 1 10 (131222615709337) false).map Grid.toRows)
private def box11137_14_gram6_left : Option (Grid 12) := box11137_14_gram6_leftRows.map Grid.ofRows
private theorem box11137_14_gram6_left_eq : splitChild? row11137Orientation.signs box11137_14_gram6_run0 0 0 1 10 (131222615709337) false = box11137_14_gram6_left := by decide +kernel

private def box11137_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram6_run0 0 0 1 10 (131222615709337) true).map Grid.toRows)
private def box11137_14_gram6_right : Option (Grid 12) := box11137_14_gram6_rightRows.map Grid.ofRows
private theorem box11137_14_gram6_right_eq : splitChild? row11137Orientation.signs box11137_14_gram6_run0 0 0 1 10 (131222615709337) true = box11137_14_gram6_right := by decide +kernel

private theorem box11137_14_gram7_run : box11137_14_gram6_left.bind (run row11137Orientation.signs 0 0x0) = box11137_14_gram6_left :=
  run_from_zero row11137Orientation.signs 0 box11137_14_gram6_left

private def box11137_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram6_left 0 0 1 10 (117157544883277) false).map Grid.toRows)
private def box11137_14_gram7_left : Option (Grid 12) := box11137_14_gram7_leftRows.map Grid.ofRows
private theorem box11137_14_gram7_left_eq : splitChild? row11137Orientation.signs box11137_14_gram6_left 0 0 1 10 (117157544883277) false = box11137_14_gram7_left := by decide +kernel

private def box11137_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram6_left 0 0 1 10 (117157544883277) true).map Grid.toRows)
private def box11137_14_gram7_right : Option (Grid 12) := box11137_14_gram7_rightRows.map Grid.ofRows
private theorem box11137_14_gram7_right_eq : splitChild? row11137Orientation.signs box11137_14_gram6_left 0 0 1 10 (117157544883277) true = box11137_14_gram7_right := by decide +kernel

private def box11137_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram7_left.bind (run row11137Orientation.signs 2 0x903191a4))).map Grid.toRows)
private def box11137_14_gram8_run0 : Option (Grid 12) := box11137_14_gram8_run0Rows.map Grid.ofRows
private theorem box11137_14_gram8_run0_eq : (box11137_14_gram7_left.bind (run row11137Orientation.signs 2 0x903191a4)) = box11137_14_gram8_run0 := by decide +kernel

private theorem box11137_14_gram8_run : box11137_14_gram7_left.bind (run row11137Orientation.signs 2 0x903191a4) = box11137_14_gram8_run0 :=
  box11137_14_gram8_run0_eq

private def box11137_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram8_run0 0 0 1 10 (110125009470247) false).map Grid.toRows)
private def box11137_14_gram8_left : Option (Grid 12) := box11137_14_gram8_leftRows.map Grid.ofRows
private theorem box11137_14_gram8_left_eq : splitChild? row11137Orientation.signs box11137_14_gram8_run0 0 0 1 10 (110125009470247) false = box11137_14_gram8_left := by decide +kernel

private def box11137_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram8_run0 0 0 1 10 (110125009470247) true).map Grid.toRows)
private def box11137_14_gram8_right : Option (Grid 12) := box11137_14_gram8_rightRows.map Grid.ofRows
private theorem box11137_14_gram8_right_eq : splitChild? row11137Orientation.signs box11137_14_gram8_run0 0 0 1 10 (110125009470247) true = box11137_14_gram8_right := by decide +kernel

private def box11137_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram8_left.bind (run row11137Orientation.signs 32 0x90b898648073b06290a1b68170818671b271726121a0a25084b950a995b7b19790a5b17561a46084a9649864976484a374a381a3807343a190a17081a671867151a07480431091a781a7509771a390a370a390a140a1a031))).map Grid.toRows)
private def box11137_14_gram9_run0 : Option (Grid 12) := box11137_14_gram9_run0Rows.map Grid.ofRows
private theorem box11137_14_gram9_run0_eq : (box11137_14_gram8_left.bind (run row11137Orientation.signs 32 0x90b898648073b06290a1b68170818671b271726121a0a25084b950a995b7b19790a5b17561a46084a9649864976484a374a381a3807343a190a17081a671867151a07480431091a781a7509771a390a370a390a140a1a031)) = box11137_14_gram9_run0 := by decide +kernel

private def box11137_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram9_run0.bind (run row11137Orientation.signs 12 0x90b898648073b06290a1b68170818671b271726121a0a250))).map Grid.toRows)
private def box11137_14_gram9_run32 : Option (Grid 12) := box11137_14_gram9_run32Rows.map Grid.ofRows
private theorem box11137_14_gram9_run32_eq : (box11137_14_gram9_run0.bind (run row11137Orientation.signs 12 0x90b898648073b06290a1b68170818671b271726121a0a250)) = box11137_14_gram9_run32 := by decide +kernel

private theorem box11137_14_gram9_run : box11137_14_gram8_left.bind (run row11137Orientation.signs 44 0x90b898648073b06290a1b68170818671b271726121a0a25084b950a995b7b19790a5b17561a46084a9649864976484a374a381a3807343a190a17081a671867151a07480431091a781a7509771a390a370a390a140a1a031) = box11137_14_gram9_run32 :=
  run_from_eq row11137Orientation.signs 32 12 0x90b898648073b06290a1b68170818671b271726121a0a25084b950a995b7b19790a5b17561a46084a9649864976484a374a381a3807343a190a17081a671867151a07480431091a781a7509771a390a370a390a140a1a031 box11137_14_gram9_run0_eq (box11137_14_gram9_run32_eq)

def box11137_14_gram9 : Tree 12 := .close 44 0x90b898648073b06290a1b68170818671b271726121a0a25084b950a995b7b19790a5b17561a46084a9649864976484a374a381a3807343a190a17081a671867151a07480431091a781a7509771a390a370a390a140a1a031
private theorem box11137_14_gram9_checked : box11137_14_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram9_run (by decide +kernel)

private def box11137_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram8_right.bind (run row11137Orientation.signs 1 0x51a3))).map Grid.toRows)
private def box11137_14_gram10_run0 : Option (Grid 12) := box11137_14_gram10_run0Rows.map Grid.ofRows
private theorem box11137_14_gram10_run0_eq : (box11137_14_gram8_right.bind (run row11137Orientation.signs 1 0x51a3)) = box11137_14_gram10_run0 := by decide +kernel

private theorem box11137_14_gram10_run : box11137_14_gram8_right.bind (run row11137Orientation.signs 1 0x51a3) = box11137_14_gram10_run0 :=
  box11137_14_gram10_run0_eq

private def box11137_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram10_run0 0 0 1 10 (113641277176762) false).map Grid.toRows)
private def box11137_14_gram10_left : Option (Grid 12) := box11137_14_gram10_leftRows.map Grid.ofRows
private theorem box11137_14_gram10_left_eq : splitChild? row11137Orientation.signs box11137_14_gram10_run0 0 0 1 10 (113641277176762) false = box11137_14_gram10_left := by decide +kernel

private def box11137_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram10_run0 0 0 1 10 (113641277176762) true).map Grid.toRows)
private def box11137_14_gram10_right : Option (Grid 12) := box11137_14_gram10_rightRows.map Grid.ofRows
private theorem box11137_14_gram10_right_eq : splitChild? row11137Orientation.signs box11137_14_gram10_run0 0 0 1 10 (113641277176762) true = box11137_14_gram10_right := by decide +kernel

private def box11137_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram10_left.bind (run row11137Orientation.signs 32 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a374a354a381a38073a253a24350a2b05253a143a1a67186718571b271726151a021a0a24032407410431081a75097b17571a390a370a343a190a170a140a1a031))).map Grid.toRows)
private def box11137_14_gram11_run0 : Option (Grid 12) := box11137_14_gram11_run0Rows.map Grid.ofRows
private theorem box11137_14_gram11_run0_eq : (box11137_14_gram10_left.bind (run row11137Orientation.signs 32 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a374a354a381a38073a253a24350a2b05253a143a1a67186718571b271726151a021a0a24032407410431081a75097b17571a390a370a343a190a170a140a1a031)) = box11137_14_gram11_run0 := by decide +kernel

private def box11137_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram11_run0.bind (run row11137Orientation.signs 32 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a3))).map Grid.toRows)
private def box11137_14_gram11_run32 : Option (Grid 12) := box11137_14_gram11_run32Rows.map Grid.ofRows
private theorem box11137_14_gram11_run32_eq : (box11137_14_gram11_run0.bind (run row11137Orientation.signs 32 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a3)) = box11137_14_gram11_run32 := by decide +kernel

private def box11137_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram11_run32.bind (run row11137Orientation.signs 3 0xb642b432b681))).map Grid.toRows)
private def box11137_14_gram11_run64 : Option (Grid 12) := box11137_14_gram11_run64Rows.map Grid.ofRows
private theorem box11137_14_gram11_run64_eq : (box11137_14_gram11_run32.bind (run row11137Orientation.signs 3 0xb642b432b681)) = box11137_14_gram11_run64 := by decide +kernel

private theorem box11137_14_gram11_run : box11137_14_gram10_left.bind (run row11137Orientation.signs 67 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a374a354a381a38073a253a24350a2b05253a143a1a67186718571b271726151a021a0a24032407410431081a75097b17571a390a370a343a190a170a140a1a031) = box11137_14_gram11_run64 :=
  run_from_eq row11137Orientation.signs 32 35 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a374a354a381a38073a253a24350a2b05253a143a1a67186718571b271726151a021a0a24032407410431081a75097b17571a390a370a343a190a170a140a1a031 box11137_14_gram11_run0_eq (run_from_eq row11137Orientation.signs 32 3 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a3 box11137_14_gram11_run32_eq (box11137_14_gram11_run64_eq))

def box11137_14_gram11 : Tree 12 := .close 67 0xb642b432b681b28132818671b421b4904280218082403240862084b990b8b3a8ba97b297b197b0979276427672b582a590a5b475b175618460849174a9649864976485a384a374a354a381a38073a253a24350a2b05253a143a1a67186718571b271726151a021a0a24032407410431081a75097b17571a390a370a343a190a170a140a1a031
private theorem box11137_14_gram11_checked : box11137_14_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram11_run (by decide +kernel)

private def box11137_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram10_right.bind (run row11137Orientation.signs 1 0x7081))).map Grid.toRows)
private def box11137_14_gram12_run0 : Option (Grid 12) := box11137_14_gram12_run0Rows.map Grid.ofRows
private theorem box11137_14_gram12_run0_eq : (box11137_14_gram10_right.bind (run row11137Orientation.signs 1 0x7081)) = box11137_14_gram12_run0 := by decide +kernel

private theorem box11137_14_gram12_run : box11137_14_gram10_right.bind (run row11137Orientation.signs 1 0x7081) = box11137_14_gram12_run0 :=
  box11137_14_gram12_run0_eq

private def box11137_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram12_run0 0 0 1 10 (115399411030019) false).map Grid.toRows)
private def box11137_14_gram12_left : Option (Grid 12) := box11137_14_gram12_leftRows.map Grid.ofRows
private theorem box11137_14_gram12_left_eq : splitChild? row11137Orientation.signs box11137_14_gram12_run0 0 0 1 10 (115399411030019) false = box11137_14_gram12_left := by decide +kernel

private def box11137_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram12_run0 0 0 1 10 (115399411030019) true).map Grid.toRows)
private def box11137_14_gram12_right : Option (Grid 12) := box11137_14_gram12_rightRows.map Grid.ofRows
private theorem box11137_14_gram12_right_eq : splitChild? row11137Orientation.signs box11137_14_gram12_run0 0 0 1 10 (115399411030019) true = box11137_14_gram12_right := by decide +kernel

private theorem box11137_14_gram13_run : box11137_14_gram12_left.bind (run row11137Orientation.signs 0 0x0) = box11137_14_gram12_left :=
  run_from_zero row11137Orientation.signs 0 box11137_14_gram12_left

private def box11137_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram12_left 0 0 0 10 (16891394418612) false).map Grid.toRows)
private def box11137_14_gram13_left : Option (Grid 12) := box11137_14_gram13_leftRows.map Grid.ofRows
private theorem box11137_14_gram13_left_eq : splitChild? row11137Orientation.signs box11137_14_gram12_left 0 0 0 10 (16891394418612) false = box11137_14_gram13_left := by decide +kernel

private def box11137_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram12_left 0 0 0 10 (16891394418612) true).map Grid.toRows)
private def box11137_14_gram13_right : Option (Grid 12) := box11137_14_gram13_rightRows.map Grid.ofRows
private theorem box11137_14_gram13_right_eq : splitChild? row11137Orientation.signs box11137_14_gram12_left 0 0 0 10 (16891394418612) true = box11137_14_gram13_right := by decide +kernel

private def box11137_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram13_left.bind (run row11137Orientation.signs 4 0x73a1713070a3a031))).map Grid.toRows)
private def box11137_14_gram14_run0 : Option (Grid 12) := box11137_14_gram14_run0Rows.map Grid.ofRows
private theorem box11137_14_gram14_run0_eq : (box11137_14_gram13_left.bind (run row11137Orientation.signs 4 0x73a1713070a3a031)) = box11137_14_gram14_run0 := by decide +kernel

private theorem box11137_14_gram14_run : box11137_14_gram13_left.bind (run row11137Orientation.signs 4 0x73a1713070a3a031) = box11137_14_gram14_run0 :=
  box11137_14_gram14_run0_eq

def box11137_14_gram14 : Tree 12 := .close 4 0x73a1713070a3a031
private theorem box11137_14_gram14_checked : box11137_14_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram14_run (by decide +kernel)

private def box11137_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram13_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543253a143a151a032402140431040a1a031))).map Grid.toRows)
private def box11137_14_gram15_run0 : Option (Grid 12) := box11137_14_gram15_run0Rows.map Grid.ofRows
private theorem box11137_14_gram15_run0_eq : (box11137_14_gram13_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543253a143a151a032402140431040a1a031)) = box11137_14_gram15_run0 := by decide +kernel

private theorem box11137_14_gram15_run : box11137_14_gram13_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543253a143a151a032402140431040a1a031) = box11137_14_gram15_run0 :=
  box11137_14_gram15_run0_eq

def box11137_14_gram15 : Tree 12 := .close 12 0x21a551a4a243543253a143a151a032402140431040a1a031
private theorem box11137_14_gram15_checked : box11137_14_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram15_run (by decide +kernel)

def box11137_14_gram13 : Tree 12 := .split 0 0x0 0 10 (16891394418612) box11137_14_gram14 box11137_14_gram15
private theorem box11137_14_gram13_checked : box11137_14_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram13_run box11137_14_gram13_left_eq box11137_14_gram13_right_eq box11137_14_gram14_checked box11137_14_gram15_checked

private def box11137_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram12_right.bind (run row11137Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box11137_14_gram16_run0 : Option (Grid 12) := box11137_14_gram16_run0Rows.map Grid.ofRows
private theorem box11137_14_gram16_run0_eq : (box11137_14_gram12_right.bind (run row11137Orientation.signs 1 0x40a1)) = box11137_14_gram16_run0 := by decide +kernel

private theorem box11137_14_gram16_run : box11137_14_gram12_right.bind (run row11137Orientation.signs 1 0x40a1) = box11137_14_gram16_run0 :=
  box11137_14_gram16_run0_eq

private def box11137_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram16_run0 0 0 0 10 (17630123214847) false).map Grid.toRows)
private def box11137_14_gram16_left : Option (Grid 12) := box11137_14_gram16_leftRows.map Grid.ofRows
private theorem box11137_14_gram16_left_eq : splitChild? row11137Orientation.signs box11137_14_gram16_run0 0 0 0 10 (17630123214847) false = box11137_14_gram16_left := by decide +kernel

private def box11137_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram16_run0 0 0 0 10 (17630123214847) true).map Grid.toRows)
private def box11137_14_gram16_right : Option (Grid 12) := box11137_14_gram16_rightRows.map Grid.ofRows
private theorem box11137_14_gram16_right_eq : splitChild? row11137Orientation.signs box11137_14_gram16_run0 0 0 0 10 (17630123214847) true = box11137_14_gram16_right := by decide +kernel

private def box11137_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram16_left.bind (run row11137Orientation.signs 30 0xb094b08490849864b483b35284a053a043a0b2a032a0b480b380ba405340a240542053204310b0a8b087b084b25490a380a370a350a240a1a031a240))).map Grid.toRows)
private def box11137_14_gram17_run0 : Option (Grid 12) := box11137_14_gram17_run0Rows.map Grid.ofRows
private theorem box11137_14_gram17_run0_eq : (box11137_14_gram16_left.bind (run row11137Orientation.signs 30 0xb094b08490849864b483b35284a053a043a0b2a032a0b480b380ba405340a240542053204310b0a8b087b084b25490a380a370a350a240a1a031a240)) = box11137_14_gram17_run0 := by decide +kernel

private theorem box11137_14_gram17_run : box11137_14_gram16_left.bind (run row11137Orientation.signs 30 0xb094b08490849864b483b35284a053a043a0b2a032a0b480b380ba405340a240542053204310b0a8b087b084b25490a380a370a350a240a1a031a240) = box11137_14_gram17_run0 :=
  box11137_14_gram17_run0_eq

def box11137_14_gram17 : Tree 12 := .close 30 0xb094b08490849864b483b35284a053a043a0b2a032a0b480b380ba405340a240542053204310b0a8b087b084b25490a380a370a350a240a1a031a240
private theorem box11137_14_gram17_checked : box11137_14_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram17_run (by decide +kernel)

private def box11137_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram16_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543253a143a151a032402140431040a1a031))).map Grid.toRows)
private def box11137_14_gram18_run0 : Option (Grid 12) := box11137_14_gram18_run0Rows.map Grid.ofRows
private theorem box11137_14_gram18_run0_eq : (box11137_14_gram16_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543253a143a151a032402140431040a1a031)) = box11137_14_gram18_run0 := by decide +kernel

private theorem box11137_14_gram18_run : box11137_14_gram16_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543253a143a151a032402140431040a1a031) = box11137_14_gram18_run0 :=
  box11137_14_gram18_run0_eq

def box11137_14_gram18 : Tree 12 := .close 12 0x21a551a4a243543253a143a151a032402140431040a1a031
private theorem box11137_14_gram18_checked : box11137_14_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram18_run (by decide +kernel)

def box11137_14_gram16 : Tree 12 := .split 1 0x40a1 0 10 (17630123214847) box11137_14_gram17 box11137_14_gram18
private theorem box11137_14_gram16_checked : box11137_14_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram16_run box11137_14_gram16_left_eq box11137_14_gram16_right_eq box11137_14_gram17_checked box11137_14_gram18_checked

def box11137_14_gram12 : Tree 12 := .split 1 0x7081 1 10 (115399411030019) box11137_14_gram13 box11137_14_gram16
private theorem box11137_14_gram12_checked : box11137_14_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram12_run box11137_14_gram12_left_eq box11137_14_gram12_right_eq box11137_14_gram13_checked box11137_14_gram16_checked

def box11137_14_gram10 : Tree 12 := .split 1 0x51a3 1 10 (113641277176762) box11137_14_gram11 box11137_14_gram12
private theorem box11137_14_gram10_checked : box11137_14_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram10_run box11137_14_gram10_left_eq box11137_14_gram10_right_eq box11137_14_gram11_checked box11137_14_gram12_checked

def box11137_14_gram8 : Tree 12 := .split 2 0x903191a4 1 10 (110125009470247) box11137_14_gram9 box11137_14_gram10
private theorem box11137_14_gram8_checked : box11137_14_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram8_run box11137_14_gram8_left_eq box11137_14_gram8_right_eq box11137_14_gram9_checked box11137_14_gram10_checked

private def box11137_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram7_right.bind (run row11137Orientation.signs 4 0x9041708151a340a1))).map Grid.toRows)
private def box11137_14_gram19_run0 : Option (Grid 12) := box11137_14_gram19_run0Rows.map Grid.ofRows
private theorem box11137_14_gram19_run0_eq : (box11137_14_gram7_right.bind (run row11137Orientation.signs 4 0x9041708151a340a1)) = box11137_14_gram19_run0 := by decide +kernel

private theorem box11137_14_gram19_run : box11137_14_gram7_right.bind (run row11137Orientation.signs 4 0x9041708151a340a1) = box11137_14_gram19_run0 :=
  box11137_14_gram19_run0_eq

private def box11137_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram19_run0 0 0 1 10 (124190080296307) false).map Grid.toRows)
private def box11137_14_gram19_left : Option (Grid 12) := box11137_14_gram19_leftRows.map Grid.ofRows
private theorem box11137_14_gram19_left_eq : splitChild? row11137Orientation.signs box11137_14_gram19_run0 0 0 1 10 (124190080296307) false = box11137_14_gram19_left := by decide +kernel

private def box11137_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram19_run0 0 0 1 10 (124190080296307) true).map Grid.toRows)
private def box11137_14_gram19_right : Option (Grid 12) := box11137_14_gram19_rightRows.map Grid.ofRows
private theorem box11137_14_gram19_right_eq : splitChild? row11137Orientation.signs box11137_14_gram19_run0 0 0 1 10 (124190080296307) true = box11137_14_gram19_right := by decide +kernel

private theorem box11137_14_gram20_run : box11137_14_gram19_left.bind (run row11137Orientation.signs 0 0x0) = box11137_14_gram19_left :=
  run_from_zero row11137Orientation.signs 0 box11137_14_gram19_left

private def box11137_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram19_left 0 0 1 10 (120673812589792) false).map Grid.toRows)
private def box11137_14_gram20_left : Option (Grid 12) := box11137_14_gram20_leftRows.map Grid.ofRows
private theorem box11137_14_gram20_left_eq : splitChild? row11137Orientation.signs box11137_14_gram19_left 0 0 1 10 (120673812589792) false = box11137_14_gram20_left := by decide +kernel

private def box11137_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram19_left 0 0 1 10 (120673812589792) true).map Grid.toRows)
private def box11137_14_gram20_right : Option (Grid 12) := box11137_14_gram20_rightRows.map Grid.ofRows
private theorem box11137_14_gram20_right_eq : splitChild? row11137Orientation.signs box11137_14_gram19_left 0 0 1 10 (120673812589792) true = box11137_14_gram20_right := by decide +kernel

private theorem box11137_14_gram21_run : box11137_14_gram20_left.bind (run row11137Orientation.signs 0 0x0) = box11137_14_gram20_left :=
  run_from_zero row11137Orientation.signs 0 box11137_14_gram20_left

private def box11137_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram20_left 0 0 1 10 (118915678736534) false).map Grid.toRows)
private def box11137_14_gram21_left : Option (Grid 12) := box11137_14_gram21_leftRows.map Grid.ofRows
private theorem box11137_14_gram21_left_eq : splitChild? row11137Orientation.signs box11137_14_gram20_left 0 0 1 10 (118915678736534) false = box11137_14_gram21_left := by decide +kernel

private def box11137_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram20_left 0 0 1 10 (118915678736534) true).map Grid.toRows)
private def box11137_14_gram21_right : Option (Grid 12) := box11137_14_gram21_rightRows.map Grid.ofRows
private theorem box11137_14_gram21_right_eq : splitChild? row11137Orientation.signs box11137_14_gram20_left 0 0 1 10 (118915678736534) true = box11137_14_gram21_right := by decide +kernel

private def box11137_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram21_left.bind (run row11137Orientation.signs 5 0x50a2a24343a140a1a031))).map Grid.toRows)
private def box11137_14_gram22_run0 : Option (Grid 12) := box11137_14_gram22_run0Rows.map Grid.ofRows
private theorem box11137_14_gram22_run0_eq : (box11137_14_gram21_left.bind (run row11137Orientation.signs 5 0x50a2a24343a140a1a031)) = box11137_14_gram22_run0 := by decide +kernel

private theorem box11137_14_gram22_run : box11137_14_gram21_left.bind (run row11137Orientation.signs 5 0x50a2a24343a140a1a031) = box11137_14_gram22_run0 :=
  box11137_14_gram22_run0_eq

private def box11137_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram22_run0 0 0 0 10 (18367472511109) false).map Grid.toRows)
private def box11137_14_gram22_left : Option (Grid 12) := box11137_14_gram22_leftRows.map Grid.ofRows
private theorem box11137_14_gram22_left_eq : splitChild? row11137Orientation.signs box11137_14_gram22_run0 0 0 0 10 (18367472511109) false = box11137_14_gram22_left := by decide +kernel

private def box11137_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram22_run0 0 0 0 10 (18367472511109) true).map Grid.toRows)
private def box11137_14_gram22_right : Option (Grid 12) := box11137_14_gram22_rightRows.map Grid.ofRows
private theorem box11137_14_gram22_right_eq : splitChild? row11137Orientation.signs box11137_14_gram22_run0 0 0 0 10 (18367472511109) true = box11137_14_gram22_right := by decide +kernel

private def box11137_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram22_left.bind (run row11137Orientation.signs 32 0xb094b4839062b352b04243a1b28160818671403184a053a043a092a082a032a0b1a021a0b480b3805340a240824081307130b0a8b087b084608482a390a380a370a3504354a250a2536240a1a03132a0a240))).map Grid.toRows)
private def box11137_14_gram23_run0 : Option (Grid 12) := box11137_14_gram23_run0Rows.map Grid.ofRows
private theorem box11137_14_gram23_run0_eq : (box11137_14_gram22_left.bind (run row11137Orientation.signs 32 0xb094b4839062b352b04243a1b28160818671403184a053a043a092a082a032a0b1a021a0b480b3805340a240824081307130b0a8b087b084608482a390a380a370a3504354a250a2536240a1a03132a0a240)) = box11137_14_gram23_run0 := by decide +kernel

private def box11137_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram23_run0.bind (run row11137Orientation.signs 9 0xb094b4839062b352b04243a1b28160818671))).map Grid.toRows)
private def box11137_14_gram23_run32 : Option (Grid 12) := box11137_14_gram23_run32Rows.map Grid.ofRows
private theorem box11137_14_gram23_run32_eq : (box11137_14_gram23_run0.bind (run row11137Orientation.signs 9 0xb094b4839062b352b04243a1b28160818671)) = box11137_14_gram23_run32 := by decide +kernel

private theorem box11137_14_gram23_run : box11137_14_gram22_left.bind (run row11137Orientation.signs 41 0xb094b4839062b352b04243a1b28160818671403184a053a043a092a082a032a0b1a021a0b480b3805340a240824081307130b0a8b087b084608482a390a380a370a3504354a250a2536240a1a03132a0a240) = box11137_14_gram23_run32 :=
  run_from_eq row11137Orientation.signs 32 9 0xb094b4839062b352b04243a1b28160818671403184a053a043a092a082a032a0b1a021a0b480b3805340a240824081307130b0a8b087b084608482a390a380a370a3504354a250a2536240a1a03132a0a240 box11137_14_gram23_run0_eq (box11137_14_gram23_run32_eq)

def box11137_14_gram23 : Tree 12 := .close 41 0xb094b4839062b352b04243a1b28160818671403184a053a043a092a082a032a0b1a021a0b480b3805340a240824081307130b0a8b087b084608482a390a380a370a3504354a250a2536240a1a03132a0a240
private theorem box11137_14_gram23_checked : box11137_14_gram23.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram23_run (by decide +kernel)

private def box11137_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram22_right.bind (run row11137Orientation.signs 18 0x20a550a454a3a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031))).map Grid.toRows)
private def box11137_14_gram24_run0 : Option (Grid 12) := box11137_14_gram24_run0Rows.map Grid.ofRows
private theorem box11137_14_gram24_run0_eq : (box11137_14_gram22_right.bind (run row11137Orientation.signs 18 0x20a550a454a3a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031)) = box11137_14_gram24_run0 := by decide +kernel

private theorem box11137_14_gram24_run : box11137_14_gram22_right.bind (run row11137Orientation.signs 18 0x20a550a454a3a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031) = box11137_14_gram24_run0 :=
  box11137_14_gram24_run0_eq

def box11137_14_gram24 : Tree 12 := .close 18 0x20a550a454a3a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031
private theorem box11137_14_gram24_checked : box11137_14_gram24.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram24_run (by decide +kernel)

def box11137_14_gram22 : Tree 12 := .split 5 0x50a2a24343a140a1a031 0 10 (18367472511109) box11137_14_gram23 box11137_14_gram24
private theorem box11137_14_gram22_checked : box11137_14_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram22_run box11137_14_gram22_left_eq box11137_14_gram22_right_eq box11137_14_gram23_checked box11137_14_gram24_checked

private def box11137_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram21_right.bind (run row11137Orientation.signs 9 0x63a76081a67181a371a353a143a140a1a031))).map Grid.toRows)
private def box11137_14_gram25_run0 : Option (Grid 12) := box11137_14_gram25_run0Rows.map Grid.ofRows
private theorem box11137_14_gram25_run0_eq : (box11137_14_gram21_right.bind (run row11137Orientation.signs 9 0x63a76081a67181a371a353a143a140a1a031)) = box11137_14_gram25_run0 := by decide +kernel

private theorem box11137_14_gram25_run : box11137_14_gram21_right.bind (run row11137Orientation.signs 9 0x63a76081a67181a371a353a143a140a1a031) = box11137_14_gram25_run0 :=
  box11137_14_gram25_run0_eq

private def box11137_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram25_run0 0 0 0 10 (19102795770365) false).map Grid.toRows)
private def box11137_14_gram25_left : Option (Grid 12) := box11137_14_gram25_leftRows.map Grid.ofRows
private theorem box11137_14_gram25_left_eq : splitChild? row11137Orientation.signs box11137_14_gram25_run0 0 0 0 10 (19102795770365) false = box11137_14_gram25_left := by decide +kernel

private def box11137_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram25_run0 0 0 0 10 (19102795770365) true).map Grid.toRows)
private def box11137_14_gram25_right : Option (Grid 12) := box11137_14_gram25_rightRows.map Grid.ofRows
private theorem box11137_14_gram25_right_eq : splitChild? row11137Orientation.signs box11137_14_gram25_run0 0 0 0 10 (19102795770365) true = box11137_14_gram25_right := by decide +kernel

private def box11137_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram25_left.bind (run row11137Orientation.signs 32 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a032a0b490b480ba4085405340a2407130b0a886a7b087b295906561a460a4b084608490a380a370a350a3924354a250a25362653240a1a03184a032a0a240a620))).map Grid.toRows)
private def box11137_14_gram26_run0 : Option (Grid 12) := box11137_14_gram26_run0Rows.map Grid.ofRows
private theorem box11137_14_gram26_run0_eq : (box11137_14_gram25_left.bind (run row11137Orientation.signs 32 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a032a0b490b480ba4085405340a2407130b0a886a7b087b295906561a460a4b084608490a380a370a350a3924354a250a25362653240a1a03184a032a0a240a620)) = box11137_14_gram26_run0 := by decide +kernel

private def box11137_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram26_run0.bind (run row11137Orientation.signs 12 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a0))).map Grid.toRows)
private def box11137_14_gram26_run32 : Option (Grid 12) := box11137_14_gram26_run32Rows.map Grid.ofRows
private theorem box11137_14_gram26_run32_eq : (box11137_14_gram26_run0.bind (run row11137Orientation.signs 12 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a0)) = box11137_14_gram26_run32 := by decide +kernel

private theorem box11137_14_gram26_run : box11137_14_gram25_left.bind (run row11137Orientation.signs 44 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a032a0b490b480ba4085405340a2407130b0a886a7b087b295906561a460a4b084608490a380a370a350a3924354a250a25362653240a1a03184a032a0a240a620) = box11137_14_gram26_run32 :=
  run_from_eq row11137Orientation.signs 32 12 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a032a0b490b480ba4085405340a2407130b0a886a7b087b295906561a460a4b084608490a380a370a350a3924354a250a25362653240a1a03184a032a0a240a620 box11137_14_gram26_run0_eq (box11137_14_gram26_run32_eq)

def box11137_14_gram26 : Tree 12 := .close 44 0x86b5b69485a3b483b352653243a1637184a053a043a0b2a032a0b490b480ba4085405340a2407130b0a886a7b087b295906561a460a4b084608490a380a370a350a3924354a250a25362653240a1a03184a032a0a240a620
private theorem box11137_14_gram26_checked : box11137_14_gram26.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram26_run (by decide +kernel)

private def box11137_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram25_right.bind (run row11137Orientation.signs 11 0x21a551a4a243543243a151a032402140431040a1a031))).map Grid.toRows)
private def box11137_14_gram27_run0 : Option (Grid 12) := box11137_14_gram27_run0Rows.map Grid.ofRows
private theorem box11137_14_gram27_run0_eq : (box11137_14_gram25_right.bind (run row11137Orientation.signs 11 0x21a551a4a243543243a151a032402140431040a1a031)) = box11137_14_gram27_run0 := by decide +kernel

private theorem box11137_14_gram27_run : box11137_14_gram25_right.bind (run row11137Orientation.signs 11 0x21a551a4a243543243a151a032402140431040a1a031) = box11137_14_gram27_run0 :=
  box11137_14_gram27_run0_eq

def box11137_14_gram27 : Tree 12 := .close 11 0x21a551a4a243543243a151a032402140431040a1a031
private theorem box11137_14_gram27_checked : box11137_14_gram27.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram27_run (by decide +kernel)

def box11137_14_gram25 : Tree 12 := .split 9 0x63a76081a67181a371a353a143a140a1a031 0 10 (19102795770365) box11137_14_gram26 box11137_14_gram27
private theorem box11137_14_gram25_checked : box11137_14_gram25.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram25_run box11137_14_gram25_left_eq box11137_14_gram25_right_eq box11137_14_gram26_checked box11137_14_gram27_checked

def box11137_14_gram21 : Tree 12 := .split 0 0x0 1 10 (118915678736534) box11137_14_gram22 box11137_14_gram25
private theorem box11137_14_gram21_checked : box11137_14_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram21_run box11137_14_gram21_left_eq box11137_14_gram21_right_eq box11137_14_gram22_checked box11137_14_gram25_checked

private def box11137_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram20_right.bind (run row11137Orientation.signs 2 0x61a4a671))).map Grid.toRows)
private def box11137_14_gram28_run0 : Option (Grid 12) := box11137_14_gram28_run0Rows.map Grid.ofRows
private theorem box11137_14_gram28_run0_eq : (box11137_14_gram20_right.bind (run row11137Orientation.signs 2 0x61a4a671)) = box11137_14_gram28_run0 := by decide +kernel

private theorem box11137_14_gram28_run : box11137_14_gram20_right.bind (run row11137Orientation.signs 2 0x61a4a671) = box11137_14_gram28_run0 :=
  box11137_14_gram28_run0_eq

private def box11137_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram28_run0 0 0 1 10 (122431946443049) false).map Grid.toRows)
private def box11137_14_gram28_left : Option (Grid 12) := box11137_14_gram28_leftRows.map Grid.ofRows
private theorem box11137_14_gram28_left_eq : splitChild? row11137Orientation.signs box11137_14_gram28_run0 0 0 1 10 (122431946443049) false = box11137_14_gram28_left := by decide +kernel

private def box11137_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram28_run0 0 0 1 10 (122431946443049) true).map Grid.toRows)
private def box11137_14_gram28_right : Option (Grid 12) := box11137_14_gram28_rightRows.map Grid.ofRows
private theorem box11137_14_gram28_right_eq : splitChild? row11137Orientation.signs box11137_14_gram28_run0 0 0 1 10 (122431946443049) true = box11137_14_gram28_right := by decide +kernel

private def box11137_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram28_left.bind (run row11137Orientation.signs 17 0x50a286a793a7a964a2636081a67163a761a48073a67171a370a353a143a140a1a031))).map Grid.toRows)
private def box11137_14_gram29_run0 : Option (Grid 12) := box11137_14_gram29_run0Rows.map Grid.ofRows
private theorem box11137_14_gram29_run0_eq : (box11137_14_gram28_left.bind (run row11137Orientation.signs 17 0x50a286a793a7a964a2636081a67163a761a48073a67171a370a353a143a140a1a031)) = box11137_14_gram29_run0 := by decide +kernel

private theorem box11137_14_gram29_run : box11137_14_gram28_left.bind (run row11137Orientation.signs 17 0x50a286a793a7a964a2636081a67163a761a48073a67171a370a353a143a140a1a031) = box11137_14_gram29_run0 :=
  box11137_14_gram29_run0_eq

private def box11137_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram29_run0 0 0 0 10 (19834668350766) false).map Grid.toRows)
private def box11137_14_gram29_left : Option (Grid 12) := box11137_14_gram29_leftRows.map Grid.ofRows
private theorem box11137_14_gram29_left_eq : splitChild? row11137Orientation.signs box11137_14_gram29_run0 0 0 0 10 (19834668350766) false = box11137_14_gram29_left := by decide +kernel

private def box11137_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram29_run0 0 0 0 10 (19834668350766) true).map Grid.toRows)
private def box11137_14_gram29_right : Option (Grid 12) := box11137_14_gram29_rightRows.map Grid.ofRows
private theorem box11137_14_gram29_right_eq : splitChild? row11137Orientation.signs box11137_14_gram29_run0 0 0 0 10 (19834668350766) true = box11137_14_gram29_right := by decide +kernel

private def box11137_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram29_left.bind (run row11137Orientation.signs 32 0xb794976474a3b4837483b35243a184a053a043a0b2a032a0b490b480ba405340a240b0a8b398ba97b0875496906560a4b0846084a9649864b25454a390a380a370a350a350a25362653240a1a03184a032a0a240a620))).map Grid.toRows)
private def box11137_14_gram30_run0 : Option (Grid 12) := box11137_14_gram30_run0Rows.map Grid.ofRows
private theorem box11137_14_gram30_run0_eq : (box11137_14_gram29_left.bind (run row11137Orientation.signs 32 0xb794976474a3b4837483b35243a184a053a043a0b2a032a0b490b480ba405340a240b0a8b398ba97b0875496906560a4b0846084a9649864b25454a390a380a370a350a350a25362653240a1a03184a032a0a240a620)) = box11137_14_gram30_run0 := by decide +kernel

private def box11137_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram30_run0.bind (run row11137Orientation.signs 11 0xb794976474a3b4837483b35243a184a053a043a0b2a0))).map Grid.toRows)
private def box11137_14_gram30_run32 : Option (Grid 12) := box11137_14_gram30_run32Rows.map Grid.ofRows
private theorem box11137_14_gram30_run32_eq : (box11137_14_gram30_run0.bind (run row11137Orientation.signs 11 0xb794976474a3b4837483b35243a184a053a043a0b2a0)) = box11137_14_gram30_run32 := by decide +kernel

private theorem box11137_14_gram30_run : box11137_14_gram29_left.bind (run row11137Orientation.signs 43 0xb794976474a3b4837483b35243a184a053a043a0b2a032a0b490b480ba405340a240b0a8b398ba97b0875496906560a4b0846084a9649864b25454a390a380a370a350a350a25362653240a1a03184a032a0a240a620) = box11137_14_gram30_run32 :=
  run_from_eq row11137Orientation.signs 32 11 0xb794976474a3b4837483b35243a184a053a043a0b2a032a0b490b480ba405340a240b0a8b398ba97b0875496906560a4b0846084a9649864b25454a390a380a370a350a350a25362653240a1a03184a032a0a240a620 box11137_14_gram30_run0_eq (box11137_14_gram30_run32_eq)

def box11137_14_gram30 : Tree 12 := .close 43 0xb794976474a3b4837483b35243a184a053a043a0b2a032a0b490b480ba405340a240b0a8b398ba97b0875496906560a4b0846084a9649864b25454a390a380a370a350a350a25362653240a1a03184a032a0a240a620
private theorem box11137_14_gram30_checked : box11137_14_gram30.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram30_run (by decide +kernel)

private def box11137_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram29_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543243a151a021a0a2403240431040a1a031))).map Grid.toRows)
private def box11137_14_gram31_run0 : Option (Grid 12) := box11137_14_gram31_run0Rows.map Grid.ofRows
private theorem box11137_14_gram31_run0_eq : (box11137_14_gram29_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543243a151a021a0a2403240431040a1a031)) = box11137_14_gram31_run0 := by decide +kernel

private theorem box11137_14_gram31_run : box11137_14_gram29_right.bind (run row11137Orientation.signs 12 0x21a551a4a243543243a151a021a0a2403240431040a1a031) = box11137_14_gram31_run0 :=
  box11137_14_gram31_run0_eq

def box11137_14_gram31 : Tree 12 := .close 12 0x21a551a4a243543243a151a021a0a2403240431040a1a031
private theorem box11137_14_gram31_checked : box11137_14_gram31.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram31_run (by decide +kernel)

def box11137_14_gram29 : Tree 12 := .split 17 0x50a286a793a7a964a2636081a67163a761a48073a67171a370a353a143a140a1a031 0 10 (19834668350766) box11137_14_gram30 box11137_14_gram31
private theorem box11137_14_gram29_checked : box11137_14_gram29.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram29_run box11137_14_gram29_left_eq box11137_14_gram29_right_eq box11137_14_gram30_checked box11137_14_gram31_checked

private def box11137_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram28_right.bind (run row11137Orientation.signs 32 0xb497b496b694b243b052b496b243504350a25362b6816081b49886a7b1975476a96498649164b183a263a6718671b3a8b39893a763a7ba9791a461a4a96498648073a6718671324084a374a381a371a351a370a343a140a1a031))).map Grid.toRows)
private def box11137_14_gram32_run0 : Option (Grid 12) := box11137_14_gram32_run0Rows.map Grid.ofRows
private theorem box11137_14_gram32_run0_eq : (box11137_14_gram28_right.bind (run row11137Orientation.signs 32 0xb497b496b694b243b052b496b243504350a25362b6816081b49886a7b1975476a96498649164b183a263a6718671b3a8b39893a763a7ba9791a461a4a96498648073a6718671324084a374a381a371a351a370a343a140a1a031)) = box11137_14_gram32_run0 := by decide +kernel

private def box11137_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram32_run0.bind (run row11137Orientation.signs 13 0xb497b496b694b243b052b496b243504350a25362b6816081b498))).map Grid.toRows)
private def box11137_14_gram32_run32 : Option (Grid 12) := box11137_14_gram32_run32Rows.map Grid.ofRows
private theorem box11137_14_gram32_run32_eq : (box11137_14_gram32_run0.bind (run row11137Orientation.signs 13 0xb497b496b694b243b052b496b243504350a25362b6816081b498)) = box11137_14_gram32_run32 := by decide +kernel

private theorem box11137_14_gram32_run : box11137_14_gram28_right.bind (run row11137Orientation.signs 45 0xb497b496b694b243b052b496b243504350a25362b6816081b49886a7b1975476a96498649164b183a263a6718671b3a8b39893a763a7ba9791a461a4a96498648073a6718671324084a374a381a371a351a370a343a140a1a031) = box11137_14_gram32_run32 :=
  run_from_eq row11137Orientation.signs 32 13 0xb497b496b694b243b052b496b243504350a25362b6816081b49886a7b1975476a96498649164b183a263a6718671b3a8b39893a763a7ba9791a461a4a96498648073a6718671324084a374a381a371a351a370a343a140a1a031 box11137_14_gram32_run0_eq (box11137_14_gram32_run32_eq)

private def box11137_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram32_run32 0 0 0 10 (20558036498807) false).map Grid.toRows)
private def box11137_14_gram32_left : Option (Grid 12) := box11137_14_gram32_leftRows.map Grid.ofRows
private theorem box11137_14_gram32_left_eq : splitChild? row11137Orientation.signs box11137_14_gram32_run32 0 0 0 10 (20558036498807) false = box11137_14_gram32_left := by decide +kernel

private def box11137_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_14_gram32_run32 0 0 0 10 (20558036498807) true).map Grid.toRows)
private def box11137_14_gram32_right : Option (Grid 12) := box11137_14_gram32_rightRows.map Grid.ofRows
private theorem box11137_14_gram32_right_eq : splitChild? row11137Orientation.signs box11137_14_gram32_run32 0 0 0 10 (20558036498807) true = box11137_14_gram32_right := by decide +kernel

private def box11137_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram32_left.bind (run row11137Orientation.signs 17 0xba90ba80a94090b8b0a89065986490a380a3b04350a2b062b042653240a1a03184a0))).map Grid.toRows)
private def box11137_14_gram33_run0 : Option (Grid 12) := box11137_14_gram33_run0Rows.map Grid.ofRows
private theorem box11137_14_gram33_run0_eq : (box11137_14_gram32_left.bind (run row11137Orientation.signs 17 0xba90ba80a94090b8b0a89065986490a380a3b04350a2b062b042653240a1a03184a0)) = box11137_14_gram33_run0 := by decide +kernel

private theorem box11137_14_gram33_run : box11137_14_gram32_left.bind (run row11137Orientation.signs 17 0xba90ba80a94090b8b0a89065986490a380a3b04350a2b062b042653240a1a03184a0) = box11137_14_gram33_run0 :=
  box11137_14_gram33_run0_eq

def box11137_14_gram33 : Tree 12 := .close 17 0xba90ba80a94090b8b0a89065986490a380a3b04350a2b062b042653240a1a03184a0
private theorem box11137_14_gram33_checked : box11137_14_gram33.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box11137_14_gram33_run (by decide +kernel)

private def box11137_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram32_right.bind (run row11137Orientation.signs 17 0xb490b48090b8b09890b780a370a3b0439062b05292a190a150a140a1a03151a021a0))).map Grid.toRows)
private def box11137_14_gram34_run0 : Option (Grid 12) := box11137_14_gram34_run0Rows.map Grid.ofRows
private theorem box11137_14_gram34_run0_eq : (box11137_14_gram32_right.bind (run row11137Orientation.signs 17 0xb490b48090b8b09890b780a370a3b0439062b05292a190a150a140a1a03151a021a0)) = box11137_14_gram34_run0 := by decide +kernel

private theorem box11137_14_gram34_run : box11137_14_gram32_right.bind (run row11137Orientation.signs 17 0xb490b48090b8b09890b780a370a3b0439062b05292a190a150a140a1a03151a021a0) = box11137_14_gram34_run0 :=
  box11137_14_gram34_run0_eq

def box11137_14_gram34 : Tree 12 := .close 17 0xb490b48090b8b09890b780a370a3b0439062b05292a190a150a140a1a03151a021a0
private theorem box11137_14_gram34_checked : box11137_14_gram34.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram34_run (by decide +kernel)

def box11137_14_gram32 : Tree 12 := .split 45 0xb497b496b694b243b052b496b243504350a25362b6816081b49886a7b1975476a96498649164b183a263a6718671b3a8b39893a763a7ba9791a461a4a96498648073a6718671324084a374a381a371a351a370a343a140a1a031 0 10 (20558036498807) box11137_14_gram33 box11137_14_gram34
private theorem box11137_14_gram32_checked : box11137_14_gram32.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram32_run box11137_14_gram32_left_eq box11137_14_gram32_right_eq box11137_14_gram33_checked box11137_14_gram34_checked

def box11137_14_gram28 : Tree 12 := .split 2 0x61a4a671 1 10 (122431946443049) box11137_14_gram29 box11137_14_gram32
private theorem box11137_14_gram28_checked : box11137_14_gram28.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram28_run box11137_14_gram28_left_eq box11137_14_gram28_right_eq box11137_14_gram29_checked box11137_14_gram32_checked

def box11137_14_gram20 : Tree 12 := .split 0 0x0 1 10 (120673812589792) box11137_14_gram21 box11137_14_gram28
private theorem box11137_14_gram20_checked : box11137_14_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram20_run box11137_14_gram20_left_eq box11137_14_gram20_right_eq box11137_14_gram21_checked box11137_14_gram28_checked

private def box11137_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram19_right.bind (run row11137Orientation.signs 32 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a6718671324085a9b3a8b498b39863a7ba9761a4a9649864976474a3807350a274814081a671867121a061a4b384b18484a381a371a370a3a24353a143a1a671a031))).map Grid.toRows)
private def box11137_14_gram35_run0 : Option (Grid 12) := box11137_14_gram35_run0Rows.map Grid.ofRows
private theorem box11137_14_gram35_run0_eq : (box11137_14_gram19_right.bind (run row11137Orientation.signs 32 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a6718671324085a9b3a8b498b39863a7ba9761a4a9649864976474a3807350a274814081a671867121a061a4b384b18484a381a371a370a3a24353a143a1a671a031)) = box11137_14_gram35_run0 := by decide +kernel

private def box11137_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram35_run0.bind (run row11137Orientation.signs 32 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a671))).map Grid.toRows)
private def box11137_14_gram35_run32 : Option (Grid 12) := box11137_14_gram35_run32Rows.map Grid.ofRows
private theorem box11137_14_gram35_run32_eq : (box11137_14_gram35_run0.bind (run row11137Orientation.signs 32 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a671)) = box11137_14_gram35_run32 := by decide +kernel

private def box11137_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram35_run32.bind (run row11137Orientation.signs 13 0x3190934091b890b8b062b681b180b694b073b243b052b342b490))).map Grid.toRows)
private def box11137_14_gram35_run64 : Option (Grid 12) := box11137_14_gram35_run64Rows.map Grid.ofRows
private theorem box11137_14_gram35_run64_eq : (box11137_14_gram35_run32.bind (run row11137Orientation.signs 13 0x3190934091b890b8b062b681b180b694b073b243b052b342b490)) = box11137_14_gram35_run64 := by decide +kernel

private theorem box11137_14_gram35_run : box11137_14_gram19_right.bind (run row11137Orientation.signs 77 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a6718671324085a9b3a8b498b39863a7ba9761a4a9649864976474a3807350a274814081a671867121a061a4b384b18484a381a371a370a3a24353a143a1a671a031) = box11137_14_gram35_run64 :=
  run_from_eq row11137Orientation.signs 32 45 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a6718671324085a9b3a8b498b39863a7ba9761a4a9649864976474a3807350a274814081a671867121a061a4b384b18484a381a371a370a3a24353a143a1a671a031 box11137_14_gram35_run0_eq (run_from_eq row11137Orientation.signs 32 13 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a671 box11137_14_gram35_run32_eq (box11137_14_gram35_run64_eq))

def box11137_14_gram35 : Tree 12 := .close 77 0x3190934091b890b8b062b681b180b694b073b243b052b342b490b24090b850a8b49690a3b0739062b052b681b271854032402130b3a850a893a7ba97b197549672b591a4a9649864916472a3b183b2439243653260814081a6718671324085a9b3a8b498b39863a7ba9761a4a9649864976474a3807350a274814081a671867121a061a4b384b18484a381a371a370a3a24353a143a1a671a031
private theorem box11137_14_gram35_checked : box11137_14_gram35.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram35_run (by decide +kernel)

def box11137_14_gram19 : Tree 12 := .split 4 0x9041708151a340a1 1 10 (124190080296307) box11137_14_gram20 box11137_14_gram35
private theorem box11137_14_gram19_checked : box11137_14_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram19_run box11137_14_gram19_left_eq box11137_14_gram19_right_eq box11137_14_gram20_checked box11137_14_gram35_checked

def box11137_14_gram7 : Tree 12 := .split 0 0x0 1 10 (117157544883277) box11137_14_gram8 box11137_14_gram19
private theorem box11137_14_gram7_checked : box11137_14_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11137_14_gram7_run box11137_14_gram7_left_eq box11137_14_gram7_right_eq box11137_14_gram8_checked box11137_14_gram19_checked

private def box11137_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_14_gram6_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_14_gram36_run0 : Option (Grid 12) := box11137_14_gram36_run0Rows.map Grid.ofRows
private theorem box11137_14_gram36_run0_eq : (box11137_14_gram6_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_14_gram36_run0 := by decide +kernel

private theorem box11137_14_gram36_run : box11137_14_gram6_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_14_gram36_run0 :=
  box11137_14_gram36_run0_eq

def box11137_14_gram36 : Tree 12 := .close 1 0xa031
private theorem box11137_14_gram36_checked : box11137_14_gram36.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11137_14_gram36_run (by decide +kernel)

def box11137_14_gram6 : Tree 12 := .split 3 0x321081a351a3 1 10 (131222615709337) box11137_14_gram7 box11137_14_gram36
private theorem box11137_14_gram6_checked : box11137_14_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_14_gram6_run box11137_14_gram6_left_eq box11137_14_gram6_right_eq box11137_14_gram7_checked box11137_14_gram36_checked

def box11137_14_gram0 : Tree 12 := .split 12 0x95b795a7b3a793a753a7ba75b38493846384b184a083a142 1 10 (103092474057217) box11137_14_gram1 box11137_14_gram6
private theorem box11137_14_gram0_checked : box11137_14_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_14_start = true :=
  Tree.checkToFrom_split_eq box11137_14_gram0_run box11137_14_gram0_left_eq box11137_14_gram0_right_eq box11137_14_gram1_checked box11137_14_gram6_checked

def box11137_14 : CoherenceTree 12 := .box box11137_14_gram0

theorem box11137_14_checked : box11137_14.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11137_14_gram0)
    box11137_14_start_eq box11137_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
