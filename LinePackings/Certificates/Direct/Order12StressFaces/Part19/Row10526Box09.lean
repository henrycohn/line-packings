module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10526_9_start : Option (Grid 12) := box10526_9_startRows.map Grid.ofRows
private theorem box10526_9_start_eq : (some (angleStart row10526Pattern row10526Cuts (207112806300908, 207482242207841))) = box10526_9_start := by decide +kernel

private def box10526_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_start.bind (run row10526Orientation.signs 4 0x213082a372633260))).map Grid.toRows)
private def box10526_9_gram0_run0 : Option (Grid 12) := box10526_9_gram0_run0Rows.map Grid.ofRows
private theorem box10526_9_gram0_run0_eq : (box10526_9_start.bind (run row10526Orientation.signs 4 0x213082a372633260)) = box10526_9_gram0_run0 := by decide +kernel

private theorem box10526_9_gram0_run : box10526_9_start.bind (run row10526Orientation.signs 4 0x213082a372633260) = box10526_9_gram0_run0 :=
  box10526_9_gram0_run0_eq

private def box10526_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram0_run0 0 0 4 7 (-114872357371954) false).map Grid.toRows)
private def box10526_9_gram0_left : Option (Grid 12) := box10526_9_gram0_leftRows.map Grid.ofRows
private theorem box10526_9_gram0_left_eq : splitChild? row10526Orientation.signs box10526_9_gram0_run0 0 0 4 7 (-114872357371954) false = box10526_9_gram0_left := by decide +kernel

private def box10526_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram0_run0 0 0 4 7 (-114872357371954) true).map Grid.toRows)
private def box10526_9_gram0_right : Option (Grid 12) := box10526_9_gram0_rightRows.map Grid.ofRows
private theorem box10526_9_gram0_right_eq : splitChild? row10526Orientation.signs box10526_9_gram0_run0 0 0 4 7 (-114872357371954) true = box10526_9_gram0_right := by decide +kernel

private def box10526_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram0_left.bind (run row10526Orientation.signs 1 0x75b4))).map Grid.toRows)
private def box10526_9_gram1_run0 : Option (Grid 12) := box10526_9_gram1_run0Rows.map Grid.ofRows
private theorem box10526_9_gram1_run0_eq : (box10526_9_gram0_left.bind (run row10526Orientation.signs 1 0x75b4)) = box10526_9_gram1_run0 := by decide +kernel

private theorem box10526_9_gram1_run : box10526_9_gram0_left.bind (run row10526Orientation.signs 1 0x75b4) = box10526_9_gram1_run0 :=
  box10526_9_gram1_run0_eq

private def box10526_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram1_run0 0 0 3 4 (89768649900677) false).map Grid.toRows)
private def box10526_9_gram1_left : Option (Grid 12) := box10526_9_gram1_leftRows.map Grid.ofRows
private theorem box10526_9_gram1_left_eq : splitChild? row10526Orientation.signs box10526_9_gram1_run0 0 0 3 4 (89768649900677) false = box10526_9_gram1_left := by decide +kernel

private def box10526_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram1_run0 0 0 3 4 (89768649900677) true).map Grid.toRows)
private def box10526_9_gram1_right : Option (Grid 12) := box10526_9_gram1_rightRows.map Grid.ofRows
private theorem box10526_9_gram1_right_eq : splitChild? row10526Orientation.signs box10526_9_gram1_run0 0 0 3 4 (89768649900677) true = box10526_9_gram1_right := by decide +kernel

private def box10526_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram1_left.bind (run row10526Orientation.signs 16 0x53b7b183b374a04143808043403143806483a183814380434031438040314380))).map Grid.toRows)
private def box10526_9_gram2_run0 : Option (Grid 12) := box10526_9_gram2_run0Rows.map Grid.ofRows
private theorem box10526_9_gram2_run0_eq : (box10526_9_gram1_left.bind (run row10526Orientation.signs 16 0x53b7b183b374a04143808043403143806483a183814380434031438040314380)) = box10526_9_gram2_run0 := by decide +kernel

private theorem box10526_9_gram2_run : box10526_9_gram1_left.bind (run row10526Orientation.signs 16 0x53b7b183b374a04143808043403143806483a183814380434031438040314380) = box10526_9_gram2_run0 :=
  box10526_9_gram2_run0_eq

private def box10526_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram2_run0 0 0 4 7 (-136730632229493) false).map Grid.toRows)
private def box10526_9_gram2_left : Option (Grid 12) := box10526_9_gram2_leftRows.map Grid.ofRows
private theorem box10526_9_gram2_left_eq : splitChild? row10526Orientation.signs box10526_9_gram2_run0 0 0 4 7 (-136730632229493) false = box10526_9_gram2_left := by decide +kernel

private def box10526_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram2_run0 0 0 4 7 (-136730632229493) true).map Grid.toRows)
private def box10526_9_gram2_right : Option (Grid 12) := box10526_9_gram2_rightRows.map Grid.ofRows
private theorem box10526_9_gram2_right_eq : splitChild? row10526Orientation.signs box10526_9_gram2_run0 0 0 4 7 (-136730632229493) true = box10526_9_gram2_right := by decide +kernel

private def box10526_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram2_left.bind (run row10526Orientation.signs 4 0xb831b374b1748174))).map Grid.toRows)
private def box10526_9_gram3_run0 : Option (Grid 12) := box10526_9_gram3_run0Rows.map Grid.ofRows
private theorem box10526_9_gram3_run0_eq : (box10526_9_gram2_left.bind (run row10526Orientation.signs 4 0xb831b374b1748174)) = box10526_9_gram3_run0 := by decide +kernel

private theorem box10526_9_gram3_run : box10526_9_gram2_left.bind (run row10526Orientation.signs 4 0xb831b374b1748174) = box10526_9_gram3_run0 :=
  box10526_9_gram3_run0_eq

def box10526_9_gram3 : Tree 12 := .close 4 0xb831b374b1748174
private theorem box10526_9_gram3_checked : box10526_9_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_9_gram3_run (by decide +kernel)

private def box10526_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram2_right.bind (run row10526Orientation.signs 4 0x65a354a7a694a974))).map Grid.toRows)
private def box10526_9_gram4_run0 : Option (Grid 12) := box10526_9_gram4_run0Rows.map Grid.ofRows
private theorem box10526_9_gram4_run0_eq : (box10526_9_gram2_right.bind (run row10526Orientation.signs 4 0x65a354a7a694a974)) = box10526_9_gram4_run0 := by decide +kernel

private theorem box10526_9_gram4_run : box10526_9_gram2_right.bind (run row10526Orientation.signs 4 0x65a354a7a694a974) = box10526_9_gram4_run0 :=
  box10526_9_gram4_run0_eq

private def box10526_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram4_run0 0 0 3 4 (70170161236620) false).map Grid.toRows)
private def box10526_9_gram4_left : Option (Grid 12) := box10526_9_gram4_leftRows.map Grid.ofRows
private theorem box10526_9_gram4_left_eq : splitChild? row10526Orientation.signs box10526_9_gram4_run0 0 0 3 4 (70170161236620) false = box10526_9_gram4_left := by decide +kernel

private def box10526_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram4_run0 0 0 3 4 (70170161236620) true).map Grid.toRows)
private def box10526_9_gram4_right : Option (Grid 12) := box10526_9_gram4_rightRows.map Grid.ofRows
private theorem box10526_9_gram4_right_eq : splitChild? row10526Orientation.signs box10526_9_gram4_run0 0 0 3 4 (70170161236620) true = box10526_9_gram4_right := by decide +kernel

private def box10526_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram4_left.bind (run row10526Orientation.signs 32 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a364838143b043a04350624381b480ba405340a6946084b07465a364838143b043a043804350627041b4804380a6946084b07454a36483708340838743b0438043))).map Grid.toRows)
private def box10526_9_gram5_run0 : Option (Grid 12) := box10526_9_gram5_run0Rows.map Grid.ofRows
private theorem box10526_9_gram5_run0_eq : (box10526_9_gram4_left.bind (run row10526Orientation.signs 32 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a364838143b043a04350624381b480ba405340a6946084b07465a364838143b043a043804350627041b4804380a6946084b07454a36483708340838743b0438043)) = box10526_9_gram5_run0 := by decide +kernel

private def box10526_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram5_run0.bind (run row10526Orientation.signs 17 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a3))).map Grid.toRows)
private def box10526_9_gram5_run32 : Option (Grid 12) := box10526_9_gram5_run32Rows.map Grid.ofRows
private theorem box10526_9_gram5_run32_eq : (box10526_9_gram5_run0.bind (run row10526Orientation.signs 17 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a3)) = box10526_9_gram5_run32 := by decide +kernel

private theorem box10526_9_gram5_run : box10526_9_gram4_left.bind (run row10526Orientation.signs 49 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a364838143b043a04350624381b480ba405340a6946084b07465a364838143b043a043804350627041b4804380a6946084b07454a36483708340838743b0438043) = box10526_9_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 17 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a364838143b043a04350624381b480ba405340a6946084b07465a364838143b043a043804350627041b4804380a6946084b07454a36483708340838743b0438043 box10526_9_gram5_run0_eq (box10526_9_gram5_run32_eq)

def box10526_9_gram5 : Tree 12 := .close 49 0xa05454a3a0435062438154b0b4805340a3b7b0a553b450b4ba946084b37465a354a364838143b043a04350624381b480ba405340a6946084b07465a364838143b043a043804350627041b4804380a6946084b07454a36483708340838743b0438043
private theorem box10526_9_gram5_checked : box10526_9_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_9_gram5_run (by decide +kernel)

private def box10526_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram4_right.bind (run row10526Orientation.signs 32 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480ba40a8405340a3b7ba9465a354a3b043a0435062ba40a3b7b9a7ba9465a3b643b4803260ba4053b7a687a6946084b374b07464838743b043a043804370434031))).map Grid.toRows)
private def box10526_9_gram6_run0 : Option (Grid 12) := box10526_9_gram6_run0Rows.map Grid.ofRows
private theorem box10526_9_gram6_run0_eq : (box10526_9_gram4_right.bind (run row10526Orientation.signs 32 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480ba40a8405340a3b7ba9465a354a3b043a0435062ba40a3b7b9a7ba9465a3b643b4803260ba4053b7a687a6946084b374b07464838743b043a043804370434031)) = box10526_9_gram6_run0 := by decide +kernel

private def box10526_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram6_run0.bind (run row10526Orientation.signs 25 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480))).map Grid.toRows)
private def box10526_9_gram6_run32 : Option (Grid 12) := box10526_9_gram6_run32Rows.map Grid.ofRows
private theorem box10526_9_gram6_run32_eq : (box10526_9_gram6_run0.bind (run row10526Orientation.signs 25 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480)) = box10526_9_gram6_run32 := by decide +kernel

private theorem box10526_9_gram6_run : box10526_9_gram4_right.bind (run row10526Orientation.signs 57 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480ba40a8405340a3b7ba9465a354a3b043a0435062ba40a3b7b9a7ba9465a3b643b4803260ba4053b7a687a6946084b374b07464838743b043a043804370434031) = box10526_9_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 25 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480ba40a8405340a3b7ba9465a354a3b043a0435062ba40a3b7b9a7ba9465a3b643b4803260ba4053b7a687a6946084b374b07464838743b043a043804370434031 box10526_9_gram6_run0_eq (box10526_9_gram6_run32_eq)

def box10526_9_gram6 : Tree 12 := .close 57 0x652060a8a0b550b4a69465a364a354a3a65350626052b4805340652060b8a3b7b0a553b450b465a354a3a04350626032b480ba40a8405340a3b7ba9465a354a3b043a0435062ba40a3b7b9a7ba9465a3b643b4803260ba4053b7a687a6946084b374b07464838743b043a043804370434031
private theorem box10526_9_gram6_checked : box10526_9_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_9_gram6_run (by decide +kernel)

def box10526_9_gram4 : Tree 12 := .split 4 0x65a354a7a694a974 3 4 (70170161236620) box10526_9_gram5 box10526_9_gram6
private theorem box10526_9_gram4_checked : box10526_9_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_9_gram4_run box10526_9_gram4_left_eq box10526_9_gram4_right_eq box10526_9_gram5_checked box10526_9_gram6_checked

def box10526_9_gram2 : Tree 12 := .split 16 0x53b7b183b374a04143808043403143806483a183814380434031438040314380 4 7 (-136730632229493) box10526_9_gram3 box10526_9_gram4
private theorem box10526_9_gram2_checked : box10526_9_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_9_gram2_run box10526_9_gram2_left_eq box10526_9_gram2_right_eq box10526_9_gram3_checked box10526_9_gram4_checked

private def box10526_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram1_right.bind (run row10526Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10526_9_gram7_run0 : Option (Grid 12) := box10526_9_gram7_run0Rows.map Grid.ofRows
private theorem box10526_9_gram7_run0_eq : (box10526_9_gram1_right.bind (run row10526Orientation.signs 1 0x7043)) = box10526_9_gram7_run0 := by decide +kernel

private theorem box10526_9_gram7_run : box10526_9_gram1_right.bind (run row10526Orientation.signs 1 0x7043) = box10526_9_gram7_run0 :=
  box10526_9_gram7_run0_eq

def box10526_9_gram7 : Tree 12 := .close 1 0x7043
private theorem box10526_9_gram7_checked : box10526_9_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_9_gram7_run (by decide +kernel)

def box10526_9_gram1 : Tree 12 := .split 1 0x75b4 3 4 (89768649900677) box10526_9_gram2 box10526_9_gram7
private theorem box10526_9_gram1_checked : box10526_9_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_9_gram1_run box10526_9_gram1_left_eq box10526_9_gram1_right_eq box10526_9_gram2_checked box10526_9_gram7_checked

private def box10526_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram0_right.bind (run row10526Orientation.signs 6 0x403143804310403143804031))).map Grid.toRows)
private def box10526_9_gram8_run0 : Option (Grid 12) := box10526_9_gram8_run0Rows.map Grid.ofRows
private theorem box10526_9_gram8_run0_eq : (box10526_9_gram0_right.bind (run row10526Orientation.signs 6 0x403143804310403143804031)) = box10526_9_gram8_run0 := by decide +kernel

private theorem box10526_9_gram8_run : box10526_9_gram0_right.bind (run row10526Orientation.signs 6 0x403143804310403143804031) = box10526_9_gram8_run0 :=
  box10526_9_gram8_run0_eq

private def box10526_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram8_run0 0 0 3 4 (95465932855418) false).map Grid.toRows)
private def box10526_9_gram8_left : Option (Grid 12) := box10526_9_gram8_leftRows.map Grid.ofRows
private theorem box10526_9_gram8_left_eq : splitChild? row10526Orientation.signs box10526_9_gram8_run0 0 0 3 4 (95465932855418) false = box10526_9_gram8_left := by decide +kernel

private def box10526_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram8_run0 0 0 3 4 (95465932855418) true).map Grid.toRows)
private def box10526_9_gram8_right : Option (Grid 12) := box10526_9_gram8_rightRows.map Grid.ofRows
private theorem box10526_9_gram8_right_eq : splitChild? row10526Orientation.signs box10526_9_gram8_run0 0 0 3 4 (95465932855418) true = box10526_9_gram8_right := by decide +kernel

private def box10526_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram8_left.bind (run row10526Orientation.signs 16 0x21307691a041326076b9618460846483a183b6438143603240314380b3844031))).map Grid.toRows)
private def box10526_9_gram9_run0 : Option (Grid 12) := box10526_9_gram9_run0Rows.map Grid.ofRows
private theorem box10526_9_gram9_run0_eq : (box10526_9_gram8_left.bind (run row10526Orientation.signs 16 0x21307691a041326076b9618460846483a183b6438143603240314380b3844031)) = box10526_9_gram9_run0 := by decide +kernel

private theorem box10526_9_gram9_run : box10526_9_gram8_left.bind (run row10526Orientation.signs 16 0x21307691a041326076b9618460846483a183b6438143603240314380b3844031) = box10526_9_gram9_run0 :=
  box10526_9_gram9_run0_eq

private def box10526_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram9_run0 0 0 4 7 (-69094882116934) false).map Grid.toRows)
private def box10526_9_gram9_left : Option (Grid 12) := box10526_9_gram9_leftRows.map Grid.ofRows
private theorem box10526_9_gram9_left_eq : splitChild? row10526Orientation.signs box10526_9_gram9_run0 0 0 4 7 (-69094882116934) false = box10526_9_gram9_left := by decide +kernel

private def box10526_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram9_run0 0 0 4 7 (-69094882116934) true).map Grid.toRows)
private def box10526_9_gram9_right : Option (Grid 12) := box10526_9_gram9_rightRows.map Grid.ofRows
private theorem box10526_9_gram9_right_eq : splitChild? row10526Orientation.signs box10526_9_gram9_run0 0 0 4 7 (-69094882116934) true = box10526_9_gram9_right := by decide +kernel

private def box10526_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram9_left.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_9_gram10_run0 : Option (Grid 12) := box10526_9_gram10_run0Rows.map Grid.ofRows
private theorem box10526_9_gram10_run0_eq : (box10526_9_gram9_left.bind (run row10526Orientation.signs 1 0xa974)) = box10526_9_gram10_run0 := by decide +kernel

private theorem box10526_9_gram10_run : box10526_9_gram9_left.bind (run row10526Orientation.signs 1 0xa974) = box10526_9_gram10_run0 :=
  box10526_9_gram10_run0_eq

private def box10526_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram10_run0 0 0 3 4 (72164010372273) false).map Grid.toRows)
private def box10526_9_gram10_left : Option (Grid 12) := box10526_9_gram10_leftRows.map Grid.ofRows
private theorem box10526_9_gram10_left_eq : splitChild? row10526Orientation.signs box10526_9_gram10_run0 0 0 3 4 (72164010372273) false = box10526_9_gram10_left := by decide +kernel

private def box10526_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram10_run0 0 0 3 4 (72164010372273) true).map Grid.toRows)
private def box10526_9_gram10_right : Option (Grid 12) := box10526_9_gram10_rightRows.map Grid.ofRows
private theorem box10526_9_gram10_right_eq : splitChild? row10526Orientation.signs box10526_9_gram10_run0 0 0 3 4 (72164010372273) true = box10526_9_gram10_right := by decide +kernel

private def box10526_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram10_left.bind (run row10526Orientation.signs 32 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a14381437143b043a0437043603276918031438032402130429670a4a694b38461846084648392638143a043804343803260421093a460846483a1834083b07381438043))).map Grid.toRows)
private def box10526_9_gram11_run0 : Option (Grid 12) := box10526_9_gram11_run0Rows.map Grid.ofRows
private theorem box10526_9_gram11_run0_eq : (box10526_9_gram10_left.bind (run row10526Orientation.signs 32 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a14381437143b043a0437043603276918031438032402130429670a4a694b38461846084648392638143a043804343803260421093a460846483a1834083b07381438043)) = box10526_9_gram11_run0 := by decide +kernel

private def box10526_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram11_run0.bind (run row10526Orientation.signs 32 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a1438143))).map Grid.toRows)
private def box10526_9_gram11_run32 : Option (Grid 12) := box10526_9_gram11_run32Rows.map Grid.ofRows
private theorem box10526_9_gram11_run32_eq : (box10526_9_gram11_run0.bind (run row10526Orientation.signs 32 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a1438143)) = box10526_9_gram11_run32 := by decide +kernel

private def box10526_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram11_run32.bind (run row10526Orientation.signs 32 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130))).map Grid.toRows)
private def box10526_9_gram11_run64 : Option (Grid 12) := box10526_9_gram11_run64Rows.map Grid.ofRows
private theorem box10526_9_gram11_run64_eq : (box10526_9_gram11_run32.bind (run row10526Orientation.signs 32 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130)) = box10526_9_gram11_run64 := by decide +kernel

private def box10526_9_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram11_run64.bind (run row10526Orientation.signs 2 0x20a882a6))).map Grid.toRows)
private def box10526_9_gram11_run96 : Option (Grid 12) := box10526_9_gram11_run96Rows.map Grid.ofRows
private theorem box10526_9_gram11_run96_eq : (box10526_9_gram11_run64.bind (run row10526Orientation.signs 2 0x20a882a6)) = box10526_9_gram11_run96 := by decide +kernel

private theorem box10526_9_gram11_run : box10526_9_gram10_left.bind (run row10526Orientation.signs 98 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a14381437143b043a0437043603276918031438032402130429670a4a694b38461846084648392638143a043804343803260421093a460846483a1834083b07381438043) = box10526_9_gram11_run96 :=
  run_from_eq row10526Orientation.signs 32 66 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a14381437143b043a0437043603276918031438032402130429670a4a694b38461846084648392638143a043804343803260421093a460846483a1834083b07381438043 box10526_9_gram11_run0_eq (run_from_eq row10526Orientation.signs 32 34 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a1438143 box10526_9_gram11_run32_eq (run_from_eq row10526Orientation.signs 32 2 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130 box10526_9_gram11_run64_eq (box10526_9_gram11_run96_eq)))

def box10526_9_gram11 : Tree 12 := .close 98 0x20a882a6a286a076a2b5b2a56084a643b24360a2a062b342a6326432769182a042a0ba40a840a2403240a2b5b2a5a2634263a643b243a043b04242314380b24032402130632042106184608442636470ba4032402130632042104296b0846084708387437043603276918031438064706170764032402130421091a470838743a14381437143b043a0437043603276918031438032402130429670a4a694b38461846084648392638143a043804343803260421093a460846483a1834083b07381438043
private theorem box10526_9_gram11_checked : box10526_9_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box10526_9_gram11_run (by decide +kernel)

private def box10526_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram10_right.bind (run row10526Orientation.signs 9 0x2130a1833260b0738143a043704360434031))).map Grid.toRows)
private def box10526_9_gram12_run0 : Option (Grid 12) := box10526_9_gram12_run0Rows.map Grid.ofRows
private theorem box10526_9_gram12_run0_eq : (box10526_9_gram10_right.bind (run row10526Orientation.signs 9 0x2130a1833260b0738143a043704360434031)) = box10526_9_gram12_run0 := by decide +kernel

private theorem box10526_9_gram12_run : box10526_9_gram10_right.bind (run row10526Orientation.signs 9 0x2130a1833260b0738143a043704360434031) = box10526_9_gram12_run0 :=
  box10526_9_gram12_run0_eq

private def box10526_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram12_run0 0 0 4 7 (-91983619744444) false).map Grid.toRows)
private def box10526_9_gram12_left : Option (Grid 12) := box10526_9_gram12_leftRows.map Grid.ofRows
private theorem box10526_9_gram12_left_eq : splitChild? row10526Orientation.signs box10526_9_gram12_run0 0 0 4 7 (-91983619744444) false = box10526_9_gram12_left := by decide +kernel

private def box10526_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram12_run0 0 0 4 7 (-91983619744444) true).map Grid.toRows)
private def box10526_9_gram12_right : Option (Grid 12) := box10526_9_gram12_rightRows.map Grid.ofRows
private theorem box10526_9_gram12_right_eq : splitChild? row10526Orientation.signs box10526_9_gram12_run0 0 0 4 7 (-91983619744444) true = box10526_9_gram12_right := by decide +kernel

private def box10526_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374))).map Grid.toRows)
private def box10526_9_gram13_run0 : Option (Grid 12) := box10526_9_gram13_run0Rows.map Grid.ofRows
private theorem box10526_9_gram13_run0_eq : (box10526_9_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374)) = box10526_9_gram13_run0 := by decide +kernel

private theorem box10526_9_gram13_run : box10526_9_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374) = box10526_9_gram13_run0 :=
  box10526_9_gram13_run0_eq

private def box10526_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram13_run0 0 0 3 4 (83814971613845) false).map Grid.toRows)
private def box10526_9_gram13_left : Option (Grid 12) := box10526_9_gram13_leftRows.map Grid.ofRows
private theorem box10526_9_gram13_left_eq : splitChild? row10526Orientation.signs box10526_9_gram13_run0 0 0 3 4 (83814971613845) false = box10526_9_gram13_left := by decide +kernel

private def box10526_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_9_gram13_run0 0 0 3 4 (83814971613845) true).map Grid.toRows)
private def box10526_9_gram13_right : Option (Grid 12) := box10526_9_gram13_rightRows.map Grid.ofRows
private theorem box10526_9_gram13_right_eq : splitChild? row10526Orientation.signs box10526_9_gram13_run0 0 0 3 4 (83814971613845) true = box10526_9_gram13_right := by decide +kernel

private def box10526_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram13_left.bind (run row10526Orientation.signs 32 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691423164706170926032402130429660846032769142316470617092603240213042966184608460327691423164706170926032402130421042966184608460327691647061709260326021306184608460327691647061703260ba40a84090a4a074926370436032769170b493a491a46183a1438143b043a043804360434031))).map Grid.toRows)
private def box10526_9_gram14_run0 : Option (Grid 12) := box10526_9_gram14_run0Rows.map Grid.ofRows
private theorem box10526_9_gram14_run0_eq : (box10526_9_gram13_left.bind (run row10526Orientation.signs 32 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691423164706170926032402130429660846032769142316470617092603240213042966184608460327691423164706170926032402130421042966184608460327691647061709260326021306184608460327691647061703260ba40a84090a4a074926370436032769170b493a491a46183a1438143b043a043804360434031)) = box10526_9_gram14_run0 := by decide +kernel

private def box10526_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram14_run0.bind (run row10526Orientation.signs 32 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b24032402130429660846032769142316470617092603240213042966084603276914231647061709260324021304296618460846032769142316470617092603240213042104296618460846032))).map Grid.toRows)
private def box10526_9_gram14_run32 : Option (Grid 12) := box10526_9_gram14_run32Rows.map Grid.ofRows
private theorem box10526_9_gram14_run32_eq : (box10526_9_gram14_run0.bind (run row10526Orientation.signs 32 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b24032402130429660846032769142316470617092603240213042966084603276914231647061709260324021304296618460846032769142316470617092603240213042104296618460846032)) = box10526_9_gram14_run32 := by decide +kernel

private def box10526_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram14_run32.bind (run row10526Orientation.signs 32 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691))).map Grid.toRows)
private def box10526_9_gram14_run64 : Option (Grid 12) := box10526_9_gram14_run64Rows.map Grid.ofRows
private theorem box10526_9_gram14_run64_eq : (box10526_9_gram14_run32.bind (run row10526Orientation.signs 32 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691)) = box10526_9_gram14_run64 := by decide +kernel

private def box10526_9_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram14_run64.bind (run row10526Orientation.signs 15 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084))).map Grid.toRows)
private def box10526_9_gram14_run96 : Option (Grid 12) := box10526_9_gram14_run96Rows.map Grid.ofRows
private theorem box10526_9_gram14_run96_eq : (box10526_9_gram14_run64.bind (run row10526Orientation.signs 15 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084)) = box10526_9_gram14_run96 := by decide +kernel

private theorem box10526_9_gram14_run : box10526_9_gram13_left.bind (run row10526Orientation.signs 111 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691423164706170926032402130429660846032769142316470617092603240213042966184608460327691423164706170926032402130421042966184608460327691647061709260326021306184608460327691647061703260ba40a84090a4a074926370436032769170b493a491a46183a1438143b043a043804360434031) = box10526_9_gram14_run96 :=
  run_from_eq row10526Orientation.signs 32 79 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691423164706170926032402130429660846032769142316470617092603240213042966184608460327691423164706170926032402130421042966184608460327691647061709260326021306184608460327691647061703260ba40a84090a4a074926370436032769170b493a491a46183a1438143b043a043804360434031 box10526_9_gram14_run0_eq (run_from_eq row10526Orientation.signs 32 47 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b24032402130429660846032769142316470617092603240213042966084603276914231647061709260324021304296618460846032769142316470617092603240213042104296618460846032 box10526_9_gram14_run32_eq (run_from_eq row10526Orientation.signs 32 15 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691 box10526_9_gram14_run64_eq (box10526_9_gram14_run96_eq)))

def box10526_9_gram14 : Tree 12 := .close 111 0x20a882a6a2b5b2a5a694a263a062a632643242a0b2403240a2b5a6946084426342a06470b24032404286a2b56032423182a0b240324021304286a2b5423182a0b240324021304296a2b5423164709260b240324021304296608460327691423164706170926032402130429660846032769142316470617092603240213042966184608460327691423164706170926032402130421042966184608460327691647061709260326021306184608460327691647061703260ba40a84090a4a074926370436032769170b493a491a46183a1438143b043a043804360434031
private theorem box10526_9_gram14_checked : box10526_9_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_9_gram14_run (by decide +kernel)

private def box10526_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram13_right.bind (run row10526Orientation.signs 32 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b5423182a0b24021304286a2b582a0ba40a840b2403240a2b582a342a3a0434231b24032402130a3b74231ba4032404210a694b07442a36483b043a043804370434031))).map Grid.toRows)
private def box10526_9_gram15_run0 : Option (Grid 12) := box10526_9_gram15_run0Rows.map Grid.ofRows
private theorem box10526_9_gram15_run0_eq : (box10526_9_gram13_right.bind (run row10526Orientation.signs 32 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b5423182a0b24021304286a2b582a0ba40a840b2403240a2b582a342a3a0434231b24032402130a3b74231ba4032404210a694b07442a36483b043a043804370434031)) = box10526_9_gram15_run0 := by decide +kernel

private def box10526_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram15_run0.bind (run row10526Orientation.signs 16 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b54231))).map Grid.toRows)
private def box10526_9_gram15_run32 : Option (Grid 12) := box10526_9_gram15_run32Rows.map Grid.ofRows
private theorem box10526_9_gram15_run32_eq : (box10526_9_gram15_run0.bind (run row10526Orientation.signs 16 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b54231)) = box10526_9_gram15_run32 := by decide +kernel

private theorem box10526_9_gram15_run : box10526_9_gram13_right.bind (run row10526Orientation.signs 48 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b5423182a0b24021304286a2b582a0ba40a840b2403240a2b582a342a3a0434231b24032402130a3b74231ba4032404210a694b07442a36483b043a043804370434031) = box10526_9_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 16 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b5423182a0b24021304286a2b582a0ba40a840b2403240a2b582a342a3a0434231b24032402130a3b74231ba4032404210a694b07442a36483b043a043804370434031 box10526_9_gram15_run0_eq (box10526_9_gram15_run32_eq)

def box10526_9_gram15 : Tree 12 := .close 48 0x43214280213032a882a6a2b5a6944263a63264324231b24032404286a2b5423182a0b24021304286a2b582a0ba40a840b2403240a2b582a342a3a0434231b24032402130a3b74231ba4032404210a694b07442a36483b043a043804370434031
private theorem box10526_9_gram15_checked : box10526_9_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_9_gram15_run (by decide +kernel)

def box10526_9_gram13 : Tree 12 := .split 2 0xa974b374 3 4 (83814971613845) box10526_9_gram14 box10526_9_gram15
private theorem box10526_9_gram13_checked : box10526_9_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box10526_9_gram13_run box10526_9_gram13_left_eq box10526_9_gram13_right_eq box10526_9_gram14_checked box10526_9_gram15_checked

private def box10526_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram12_right.bind (run row10526Orientation.signs 32 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b240324021304263603242313240213042104276769164706170324021304210429670636032769164709260326061746074603276916470617072a86174718392638743769164706170a840874093a491a490a4ba94a974a374a174b074a07471437043))).map Grid.toRows)
private def box10526_9_gram16_run0 : Option (Grid 12) := box10526_9_gram16_run0Rows.map Grid.ofRows
private theorem box10526_9_gram16_run0_eq : (box10526_9_gram12_right.bind (run row10526Orientation.signs 32 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b240324021304263603242313240213042104276769164706170324021304210429670636032769164709260326061746074603276916470617072a86174718392638743769164706170a840874093a491a490a4ba94a974a374a174b074a07471437043)) = box10526_9_gram16_run0 := by decide +kernel

private def box10526_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram16_run0.bind (run row10526Orientation.signs 32 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b24032402130426360324231324021304210427676916470617032402130421042967063))).map Grid.toRows)
private def box10526_9_gram16_run32 : Option (Grid 12) := box10526_9_gram16_run32Rows.map Grid.ofRows
private theorem box10526_9_gram16_run32_eq : (box10526_9_gram16_run0.bind (run row10526Orientation.signs 32 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b24032402130426360324231324021304210427676916470617032402130421042967063)) = box10526_9_gram16_run32 := by decide +kernel

private def box10526_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram16_run32.bind (run row10526Orientation.signs 30 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632))).map Grid.toRows)
private def box10526_9_gram16_run64 : Option (Grid 12) := box10526_9_gram16_run64Rows.map Grid.ofRows
private theorem box10526_9_gram16_run64_eq : (box10526_9_gram16_run32.bind (run row10526Orientation.signs 30 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632)) = box10526_9_gram16_run64 := by decide +kernel

private theorem box10526_9_gram16_run : box10526_9_gram12_right.bind (run row10526Orientation.signs 94 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b240324021304263603242313240213042104276769164706170324021304210429670636032769164709260326061746074603276916470617072a86174718392638743769164706170a840874093a491a490a4ba94a974a374a174b074a07471437043) = box10526_9_gram16_run64 :=
  run_from_eq row10526Orientation.signs 32 62 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b240324021304263603242313240213042104276769164706170324021304210429670636032769164709260326061746074603276916470617072a86174718392638743769164706170a840874093a491a490a4ba94a974a374a174b074a07471437043 box10526_9_gram16_run0_eq (run_from_eq row10526Orientation.signs 32 30 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b24032402130426360324231324021304210427676916470617032402130421042967063 box10526_9_gram16_run32_eq (box10526_9_gram16_run64_eq))

def box10526_9_gram16 : Tree 12 := .close 94 0xa673764374a26482a342a63282a042a042807240324082a6a2b5b2a5a694a263426382a042a06470ba407640b2403240a2b5a69460844263b042a632603242316470b24032402130a2b5a694426360327691423164706170b240324021304263603242313240213042104276769164706170324021304210429670636032769164709260326061746074603276916470617072a86174718392638743769164706170a840874093a491a490a4ba94a974a374a174b074a07471437043
private theorem box10526_9_gram16_checked : box10526_9_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box10526_9_gram16_run (by decide +kernel)

def box10526_9_gram12 : Tree 12 := .split 9 0x2130a1833260b0738143a043704360434031 4 7 (-91983619744444) box10526_9_gram13 box10526_9_gram16
private theorem box10526_9_gram12_checked : box10526_9_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_9_gram12_run box10526_9_gram12_left_eq box10526_9_gram12_right_eq box10526_9_gram13_checked box10526_9_gram16_checked

def box10526_9_gram10 : Tree 12 := .split 1 0xa974 3 4 (72164010372273) box10526_9_gram11 box10526_9_gram12
private theorem box10526_9_gram10_checked : box10526_9_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_9_gram10_run box10526_9_gram10_left_eq box10526_9_gram10_right_eq box10526_9_gram11_checked box10526_9_gram12_checked

private def box10526_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram9_right.bind (run row10526Orientation.signs 20 0x7610619791a4a174617460747183607370637643769164706170874074a9a197a974706376437043))).map Grid.toRows)
private def box10526_9_gram17_run0 : Option (Grid 12) := box10526_9_gram17_run0Rows.map Grid.ofRows
private theorem box10526_9_gram17_run0_eq : (box10526_9_gram9_right.bind (run row10526Orientation.signs 20 0x7610619791a4a174617460747183607370637643769164706170874074a9a197a974706376437043)) = box10526_9_gram17_run0 := by decide +kernel

private theorem box10526_9_gram17_run : box10526_9_gram9_right.bind (run row10526Orientation.signs 20 0x7610619791a4a174617460747183607370637643769164706170874074a9a197a974706376437043) = box10526_9_gram17_run0 :=
  box10526_9_gram17_run0_eq

def box10526_9_gram17 : Tree 12 := .close 20 0x7610619791a4a174617460747183607370637643769164706170874074a9a197a974706376437043
private theorem box10526_9_gram17_checked : box10526_9_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_9_gram17_run (by decide +kernel)

def box10526_9_gram9 : Tree 12 := .split 16 0x21307691a041326076b9618460846483a183b6438143603240314380b3844031 4 7 (-69094882116934) box10526_9_gram10 box10526_9_gram17
private theorem box10526_9_gram9_checked : box10526_9_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_9_gram9_run box10526_9_gram9_left_eq box10526_9_gram9_right_eq box10526_9_gram10_checked box10526_9_gram17_checked

private def box10526_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram8_right.bind (run row10526Orientation.signs 32 0x4310408660848043603240316480324064204310428660848043643260324231403182403240213064204310608464838043603242314031324021304310423140313240431042104031431042a340314310))).map Grid.toRows)
private def box10526_9_gram18_run0 : Option (Grid 12) := box10526_9_gram18_run0Rows.map Grid.ofRows
private theorem box10526_9_gram18_run0_eq : (box10526_9_gram8_right.bind (run row10526Orientation.signs 32 0x4310408660848043603240316480324064204310428660848043643260324231403182403240213064204310608464838043603242314031324021304310423140313240431042104031431042a340314310)) = box10526_9_gram18_run0 := by decide +kernel

private def box10526_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_9_gram18_run0.bind (run row10526Orientation.signs 9 0x431040866084804360324031648032406420))).map Grid.toRows)
private def box10526_9_gram18_run32 : Option (Grid 12) := box10526_9_gram18_run32Rows.map Grid.ofRows
private theorem box10526_9_gram18_run32_eq : (box10526_9_gram18_run0.bind (run row10526Orientation.signs 9 0x431040866084804360324031648032406420)) = box10526_9_gram18_run32 := by decide +kernel

private theorem box10526_9_gram18_run : box10526_9_gram8_right.bind (run row10526Orientation.signs 41 0x4310408660848043603240316480324064204310428660848043643260324231403182403240213064204310608464838043603242314031324021304310423140313240431042104031431042a340314310) = box10526_9_gram18_run32 :=
  run_from_eq row10526Orientation.signs 32 9 0x4310408660848043603240316480324064204310428660848043643260324231403182403240213064204310608464838043603242314031324021304310423140313240431042104031431042a340314310 box10526_9_gram18_run0_eq (box10526_9_gram18_run32_eq)

def box10526_9_gram18 : Tree 12 := .close 41 0x4310408660848043603240316480324064204310428660848043643260324231403182403240213064204310608464838043603242314031324021304310423140313240431042104031431042a340314310
private theorem box10526_9_gram18_checked : box10526_9_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_9_gram18_run (by decide +kernel)

def box10526_9_gram8 : Tree 12 := .split 6 0x403143804310403143804031 3 4 (95465932855418) box10526_9_gram9 box10526_9_gram18
private theorem box10526_9_gram8_checked : box10526_9_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_9_gram8_run box10526_9_gram8_left_eq box10526_9_gram8_right_eq box10526_9_gram9_checked box10526_9_gram18_checked

def box10526_9_gram0 : Tree 12 := .split 4 0x213082a372633260 4 7 (-114872357371954) box10526_9_gram1 box10526_9_gram8
private theorem box10526_9_gram0_checked : box10526_9_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_9_start = true :=
  Tree.checkToFrom_split_eq box10526_9_gram0_run box10526_9_gram0_left_eq box10526_9_gram0_right_eq box10526_9_gram1_checked box10526_9_gram8_checked

def box10526_9 : CoherenceTree 12 := .box box10526_9_gram0

theorem box10526_9_checked : box10526_9.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10526_9_gram0)
    box10526_9_start_eq box10526_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
