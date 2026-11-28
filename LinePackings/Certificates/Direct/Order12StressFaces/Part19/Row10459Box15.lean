module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10459_15_start : Option (Grid 12) := box10459_15_startRows.map Grid.ofRows
private theorem box10459_15_start_eq : (some (angleStart row10459Pattern row10459Cuts (209329421742506, 209698857649439))) = box10459_15_start := by decide +kernel

private def box10459_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_start.bind (run row10459Orientation.signs 3 0x2130a0833270))).map Grid.toRows)
private def box10459_15_gram0_run0 : Option (Grid 12) := box10459_15_gram0_run0Rows.map Grid.ofRows
private theorem box10459_15_gram0_run0_eq : (box10459_15_start.bind (run row10459Orientation.signs 3 0x2130a0833270)) = box10459_15_gram0_run0 := by decide +kernel

private theorem box10459_15_gram0_run : box10459_15_start.bind (run row10459Orientation.signs 3 0x2130a0833270) = box10459_15_gram0_run0 :=
  box10459_15_gram0_run0_eq

private def box10459_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram0_run0 0 0 4 7 (-121688028904289) false).map Grid.toRows)
private def box10459_15_gram0_left : Option (Grid 12) := box10459_15_gram0_leftRows.map Grid.ofRows
private theorem box10459_15_gram0_left_eq : splitChild? row10459Orientation.signs box10459_15_gram0_run0 0 0 4 7 (-121688028904289) false = box10459_15_gram0_left := by decide +kernel

private def box10459_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram0_run0 0 0 4 7 (-121688028904289) true).map Grid.toRows)
private def box10459_15_gram0_right : Option (Grid 12) := box10459_15_gram0_rightRows.map Grid.ofRows
private theorem box10459_15_gram0_right_eq : splitChild? row10459Orientation.signs box10459_15_gram0_run0 0 0 4 7 (-121688028904289) true = box10459_15_gram0_right := by decide +kernel

private def box10459_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_15_gram1_run0 : Option (Grid 12) := box10459_15_gram1_run0Rows.map Grid.ofRows
private theorem box10459_15_gram1_run0_eq : (box10459_15_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_15_gram1_run0 := by decide +kernel

private theorem box10459_15_gram1_run : box10459_15_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_15_gram1_run0 :=
  box10459_15_gram1_run0_eq

def box10459_15_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_15_gram1_checked : box10459_15_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_15_gram1_run (by decide +kernel)

private def box10459_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram0_right.bind (run row10459Orientation.signs 13 0x4031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box10459_15_gram2_run0 : Option (Grid 12) := box10459_15_gram2_run0Rows.map Grid.ofRows
private theorem box10459_15_gram2_run0_eq : (box10459_15_gram0_right.bind (run row10459Orientation.signs 13 0x4031438043104031438043104031438043104031438040314380)) = box10459_15_gram2_run0 := by decide +kernel

private theorem box10459_15_gram2_run : box10459_15_gram0_right.bind (run row10459Orientation.signs 13 0x4031438043104031438043104031438043104031438040314380) = box10459_15_gram2_run0 :=
  box10459_15_gram2_run0_eq

private def box10459_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram2_run0 0 0 3 4 (101006906914933) false).map Grid.toRows)
private def box10459_15_gram2_left : Option (Grid 12) := box10459_15_gram2_leftRows.map Grid.ofRows
private theorem box10459_15_gram2_left_eq : splitChild? row10459Orientation.signs box10459_15_gram2_run0 0 0 3 4 (101006906914933) false = box10459_15_gram2_left := by decide +kernel

private def box10459_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram2_run0 0 0 3 4 (101006906914933) true).map Grid.toRows)
private def box10459_15_gram2_right : Option (Grid 12) := box10459_15_gram2_rightRows.map Grid.ofRows
private theorem box10459_15_gram2_right_eq : splitChild? row10459Orientation.signs box10459_15_gram2_run0 0 0 3 4 (101006906914933) true = box10459_15_gram2_right := by decide +kernel

private def box10459_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram2_left.bind (run row10459Orientation.signs 2 0x43804031))).map Grid.toRows)
private def box10459_15_gram3_run0 : Option (Grid 12) := box10459_15_gram3_run0Rows.map Grid.ofRows
private theorem box10459_15_gram3_run0_eq : (box10459_15_gram2_left.bind (run row10459Orientation.signs 2 0x43804031)) = box10459_15_gram3_run0 := by decide +kernel

private theorem box10459_15_gram3_run : box10459_15_gram2_left.bind (run row10459Orientation.signs 2 0x43804031) = box10459_15_gram3_run0 :=
  box10459_15_gram3_run0_eq

private def box10459_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram3_run0 0 0 4 7 (-84414475039807) false).map Grid.toRows)
private def box10459_15_gram3_left : Option (Grid 12) := box10459_15_gram3_leftRows.map Grid.ofRows
private theorem box10459_15_gram3_left_eq : splitChild? row10459Orientation.signs box10459_15_gram3_run0 0 0 4 7 (-84414475039807) false = box10459_15_gram3_left := by decide +kernel

private def box10459_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram3_run0 0 0 4 7 (-84414475039807) true).map Grid.toRows)
private def box10459_15_gram3_right : Option (Grid 12) := box10459_15_gram3_rightRows.map Grid.ofRows
private theorem box10459_15_gram3_right_eq : splitChild? row10459Orientation.signs box10459_15_gram3_run0 0 0 4 7 (-84414475039807) true = box10459_15_gram3_right := by decide +kernel

private def box10459_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram3_left.bind (run row10459Orientation.signs 3 0xa05454a7a974))).map Grid.toRows)
private def box10459_15_gram4_run0 : Option (Grid 12) := box10459_15_gram4_run0Rows.map Grid.ofRows
private theorem box10459_15_gram4_run0_eq : (box10459_15_gram3_left.bind (run row10459Orientation.signs 3 0xa05454a7a974)) = box10459_15_gram4_run0 := by decide +kernel

private theorem box10459_15_gram4_run : box10459_15_gram3_left.bind (run row10459Orientation.signs 3 0xa05454a7a974) = box10459_15_gram4_run0 :=
  box10459_15_gram4_run0_eq

private def box10459_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram4_run0 0 0 3 4 (77154862349150) false).map Grid.toRows)
private def box10459_15_gram4_left : Option (Grid 12) := box10459_15_gram4_leftRows.map Grid.ofRows
private theorem box10459_15_gram4_left_eq : splitChild? row10459Orientation.signs box10459_15_gram4_run0 0 0 3 4 (77154862349150) false = box10459_15_gram4_left := by decide +kernel

private def box10459_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram4_run0 0 0 3 4 (77154862349150) true).map Grid.toRows)
private def box10459_15_gram4_right : Option (Grid 12) := box10459_15_gram4_rightRows.map Grid.ofRows
private theorem box10459_15_gram4_right_eq : splitChild? row10459Orientation.signs box10459_15_gram4_run0 0 0 3 4 (77154862349150) true = box10459_15_gram4_right := by decide +kernel

private def box10459_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram4_left.bind (run row10459Orientation.signs 32 0x5074a2547083427387437032423143802130b3a8a8403240421042738031438021303240825442738143a0438043438085404210b09590a44083804350434031))).map Grid.toRows)
private def box10459_15_gram5_run0 : Option (Grid 12) := box10459_15_gram5_run0Rows.map Grid.ofRows
private theorem box10459_15_gram5_run0_eq : (box10459_15_gram4_left.bind (run row10459Orientation.signs 32 0x5074a2547083427387437032423143802130b3a8a8403240421042738031438021303240825442738143a0438043438085404210b09590a44083804350434031)) = box10459_15_gram5_run0 := by decide +kernel

private theorem box10459_15_gram5_run : box10459_15_gram4_left.bind (run row10459Orientation.signs 32 0x5074a2547083427387437032423143802130b3a8a8403240421042738031438021303240825442738143a0438043438085404210b09590a44083804350434031) = box10459_15_gram5_run0 :=
  box10459_15_gram5_run0_eq

private def box10459_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram5_run0 0 0 4 7 (-103051251972048) false).map Grid.toRows)
private def box10459_15_gram5_left : Option (Grid 12) := box10459_15_gram5_leftRows.map Grid.ofRows
private theorem box10459_15_gram5_left_eq : splitChild? row10459Orientation.signs box10459_15_gram5_run0 0 0 4 7 (-103051251972048) false = box10459_15_gram5_left := by decide +kernel

private def box10459_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram5_run0 0 0 4 7 (-103051251972048) true).map Grid.toRows)
private def box10459_15_gram5_right : Option (Grid 12) := box10459_15_gram5_rightRows.map Grid.ofRows
private theorem box10459_15_gram5_right_eq : splitChild? row10459Orientation.signs box10459_15_gram5_run0 0 0 4 7 (-103051251972048) true = box10459_15_gram5_right := by decide +kernel

private def box10459_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram5_left.bind (run row10459Orientation.signs 23 0x80212180213082103210218782b5b2a38732823180318540324021407230713054a75074a2547083427387438143))).map Grid.toRows)
private def box10459_15_gram6_run0 : Option (Grid 12) := box10459_15_gram6_run0Rows.map Grid.ofRows
private theorem box10459_15_gram6_run0_eq : (box10459_15_gram5_left.bind (run row10459Orientation.signs 23 0x80212180213082103210218782b5b2a38732823180318540324021407230713054a75074a2547083427387438143)) = box10459_15_gram6_run0 := by decide +kernel

private theorem box10459_15_gram6_run : box10459_15_gram5_left.bind (run row10459Orientation.signs 23 0x80212180213082103210218782b5b2a38732823180318540324021407230713054a75074a2547083427387438143) = box10459_15_gram6_run0 :=
  box10459_15_gram6_run0_eq

def box10459_15_gram6 : Tree 12 := .close 23 0x80212180213082103210218782b5b2a38732823180318540324021407230713054a75074a2547083427387438143
private theorem box10459_15_gram6_checked : box10459_15_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_15_gram6_run (by decide +kernel)

private def box10459_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram5_right.bind (run row10459Orientation.signs 24 0x54b0b480b0a85074b0528031a84054a7b28782b5b7959574a0745074b2a387438143a043704382718231874085403240))).map Grid.toRows)
private def box10459_15_gram7_run0 : Option (Grid 12) := box10459_15_gram7_run0Rows.map Grid.ofRows
private theorem box10459_15_gram7_run0_eq : (box10459_15_gram5_right.bind (run row10459Orientation.signs 24 0x54b0b480b0a85074b0528031a84054a7b28782b5b7959574a0745074b2a387438143a043704382718231874085403240)) = box10459_15_gram7_run0 := by decide +kernel

private theorem box10459_15_gram7_run : box10459_15_gram5_right.bind (run row10459Orientation.signs 24 0x54b0b480b0a85074b0528031a84054a7b28782b5b7959574a0745074b2a387438143a043704382718231874085403240) = box10459_15_gram7_run0 :=
  box10459_15_gram7_run0_eq

def box10459_15_gram7 : Tree 12 := .close 24 0x54b0b480b0a85074b0528031a84054a7b28782b5b7959574a0745074b2a387438143a043704382718231874085403240
private theorem box10459_15_gram7_checked : box10459_15_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_15_gram7_run (by decide +kernel)

def box10459_15_gram5 : Tree 12 := .split 32 0x5074a2547083427387437032423143802130b3a8a8403240421042738031438021303240825442738143a0438043438085404210b09590a44083804350434031 4 7 (-103051251972048) box10459_15_gram6 box10459_15_gram7
private theorem box10459_15_gram5_checked : box10459_15_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_15_gram5_run box10459_15_gram5_left_eq box10459_15_gram5_right_eq box10459_15_gram6_checked box10459_15_gram7_checked

private def box10459_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram4_right.bind (run row10459Orientation.signs 22 0xb3a8a2544231a84032402130a074703242313240823142318230213060723240421042738143804370434031))).map Grid.toRows)
private def box10459_15_gram8_run0 : Option (Grid 12) := box10459_15_gram8_run0Rows.map Grid.ofRows
private theorem box10459_15_gram8_run0_eq : (box10459_15_gram4_right.bind (run row10459Orientation.signs 22 0xb3a8a2544231a84032402130a074703242313240823142318230213060723240421042738143804370434031)) = box10459_15_gram8_run0 := by decide +kernel

private theorem box10459_15_gram8_run : box10459_15_gram4_right.bind (run row10459Orientation.signs 22 0xb3a8a2544231a84032402130a074703242313240823142318230213060723240421042738143804370434031) = box10459_15_gram8_run0 :=
  box10459_15_gram8_run0_eq

private def box10459_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram8_run0 0 0 4 7 (-103051251972048) false).map Grid.toRows)
private def box10459_15_gram8_left : Option (Grid 12) := box10459_15_gram8_leftRows.map Grid.ofRows
private theorem box10459_15_gram8_left_eq : splitChild? row10459Orientation.signs box10459_15_gram8_run0 0 0 4 7 (-103051251972048) false = box10459_15_gram8_left := by decide +kernel

private def box10459_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram8_run0 0 0 4 7 (-103051251972048) true).map Grid.toRows)
private def box10459_15_gram8_right : Option (Grid 12) := box10459_15_gram8_rightRows.map Grid.ofRows
private theorem box10459_15_gram8_right_eq : splitChild? row10459Orientation.signs box10459_15_gram8_run0 0 0 4 7 (-103051251972048) true = box10459_15_gram8_right := by decide +kernel

private def box10459_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram8_left.bind (run row10459Orientation.signs 32 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a0749054807387434372b052504287327432703242314031a8408540824032407230213054a73274a07490745074b2a3427380738743a04370434372423132402130))).map Grid.toRows)
private def box10459_15_gram9_run0 : Option (Grid 12) := box10459_15_gram9_run0Rows.map Grid.ofRows
private theorem box10459_15_gram9_run0_eq : (box10459_15_gram8_left.bind (run row10459Orientation.signs 32 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a0749054807387434372b052504287327432703242314031a8408540824032407230213054a73274a07490745074b2a3427380738743a04370434372423132402130)) = box10459_15_gram9_run0 := by decide +kernel

private def box10459_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram9_run0.bind (run row10459Orientation.signs 15 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a074))).map Grid.toRows)
private def box10459_15_gram9_run32 : Option (Grid 12) := box10459_15_gram9_run32Rows.map Grid.ofRows
private theorem box10459_15_gram9_run32_eq : (box10459_15_gram9_run0.bind (run row10459Orientation.signs 15 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a074)) = box10459_15_gram9_run32 := by decide +kernel

private theorem box10459_15_gram9_run : box10459_15_gram8_left.bind (run row10459Orientation.signs 47 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a0749054807387434372b052504287327432703242314031a8408540824032407230213054a73274a07490745074b2a3427380738743a04370434372423132402130) = box10459_15_gram9_run32 :=
  run_from_eq row10459Orientation.signs 32 15 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a0749054807387434372b052504287327432703242314031a8408540824032407230213054a73274a07490745074b2a3427380738743a04370434372423132402130 box10459_15_gram9_run0_eq (box10459_15_gram9_run32_eq)

def box10459_15_gram9 : Tree 12 := .close 47 0xb0424231b4804280b4502130b0a854a7b287b08782b574a5b095b785a0749054807387434372b052504287327432703242314031a8408540824032407230213054a73274a07490745074b2a3427380738743a04370434372423132402130
private theorem box10459_15_gram9_checked : box10459_15_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_15_gram9_run (by decide +kernel)

private def box10459_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram8_right.bind (run row10459Orientation.signs 17 0xb062b2a882b5a84085402130b2a882b5a0745074a254b2a385408240324054a75074))).map Grid.toRows)
private def box10459_15_gram10_run0 : Option (Grid 12) := box10459_15_gram10_run0Rows.map Grid.ofRows
private theorem box10459_15_gram10_run0_eq : (box10459_15_gram8_right.bind (run row10459Orientation.signs 17 0xb062b2a882b5a84085402130b2a882b5a0745074a254b2a385408240324054a75074)) = box10459_15_gram10_run0 := by decide +kernel

private theorem box10459_15_gram10_run : box10459_15_gram8_right.bind (run row10459Orientation.signs 17 0xb062b2a882b5a84085402130b2a882b5a0745074a254b2a385408240324054a75074) = box10459_15_gram10_run0 :=
  box10459_15_gram10_run0_eq

private def box10459_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram10_run0 0 0 3 4 (89080884632041) false).map Grid.toRows)
private def box10459_15_gram10_left : Option (Grid 12) := box10459_15_gram10_leftRows.map Grid.ofRows
private theorem box10459_15_gram10_left_eq : splitChild? row10459Orientation.signs box10459_15_gram10_run0 0 0 3 4 (89080884632041) false = box10459_15_gram10_left := by decide +kernel

private def box10459_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram10_run0 0 0 3 4 (89080884632041) true).map Grid.toRows)
private def box10459_15_gram10_right : Option (Grid 12) := box10459_15_gram10_rightRows.map Grid.ofRows
private theorem box10459_15_gram10_right_eq : splitChild? row10459Orientation.signs box10459_15_gram10_run0 0 0 3 4 (89080884632041) true = box10459_15_gram10_right := by decide +kernel

private def box10459_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram10_left.bind (run row10459Orientation.signs 15 0x40b8b452b0525042423142802130b2a882b5854032405074804370434031))).map Grid.toRows)
private def box10459_15_gram11_run0 : Option (Grid 12) := box10459_15_gram11_run0Rows.map Grid.ofRows
private theorem box10459_15_gram11_run0_eq : (box10459_15_gram10_left.bind (run row10459Orientation.signs 15 0x40b8b452b0525042423142802130b2a882b5854032405074804370434031)) = box10459_15_gram11_run0 := by decide +kernel

private theorem box10459_15_gram11_run : box10459_15_gram10_left.bind (run row10459Orientation.signs 15 0x40b8b452b0525042423142802130b2a882b5854032405074804370434031) = box10459_15_gram11_run0 :=
  box10459_15_gram11_run0_eq

def box10459_15_gram11 : Tree 12 := .close 15 0x40b8b452b0525042423142802130b2a882b5854032405074804370434031
private theorem box10459_15_gram11_checked : box10459_15_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_15_gram11_run (by decide +kernel)

private def box10459_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram10_right.bind (run row10459Orientation.signs 26 0xb054b483b352b052b3425342504232414231b4a0b2a0a28042802130b4203210b0a82184a0744273a2438143a043804342314031))).map Grid.toRows)
private def box10459_15_gram12_run0 : Option (Grid 12) := box10459_15_gram12_run0Rows.map Grid.ofRows
private theorem box10459_15_gram12_run0_eq : (box10459_15_gram10_right.bind (run row10459Orientation.signs 26 0xb054b483b352b052b3425342504232414231b4a0b2a0a28042802130b4203210b0a82184a0744273a2438143a043804342314031)) = box10459_15_gram12_run0 := by decide +kernel

private theorem box10459_15_gram12_run : box10459_15_gram10_right.bind (run row10459Orientation.signs 26 0xb054b483b352b052b3425342504232414231b4a0b2a0a28042802130b4203210b0a82184a0744273a2438143a043804342314031) = box10459_15_gram12_run0 :=
  box10459_15_gram12_run0_eq

def box10459_15_gram12 : Tree 12 := .close 26 0xb054b483b352b052b3425342504232414231b4a0b2a0a28042802130b4203210b0a82184a0744273a2438143a043804342314031
private theorem box10459_15_gram12_checked : box10459_15_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_15_gram12_run (by decide +kernel)

def box10459_15_gram10 : Tree 12 := .split 17 0xb062b2a882b5a84085402130b2a882b5a0745074a254b2a385408240324054a75074 3 4 (89080884632041) box10459_15_gram11 box10459_15_gram12
private theorem box10459_15_gram10_checked : box10459_15_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_15_gram10_run box10459_15_gram10_left_eq box10459_15_gram10_right_eq box10459_15_gram11_checked box10459_15_gram12_checked

def box10459_15_gram8 : Tree 12 := .split 22 0xb3a8a2544231a84032402130a074703242313240823142318230213060723240421042738143804370434031 4 7 (-103051251972048) box10459_15_gram9 box10459_15_gram10
private theorem box10459_15_gram8_checked : box10459_15_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_15_gram8_run box10459_15_gram8_left_eq box10459_15_gram8_right_eq box10459_15_gram9_checked box10459_15_gram10_checked

def box10459_15_gram4 : Tree 12 := .split 3 0xa05454a7a974 3 4 (77154862349150) box10459_15_gram5 box10459_15_gram8
private theorem box10459_15_gram4_checked : box10459_15_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_15_gram4_run box10459_15_gram4_left_eq box10459_15_gram4_right_eq box10459_15_gram5_checked box10459_15_gram8_checked

private def box10459_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram3_right.bind (run row10459Orientation.signs 16 0xb795b29595a7a974749595a7a97451977495a05470545340514095a75497a974))).map Grid.toRows)
private def box10459_15_gram13_run0 : Option (Grid 12) := box10459_15_gram13_run0Rows.map Grid.ofRows
private theorem box10459_15_gram13_run0_eq : (box10459_15_gram3_right.bind (run row10459Orientation.signs 16 0xb795b29595a7a974749595a7a97451977495a05470545340514095a75497a974)) = box10459_15_gram13_run0 := by decide +kernel

private theorem box10459_15_gram13_run : box10459_15_gram3_right.bind (run row10459Orientation.signs 16 0xb795b29595a7a974749595a7a97451977495a05470545340514095a75497a974) = box10459_15_gram13_run0 :=
  box10459_15_gram13_run0_eq

private def box10459_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram13_run0 0 0 3 4 (77154862349150) false).map Grid.toRows)
private def box10459_15_gram13_left : Option (Grid 12) := box10459_15_gram13_leftRows.map Grid.ofRows
private theorem box10459_15_gram13_left_eq : splitChild? row10459Orientation.signs box10459_15_gram13_run0 0 0 3 4 (77154862349150) false = box10459_15_gram13_left := by decide +kernel

private def box10459_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram13_run0 0 0 3 4 (77154862349150) true).map Grid.toRows)
private def box10459_15_gram13_right : Option (Grid 12) := box10459_15_gram13_rightRows.map Grid.ofRows
private theorem box10459_15_gram13_right_eq : splitChild? row10459Orientation.signs box10459_15_gram13_run0 0 0 3 4 (77154862349150) true = box10459_15_gram13_right := by decide +kernel

private def box10459_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram13_left.bind (run row10459Orientation.signs 27 0xa350a0b850b8b0a8a3975397a074507493547083874380437043b0524380a8408540b0755374a0745074708340838743804370434031))).map Grid.toRows)
private def box10459_15_gram14_run0 : Option (Grid 12) := box10459_15_gram14_run0Rows.map Grid.ofRows
private theorem box10459_15_gram14_run0_eq : (box10459_15_gram13_left.bind (run row10459Orientation.signs 27 0xa350a0b850b8b0a8a3975397a074507493547083874380437043b0524380a8408540b0755374a0745074708340838743804370434031)) = box10459_15_gram14_run0 := by decide +kernel

private theorem box10459_15_gram14_run : box10459_15_gram13_left.bind (run row10459Orientation.signs 27 0xa350a0b850b8b0a8a3975397a074507493547083874380437043b0524380a8408540b0755374a0745074708340838743804370434031) = box10459_15_gram14_run0 :=
  box10459_15_gram14_run0_eq

def box10459_15_gram14 : Tree 12 := .close 27 0xa350a0b850b8b0a8a3975397a074507493547083874380437043b0524380a8408540b0755374a0745074708340838743804370434031
private theorem box10459_15_gram14_checked : box10459_15_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_15_gram14_run (by decide +kernel)

private def box10459_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram13_right.bind (run row10459Orientation.signs 21 0x427132402130427132402130427132404251b3a8a840874053745174a07442a37143a043804370434031))).map Grid.toRows)
private def box10459_15_gram15_run0 : Option (Grid 12) := box10459_15_gram15_run0Rows.map Grid.ofRows
private theorem box10459_15_gram15_run0_eq : (box10459_15_gram13_right.bind (run row10459Orientation.signs 21 0x427132402130427132402130427132404251b3a8a840874053745174a07442a37143a043804370434031)) = box10459_15_gram15_run0 := by decide +kernel

private theorem box10459_15_gram15_run : box10459_15_gram13_right.bind (run row10459Orientation.signs 21 0x427132402130427132402130427132404251b3a8a840874053745174a07442a37143a043804370434031) = box10459_15_gram15_run0 :=
  box10459_15_gram15_run0_eq

private def box10459_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram15_run0 0 0 3 4 (89080884632041) false).map Grid.toRows)
private def box10459_15_gram15_left : Option (Grid 12) := box10459_15_gram15_leftRows.map Grid.ofRows
private theorem box10459_15_gram15_left_eq : splitChild? row10459Orientation.signs box10459_15_gram15_run0 0 0 3 4 (89080884632041) false = box10459_15_gram15_left := by decide +kernel

private def box10459_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_15_gram15_run0 0 0 3 4 (89080884632041) true).map Grid.toRows)
private def box10459_15_gram15_right : Option (Grid 12) := box10459_15_gram15_rightRows.map Grid.ofRows
private theorem box10459_15_gram15_right_eq : splitChild? row10459Orientation.signs box10459_15_gram15_run0 0 0 3 4 (89080884632041) true = box10459_15_gram15_right := by decide +kernel

private def box10459_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram15_left.bind (run row10459Orientation.signs 13 0x54b0b480b0a8b052a840b09590a4a0745074a043804370434031))).map Grid.toRows)
private def box10459_15_gram16_run0 : Option (Grid 12) := box10459_15_gram16_run0Rows.map Grid.ofRows
private theorem box10459_15_gram16_run0_eq : (box10459_15_gram15_left.bind (run row10459Orientation.signs 13 0x54b0b480b0a8b052a840b09590a4a0745074a043804370434031)) = box10459_15_gram16_run0 := by decide +kernel

private theorem box10459_15_gram16_run : box10459_15_gram15_left.bind (run row10459Orientation.signs 13 0x54b0b480b0a8b052a840b09590a4a0745074a043804370434031) = box10459_15_gram16_run0 :=
  box10459_15_gram16_run0_eq

def box10459_15_gram16 : Tree 12 := .close 13 0x54b0b480b0a8b052a840b09590a4a0745074a043804370434031
private theorem box10459_15_gram16_checked : box10459_15_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box10459_15_gram16_run (by decide +kernel)

private def box10459_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram15_right.bind (run row10459Orientation.signs 32 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5a2435043b052b27182714231a8408540324021305397b09590a45174a074507493548254b18371834273874385438143a0438043704353414231403132402130))).map Grid.toRows)
private def box10459_15_gram17_run0 : Option (Grid 12) := box10459_15_gram17_run0Rows.map Grid.ofRows
private theorem box10459_15_gram17_run0_eq : (box10459_15_gram15_right.bind (run row10459Orientation.signs 32 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5a2435043b052b27182714231a8408540324021305397b09590a45174a074507493548254b18371834273874385438143a0438043704353414231403132402130)) = box10459_15_gram17_run0 := by decide +kernel

private def box10459_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram17_run0.bind (run row10459Orientation.signs 28 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5))).map Grid.toRows)
private def box10459_15_gram17_run32 : Option (Grid 12) := box10459_15_gram17_run32Rows.map Grid.ofRows
private theorem box10459_15_gram17_run32_eq : (box10459_15_gram17_run0.bind (run row10459Orientation.signs 28 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5)) = box10459_15_gram17_run32 := by decide +kernel

private theorem box10459_15_gram17_run : box10459_15_gram15_right.bind (run row10459Orientation.signs 60 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5a2435043b052b27182714231a8408540324021305397b09590a45174a074507493548254b18371834273874385438143a0438043704353414231403132402130) = box10459_15_gram17_run32 :=
  run_from_eq row10459Orientation.signs 32 28 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5a2435043b052b27182714231a8408540324021305397b09590a45174a074507493548254b18371834273874385438143a0438043704353414231403132402130 box10459_15_gram17_run0_eq (box10459_15_gram17_run32_eq)

def box10459_15_gram17 : Tree 12 := .close 60 0xb2544283b271b7514231b721b480b740b24021304210321082b521b5b184b152b0524231b480b45085402130b4a8b2a8b0a8b287218782b5a2435043b052b27182714231a8408540324021305397b09590a45174a074507493548254b18371834273874385438143a0438043704353414231403132402130
private theorem box10459_15_gram17_checked : box10459_15_gram17.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box10459_15_gram17_run (by decide +kernel)

def box10459_15_gram15 : Tree 12 := .split 21 0x427132402130427132402130427132404251b3a8a840874053745174a07442a37143a043804370434031 3 4 (89080884632041) box10459_15_gram16 box10459_15_gram17
private theorem box10459_15_gram15_checked : box10459_15_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box10459_15_gram15_run box10459_15_gram15_left_eq box10459_15_gram15_right_eq box10459_15_gram16_checked box10459_15_gram17_checked

def box10459_15_gram13 : Tree 12 := .split 16 0xb795b29595a7a974749595a7a97451977495a05470545340514095a75497a974 3 4 (77154862349150) box10459_15_gram14 box10459_15_gram15
private theorem box10459_15_gram13_checked : box10459_15_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_15_gram13_run box10459_15_gram13_left_eq box10459_15_gram13_right_eq box10459_15_gram14_checked box10459_15_gram15_checked

def box10459_15_gram3 : Tree 12 := .split 2 0x43804031 4 7 (-84414475039807) box10459_15_gram4 box10459_15_gram13
private theorem box10459_15_gram3_checked : box10459_15_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_15_gram3_run box10459_15_gram3_left_eq box10459_15_gram3_right_eq box10459_15_gram4_checked box10459_15_gram13_checked

private def box10459_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram2_right.bind (run row10459Orientation.signs 32 0x428082bab2a882b5b2a3a24382434231a8408540324021305497a043804350437432823142314031324021304310539793a48143a0428241423140313240213043104210403132404310421042a340314310))).map Grid.toRows)
private def box10459_15_gram18_run0 : Option (Grid 12) := box10459_15_gram18_run0Rows.map Grid.ofRows
private theorem box10459_15_gram18_run0_eq : (box10459_15_gram2_right.bind (run row10459Orientation.signs 32 0x428082bab2a882b5b2a3a24382434231a8408540324021305497a043804350437432823142314031324021304310539793a48143a0428241423140313240213043104210403132404310421042a340314310)) = box10459_15_gram18_run0 := by decide +kernel

private def box10459_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_15_gram18_run0.bind (run row10459Orientation.signs 9 0x428082bab2a882b5b2a3a24382434231a840))).map Grid.toRows)
private def box10459_15_gram18_run32 : Option (Grid 12) := box10459_15_gram18_run32Rows.map Grid.ofRows
private theorem box10459_15_gram18_run32_eq : (box10459_15_gram18_run0.bind (run row10459Orientation.signs 9 0x428082bab2a882b5b2a3a24382434231a840)) = box10459_15_gram18_run32 := by decide +kernel

private theorem box10459_15_gram18_run : box10459_15_gram2_right.bind (run row10459Orientation.signs 41 0x428082bab2a882b5b2a3a24382434231a8408540324021305497a043804350437432823142314031324021304310539793a48143a0428241423140313240213043104210403132404310421042a340314310) = box10459_15_gram18_run32 :=
  run_from_eq row10459Orientation.signs 32 9 0x428082bab2a882b5b2a3a24382434231a8408540324021305497a043804350437432823142314031324021304310539793a48143a0428241423140313240213043104210403132404310421042a340314310 box10459_15_gram18_run0_eq (box10459_15_gram18_run32_eq)

def box10459_15_gram18 : Tree 12 := .close 41 0x428082bab2a882b5b2a3a24382434231a8408540324021305497a043804350437432823142314031324021304310539793a48143a0428241423140313240213043104210403132404310421042a340314310
private theorem box10459_15_gram18_checked : box10459_15_gram18.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_15_gram18_run (by decide +kernel)

def box10459_15_gram2 : Tree 12 := .split 13 0x4031438043104031438043104031438043104031438040314380 3 4 (101006906914933) box10459_15_gram3 box10459_15_gram18
private theorem box10459_15_gram2_checked : box10459_15_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_15_gram2_run box10459_15_gram2_left_eq box10459_15_gram2_right_eq box10459_15_gram3_checked box10459_15_gram18_checked

def box10459_15_gram0 : Tree 12 := .split 3 0x2130a0833270 4 7 (-121688028904289) box10459_15_gram1 box10459_15_gram2
private theorem box10459_15_gram0_checked : box10459_15_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_15_start = true :=
  Tree.checkToFrom_split_eq box10459_15_gram0_run box10459_15_gram0_left_eq box10459_15_gram0_right_eq box10459_15_gram1_checked box10459_15_gram2_checked

def box10459_15 : CoherenceTree 12 := .box box10459_15_gram0

theorem box10459_15_checked : box10459_15.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10459_15_gram0)
    box10459_15_start_eq box10459_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
