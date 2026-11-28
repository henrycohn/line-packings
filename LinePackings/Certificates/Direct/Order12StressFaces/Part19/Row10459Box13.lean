module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10459_13_start : Option (Grid 12) := box10459_13_startRows.map Grid.ofRows
private theorem box10459_13_start_eq : (some (angleStart row10459Pattern row10459Cuts (208590549928640, 208959985835573))) = box10459_13_start := by decide +kernel

private def box10459_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270))).map Grid.toRows)
private def box10459_13_gram0_run0 : Option (Grid 12) := box10459_13_gram0_run0Rows.map Grid.ofRows
private theorem box10459_13_gram0_run0_eq : (box10459_13_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270)) = box10459_13_gram0_run0 := by decide +kernel

private theorem box10459_13_gram0_run : box10459_13_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270) = box10459_13_gram0_run0 :=
  box10459_13_gram0_run0_eq

private def box10459_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram0_run0 0 0 4 7 (-120454668336723) false).map Grid.toRows)
private def box10459_13_gram0_left : Option (Grid 12) := box10459_13_gram0_leftRows.map Grid.ofRows
private theorem box10459_13_gram0_left_eq : splitChild? row10459Orientation.signs box10459_13_gram0_run0 0 0 4 7 (-120454668336723) false = box10459_13_gram0_left := by decide +kernel

private def box10459_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram0_run0 0 0 4 7 (-120454668336723) true).map Grid.toRows)
private def box10459_13_gram0_right : Option (Grid 12) := box10459_13_gram0_rightRows.map Grid.ofRows
private theorem box10459_13_gram0_right_eq : splitChild? row10459Orientation.signs box10459_13_gram0_run0 0 0 4 7 (-120454668336723) true = box10459_13_gram0_right := by decide +kernel

private def box10459_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_13_gram1_run0 : Option (Grid 12) := box10459_13_gram1_run0Rows.map Grid.ofRows
private theorem box10459_13_gram1_run0_eq : (box10459_13_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_13_gram1_run0 := by decide +kernel

private theorem box10459_13_gram1_run : box10459_13_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_13_gram1_run0 :=
  box10459_13_gram1_run0_eq

def box10459_13_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_13_gram1_checked : box10459_13_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_13_gram1_run (by decide +kernel)

private def box10459_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram0_right.bind (run row10459Orientation.signs 2 0x40314380))).map Grid.toRows)
private def box10459_13_gram2_run0 : Option (Grid 12) := box10459_13_gram2_run0Rows.map Grid.ofRows
private theorem box10459_13_gram2_run0_eq : (box10459_13_gram0_right.bind (run row10459Orientation.signs 2 0x40314380)) = box10459_13_gram2_run0 := by decide +kernel

private theorem box10459_13_gram2_run : box10459_13_gram0_right.bind (run row10459Orientation.signs 2 0x40314380) = box10459_13_gram2_run0 :=
  box10459_13_gram2_run0_eq

private def box10459_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram2_run0 0 0 3 4 (99131398219975) false).map Grid.toRows)
private def box10459_13_gram2_left : Option (Grid 12) := box10459_13_gram2_leftRows.map Grid.ofRows
private theorem box10459_13_gram2_left_eq : splitChild? row10459Orientation.signs box10459_13_gram2_run0 0 0 3 4 (99131398219975) false = box10459_13_gram2_left := by decide +kernel

private def box10459_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram2_run0 0 0 3 4 (99131398219975) true).map Grid.toRows)
private def box10459_13_gram2_right : Option (Grid 12) := box10459_13_gram2_rightRows.map Grid.ofRows
private theorem box10459_13_gram2_right_eq : splitChild? row10459Orientation.signs box10459_13_gram2_run0 0 0 3 4 (99131398219975) true = box10459_13_gram2_right := by decide +kernel

private def box10459_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram2_left.bind (run row10459Orientation.signs 7 0x4380403143804031438040314380))).map Grid.toRows)
private def box10459_13_gram3_run0 : Option (Grid 12) := box10459_13_gram3_run0Rows.map Grid.ofRows
private theorem box10459_13_gram3_run0_eq : (box10459_13_gram2_left.bind (run row10459Orientation.signs 7 0x4380403143804031438040314380)) = box10459_13_gram3_run0 := by decide +kernel

private theorem box10459_13_gram3_run : box10459_13_gram2_left.bind (run row10459Orientation.signs 7 0x4380403143804031438040314380) = box10459_13_gram3_run0 :=
  box10459_13_gram3_run0_eq

private def box10459_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram3_run0 0 0 4 7 (-83138848307995) false).map Grid.toRows)
private def box10459_13_gram3_left : Option (Grid 12) := box10459_13_gram3_leftRows.map Grid.ofRows
private theorem box10459_13_gram3_left_eq : splitChild? row10459Orientation.signs box10459_13_gram3_run0 0 0 4 7 (-83138848307995) false = box10459_13_gram3_left := by decide +kernel

private def box10459_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram3_run0 0 0 4 7 (-83138848307995) true).map Grid.toRows)
private def box10459_13_gram3_right : Option (Grid 12) := box10459_13_gram3_rightRows.map Grid.ofRows
private theorem box10459_13_gram3_right_eq : splitChild? row10459Orientation.signs box10459_13_gram3_run0 0 0 4 7 (-83138848307995) true = box10459_13_gram3_right := by decide +kernel

private def box10459_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram3_left.bind (run row10459Orientation.signs 7 0x21303270a054705454a770838743))).map Grid.toRows)
private def box10459_13_gram4_run0 : Option (Grid 12) := box10459_13_gram4_run0Rows.map Grid.ofRows
private theorem box10459_13_gram4_run0_eq : (box10459_13_gram3_left.bind (run row10459Orientation.signs 7 0x21303270a054705454a770838743)) = box10459_13_gram4_run0 := by decide +kernel

private theorem box10459_13_gram4_run : box10459_13_gram3_left.bind (run row10459Orientation.signs 7 0x21303270a054705454a770838743) = box10459_13_gram4_run0 :=
  box10459_13_gram4_run0_eq

private def box10459_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram4_run0 0 0 3 4 (75475717586077) false).map Grid.toRows)
private def box10459_13_gram4_left : Option (Grid 12) := box10459_13_gram4_leftRows.map Grid.ofRows
private theorem box10459_13_gram4_left_eq : splitChild? row10459Orientation.signs box10459_13_gram4_run0 0 0 3 4 (75475717586077) false = box10459_13_gram4_left := by decide +kernel

private def box10459_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram4_run0 0 0 3 4 (75475717586077) true).map Grid.toRows)
private def box10459_13_gram4_right : Option (Grid 12) := box10459_13_gram4_rightRows.map Grid.ofRows
private theorem box10459_13_gram4_right_eq : splitChild? row10459Orientation.signs box10459_13_gram4_run0 0 0 3 4 (75475717586077) true = box10459_13_gram4_right := by decide +kernel

private def box10459_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram4_left.bind (run row10459Orientation.signs 26 0x21303240421021304273b073a0438043823143803240b3a882544273814380434380a840854042105074708340838743a0438043))).map Grid.toRows)
private def box10459_13_gram5_run0 : Option (Grid 12) := box10459_13_gram5_run0Rows.map Grid.ofRows
private theorem box10459_13_gram5_run0_eq : (box10459_13_gram4_left.bind (run row10459Orientation.signs 26 0x21303240421021304273b073a0438043823143803240b3a882544273814380434380a840854042105074708340838743a0438043)) = box10459_13_gram5_run0 := by decide +kernel

private theorem box10459_13_gram5_run : box10459_13_gram4_left.bind (run row10459Orientation.signs 26 0x21303240421021304273b073a0438043823143803240b3a882544273814380434380a840854042105074708340838743a0438043) = box10459_13_gram5_run0 :=
  box10459_13_gram5_run0_eq

private def box10459_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram5_run0 0 0 4 7 (-101796758322359) false).map Grid.toRows)
private def box10459_13_gram5_left : Option (Grid 12) := box10459_13_gram5_leftRows.map Grid.ofRows
private theorem box10459_13_gram5_left_eq : splitChild? row10459Orientation.signs box10459_13_gram5_run0 0 0 4 7 (-101796758322359) false = box10459_13_gram5_left := by decide +kernel

private def box10459_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram5_run0 0 0 4 7 (-101796758322359) true).map Grid.toRows)
private def box10459_13_gram5_right : Option (Grid 12) := box10459_13_gram5_rightRows.map Grid.ofRows
private theorem box10459_13_gram5_right_eq : splitChild? row10459Orientation.signs box10459_13_gram5_run0 0 0 4 7 (-101796758322359) true = box10459_13_gram5_right := by decide +kernel

private def box10459_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram5_left.bind (run row10459Orientation.signs 32 0xb084b482b452b052504282414231438042802130321054a7b287218782b574a5b785b2a3803185408240324087307130b3a854a7a3745074a254708342738743814370434380a8404210))).map Grid.toRows)
private def box10459_13_gram6_run0 : Option (Grid 12) := box10459_13_gram6_run0Rows.map Grid.ofRows
private theorem box10459_13_gram6_run0_eq : (box10459_13_gram5_left.bind (run row10459Orientation.signs 32 0xb084b482b452b052504282414231438042802130321054a7b287218782b574a5b785b2a3803185408240324087307130b3a854a7a3745074a254708342738743814370434380a8404210)) = box10459_13_gram6_run0 := by decide +kernel

private def box10459_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram6_run0.bind (run row10459Orientation.signs 5 0xb084b482b452b0525042))).map Grid.toRows)
private def box10459_13_gram6_run32 : Option (Grid 12) := box10459_13_gram6_run32Rows.map Grid.ofRows
private theorem box10459_13_gram6_run32_eq : (box10459_13_gram6_run0.bind (run row10459Orientation.signs 5 0xb084b482b452b0525042)) = box10459_13_gram6_run32 := by decide +kernel

private theorem box10459_13_gram6_run : box10459_13_gram5_left.bind (run row10459Orientation.signs 37 0xb084b482b452b052504282414231438042802130321054a7b287218782b574a5b785b2a3803185408240324087307130b3a854a7a3745074a254708342738743814370434380a8404210) = box10459_13_gram6_run32 :=
  run_from_eq row10459Orientation.signs 32 5 0xb084b482b452b052504282414231438042802130321054a7b287218782b574a5b785b2a3803185408240324087307130b3a854a7a3745074a254708342738743814370434380a8404210 box10459_13_gram6_run0_eq (box10459_13_gram6_run32_eq)

def box10459_13_gram6 : Tree 12 := .close 37 0xb084b482b452b052504282414231438042802130321054a7b287218782b574a5b785b2a3803185408240324087307130b3a854a7a3745074a254708342738743814370434380a8404210
private theorem box10459_13_gram6_checked : box10459_13_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_13_gram6_run (by decide +kernel)

private def box10459_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram5_right.bind (run row10459Orientation.signs 17 0x54b0b480b0a85074b052b271a84054a7b7959574a0745074b1837083874371437043))).map Grid.toRows)
private def box10459_13_gram7_run0 : Option (Grid 12) := box10459_13_gram7_run0Rows.map Grid.ofRows
private theorem box10459_13_gram7_run0_eq : (box10459_13_gram5_right.bind (run row10459Orientation.signs 17 0x54b0b480b0a85074b052b271a84054a7b7959574a0745074b1837083874371437043)) = box10459_13_gram7_run0 := by decide +kernel

private theorem box10459_13_gram7_run : box10459_13_gram5_right.bind (run row10459Orientation.signs 17 0x54b0b480b0a85074b052b271a84054a7b7959574a0745074b1837083874371437043) = box10459_13_gram7_run0 :=
  box10459_13_gram7_run0_eq

def box10459_13_gram7 : Tree 12 := .close 17 0x54b0b480b0a85074b052b271a84054a7b7959574a0745074b1837083874371437043
private theorem box10459_13_gram7_checked : box10459_13_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_13_gram7_run (by decide +kernel)

def box10459_13_gram5 : Tree 12 := .split 26 0x21303240421021304273b073a0438043823143803240b3a882544273814380434380a840854042105074708340838743a0438043 4 7 (-101796758322359) box10459_13_gram6 box10459_13_gram7
private theorem box10459_13_gram5_checked : box10459_13_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_13_gram5_run box10459_13_gram5_left_eq box10459_13_gram5_right_eq box10459_13_gram6_checked box10459_13_gram7_checked

private def box10459_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram4_right.bind (run row10459Orientation.signs 16 0x324082314231213032404231823021303240421042738143a043804370434031))).map Grid.toRows)
private def box10459_13_gram8_run0 : Option (Grid 12) := box10459_13_gram8_run0Rows.map Grid.ofRows
private theorem box10459_13_gram8_run0_eq : (box10459_13_gram4_right.bind (run row10459Orientation.signs 16 0x324082314231213032404231823021303240421042738143a043804370434031)) = box10459_13_gram8_run0 := by decide +kernel

private theorem box10459_13_gram8_run : box10459_13_gram4_right.bind (run row10459Orientation.signs 16 0x324082314231213032404231823021303240421042738143a043804370434031) = box10459_13_gram8_run0 :=
  box10459_13_gram8_run0_eq

private def box10459_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram8_run0 0 0 4 7 (-101796758322359) false).map Grid.toRows)
private def box10459_13_gram8_left : Option (Grid 12) := box10459_13_gram8_leftRows.map Grid.ofRows
private theorem box10459_13_gram8_left_eq : splitChild? row10459Orientation.signs box10459_13_gram8_run0 0 0 4 7 (-101796758322359) false = box10459_13_gram8_left := by decide +kernel

private def box10459_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram8_run0 0 0 4 7 (-101796758322359) true).map Grid.toRows)
private def box10459_13_gram8_right : Option (Grid 12) := box10459_13_gram8_rightRows.map Grid.ofRows
private theorem box10459_13_gram8_right_eq : splitChild? row10459Orientation.signs box10459_13_gram8_run0 0 0 4 7 (-101796758322359) true = box10459_13_gram8_right := by decide +kernel

private def box10459_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram8_left.bind (run row10459Orientation.signs 30 0xb054b482b4528241423142802130b2a8218782b5b2a3807387327032a8408540824032407230713054a7a2745074a254427387437043703242312130))).map Grid.toRows)
private def box10459_13_gram9_run0 : Option (Grid 12) := box10459_13_gram9_run0Rows.map Grid.ofRows
private theorem box10459_13_gram9_run0_eq : (box10459_13_gram8_left.bind (run row10459Orientation.signs 30 0xb054b482b4528241423142802130b2a8218782b5b2a3807387327032a8408540824032407230713054a7a2745074a254427387437043703242312130)) = box10459_13_gram9_run0 := by decide +kernel

private theorem box10459_13_gram9_run : box10459_13_gram8_left.bind (run row10459Orientation.signs 30 0xb054b482b4528241423142802130b2a8218782b5b2a3807387327032a8408540824032407230713054a7a2745074a254427387437043703242312130) = box10459_13_gram9_run0 :=
  box10459_13_gram9_run0_eq

def box10459_13_gram9 : Tree 12 := .close 30 0xb054b482b4528241423142802130b2a8218782b5b2a3807387327032a8408540824032407230713054a7a2745074a254427387437043703242312130
private theorem box10459_13_gram9_checked : box10459_13_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_13_gram9_run (by decide +kernel)

private def box10459_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram8_right.bind (run row10459Orientation.signs 17 0x82b5b2a882b5a254b2a3a8408540b3a854a7a0745074a25470324231a84082402130))).map Grid.toRows)
private def box10459_13_gram10_run0 : Option (Grid 12) := box10459_13_gram10_run0Rows.map Grid.ofRows
private theorem box10459_13_gram10_run0_eq : (box10459_13_gram8_right.bind (run row10459Orientation.signs 17 0x82b5b2a882b5a254b2a3a8408540b3a854a7a0745074a25470324231a84082402130)) = box10459_13_gram10_run0 := by decide +kernel

private theorem box10459_13_gram10_run : box10459_13_gram8_right.bind (run row10459Orientation.signs 17 0x82b5b2a882b5a254b2a3a8408540b3a854a7a0745074a25470324231a84082402130) = box10459_13_gram10_run0 :=
  box10459_13_gram10_run0_eq

private def box10459_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram10_run0 0 0 3 4 (87303557903026) false).map Grid.toRows)
private def box10459_13_gram10_left : Option (Grid 12) := box10459_13_gram10_leftRows.map Grid.ofRows
private theorem box10459_13_gram10_left_eq : splitChild? row10459Orientation.signs box10459_13_gram10_run0 0 0 3 4 (87303557903026) false = box10459_13_gram10_left := by decide +kernel

private def box10459_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram10_run0 0 0 3 4 (87303557903026) true).map Grid.toRows)
private def box10459_13_gram10_right : Option (Grid 12) := box10459_13_gram10_rightRows.map Grid.ofRows
private theorem box10459_13_gram10_right_eq : splitChild? row10459Orientation.signs box10459_13_gram10_run0 0 0 3 4 (87303557903026) true = box10459_13_gram10_right := by decide +kernel

private def box10459_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram10_left.bind (run row10459Orientation.signs 23 0x40b8b452b05250424280824082b5b2a342a34231a280a84085402130b3a8a374a0745074a0438043704340313240))).map Grid.toRows)
private def box10459_13_gram11_run0 : Option (Grid 12) := box10459_13_gram11_run0Rows.map Grid.ofRows
private theorem box10459_13_gram11_run0_eq : (box10459_13_gram10_left.bind (run row10459Orientation.signs 23 0x40b8b452b05250424280824082b5b2a342a34231a280a84085402130b3a8a374a0745074a0438043704340313240)) = box10459_13_gram11_run0 := by decide +kernel

private theorem box10459_13_gram11_run : box10459_13_gram10_left.bind (run row10459Orientation.signs 23 0x40b8b452b05250424280824082b5b2a342a34231a280a84085402130b3a8a374a0745074a0438043704340313240) = box10459_13_gram11_run0 :=
  box10459_13_gram11_run0_eq

def box10459_13_gram11 : Tree 12 := .close 23 0x40b8b452b05250424280824082b5b2a342a34231a280a84085402130b3a8a374a0745074a0438043704340313240
private theorem box10459_13_gram11_checked : box10459_13_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_13_gram11_run (by decide +kernel)

private def box10459_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram10_right.bind (run row10459Orientation.signs 17 0xb084b452b052504242314280824021303210b2a82184a25442738143804342314031))).map Grid.toRows)
private def box10459_13_gram12_run0 : Option (Grid 12) := box10459_13_gram12_run0Rows.map Grid.ofRows
private theorem box10459_13_gram12_run0_eq : (box10459_13_gram10_right.bind (run row10459Orientation.signs 17 0xb084b452b052504242314280824021303210b2a82184a25442738143804342314031)) = box10459_13_gram12_run0 := by decide +kernel

private theorem box10459_13_gram12_run : box10459_13_gram10_right.bind (run row10459Orientation.signs 17 0xb084b452b052504242314280824021303210b2a82184a25442738143804342314031) = box10459_13_gram12_run0 :=
  box10459_13_gram12_run0_eq

def box10459_13_gram12 : Tree 12 := .close 17 0xb084b452b052504242314280824021303210b2a82184a25442738143804342314031
private theorem box10459_13_gram12_checked : box10459_13_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_13_gram12_run (by decide +kernel)

def box10459_13_gram10 : Tree 12 := .split 17 0x82b5b2a882b5a254b2a3a8408540b3a854a7a0745074a25470324231a84082402130 3 4 (87303557903026) box10459_13_gram11 box10459_13_gram12
private theorem box10459_13_gram10_checked : box10459_13_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_13_gram10_run box10459_13_gram10_left_eq box10459_13_gram10_right_eq box10459_13_gram11_checked box10459_13_gram12_checked

def box10459_13_gram8 : Tree 12 := .split 16 0x324082314231213032404231823021303240421042738143a043804370434031 4 7 (-101796758322359) box10459_13_gram9 box10459_13_gram10
private theorem box10459_13_gram8_checked : box10459_13_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_13_gram8_run box10459_13_gram8_left_eq box10459_13_gram8_right_eq box10459_13_gram9_checked box10459_13_gram10_checked

def box10459_13_gram4 : Tree 12 := .split 7 0x21303270a054705454a770838743 3 4 (75475717586077) box10459_13_gram5 box10459_13_gram8
private theorem box10459_13_gram4_checked : box10459_13_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_13_gram4_run box10459_13_gram4_left_eq box10459_13_gram4_right_eq box10459_13_gram5_checked box10459_13_gram8_checked

private def box10459_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram3_right.bind (run row10459Orientation.signs 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a9747495a054534054974297))).map Grid.toRows)
private def box10459_13_gram13_run0 : Option (Grid 12) := box10459_13_gram13_run0Rows.map Grid.ofRows
private theorem box10459_13_gram13_run0_eq : (box10459_13_gram3_right.bind (run row10459Orientation.signs 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a9747495a054534054974297)) = box10459_13_gram13_run0 := by decide +kernel

private theorem box10459_13_gram13_run : box10459_13_gram3_right.bind (run row10459Orientation.signs 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a9747495a054534054974297) = box10459_13_gram13_run0 :=
  box10459_13_gram13_run0_eq

private def box10459_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram13_run0 0 0 3 4 (75475717586077) false).map Grid.toRows)
private def box10459_13_gram13_left : Option (Grid 12) := box10459_13_gram13_leftRows.map Grid.ofRows
private theorem box10459_13_gram13_left_eq : splitChild? row10459Orientation.signs box10459_13_gram13_run0 0 0 3 4 (75475717586077) false = box10459_13_gram13_left := by decide +kernel

private def box10459_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram13_run0 0 0 3 4 (75475717586077) true).map Grid.toRows)
private def box10459_13_gram13_right : Option (Grid 12) := box10459_13_gram13_rightRows.map Grid.ofRows
private theorem box10459_13_gram13_right_eq : splitChild? row10459Orientation.signs box10459_13_gram13_run0 0 0 3 4 (75475717586077) true = box10459_13_gram13_right := by decide +kernel

private def box10459_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram13_left.bind (run row10459Orientation.signs 22 0xa340a0b8b0a8a397a07493547043b0524380a8405397b0755374a07450749354708340838743804370434031))).map Grid.toRows)
private def box10459_13_gram14_run0 : Option (Grid 12) := box10459_13_gram14_run0Rows.map Grid.ofRows
private theorem box10459_13_gram14_run0_eq : (box10459_13_gram13_left.bind (run row10459Orientation.signs 22 0xa340a0b8b0a8a397a07493547043b0524380a8405397b0755374a07450749354708340838743804370434031)) = box10459_13_gram14_run0 := by decide +kernel

private theorem box10459_13_gram14_run : box10459_13_gram13_left.bind (run row10459Orientation.signs 22 0xa340a0b8b0a8a397a07493547043b0524380a8405397b0755374a07450749354708340838743804370434031) = box10459_13_gram14_run0 :=
  box10459_13_gram14_run0_eq

def box10459_13_gram14 : Tree 12 := .close 22 0xa340a0b8b0a8a397a07493547043b0524380a8405397b0755374a07450749354708340838743804370434031
private theorem box10459_13_gram14_checked : box10459_13_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_13_gram14_run (by decide +kernel)

private def box10459_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram13_right.bind (run row10459Orientation.signs 32 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a35043423132402130a39753979354423132402130427132402130b4a8b0a8718387434271a840874032405397b09590a45374a0745074935442a381437143a043804370434031))).map Grid.toRows)
private def box10459_13_gram15_run0 : Option (Grid 12) := box10459_13_gram15_run0Rows.map Grid.ofRows
private theorem box10459_13_gram15_run0_eq : (box10459_13_gram13_right.bind (run row10459Orientation.signs 32 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a35043423132402130a39753979354423132402130427132402130b4a8b0a8718387434271a840874032405397b09590a45374a0745074935442a381437143a043804370434031)) = box10459_13_gram15_run0 := by decide +kernel

private def box10459_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram15_run0.bind (run row10459Orientation.signs 32 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a3504342313240))).map Grid.toRows)
private def box10459_13_gram15_run32 : Option (Grid 12) := box10459_13_gram15_run32Rows.map Grid.ofRows
private theorem box10459_13_gram15_run32_eq : (box10459_13_gram15_run0.bind (run row10459Orientation.signs 32 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a3504342313240)) = box10459_13_gram15_run32 := by decide +kernel

private def box10459_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram15_run32.bind (run row10459Orientation.signs 22 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397))).map Grid.toRows)
private def box10459_13_gram15_run64 : Option (Grid 12) := box10459_13_gram15_run64Rows.map Grid.ofRows
private theorem box10459_13_gram15_run64_eq : (box10459_13_gram15_run32.bind (run row10459Orientation.signs 22 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397)) = box10459_13_gram15_run64 := by decide +kernel

private theorem box10459_13_gram15_run : box10459_13_gram13_right.bind (run row10459Orientation.signs 86 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a35043423132402130a39753979354423132402130427132402130b4a8b0a8718387434271a840874032405397b09590a45374a0745074935442a381437143a043804370434031) = box10459_13_gram15_run64 :=
  run_from_eq row10459Orientation.signs 32 54 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a35043423132402130a39753979354423132402130427132402130b4a8b0a8718387434271a840874032405397b09590a45374a0745074935442a381437143a043804370434031 box10459_13_gram15_run0_eq (run_from_eq row10459Orientation.signs 32 22 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a3504342313240 box10459_13_gram15_run32_eq (box10459_13_gram15_run64_eq))

private def box10459_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram15_run64 0 0 3 4 (87303557903026) false).map Grid.toRows)
private def box10459_13_gram15_left : Option (Grid 12) := box10459_13_gram15_leftRows.map Grid.ofRows
private theorem box10459_13_gram15_left_eq : splitChild? row10459Orientation.signs box10459_13_gram15_run64 0 0 3 4 (87303557903026) false = box10459_13_gram15_left := by decide +kernel

private def box10459_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_13_gram15_run64 0 0 3 4 (87303557903026) true).map Grid.toRows)
private def box10459_13_gram15_right : Option (Grid 12) := box10459_13_gram15_rightRows.map Grid.ofRows
private theorem box10459_13_gram15_right_eq : splitChild? row10459Orientation.signs box10459_13_gram15_run64 0 0 3 4 (87303557903026) true = box10459_13_gram15_right := by decide +kernel

private def box10459_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram15_left.bind (run row10459Orientation.signs 23 0x431040b8b052b271b4502130b0a8b184a0745074718387438143a043804370435043b052b2714031b4a032402130))).map Grid.toRows)
private def box10459_13_gram16_run0 : Option (Grid 12) := box10459_13_gram16_run0Rows.map Grid.ofRows
private theorem box10459_13_gram16_run0_eq : (box10459_13_gram15_left.bind (run row10459Orientation.signs 23 0x431040b8b052b271b4502130b0a8b184a0745074718387438143a043804370435043b052b2714031b4a032402130)) = box10459_13_gram16_run0 := by decide +kernel

private theorem box10459_13_gram16_run : box10459_13_gram15_left.bind (run row10459Orientation.signs 23 0x431040b8b052b271b4502130b0a8b184a0745074718387438143a043804370435043b052b2714031b4a032402130) = box10459_13_gram16_run0 :=
  box10459_13_gram16_run0_eq

def box10459_13_gram16 : Tree 12 := .close 23 0x431040b8b052b271b4502130b0a8b184a0745074718387438143a043804370435043b052b2714031b4a032402130
private theorem box10459_13_gram16_checked : box10459_13_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box10459_13_gram16_run (by decide +kernel)

private def box10459_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram15_right.bind (run row10459Orientation.signs 24 0xb480b45080baa0b8b0a85043b052b271a84021305397b184a07450749354718387438143a043804370434031b4a03240))).map Grid.toRows)
private def box10459_13_gram17_run0 : Option (Grid 12) := box10459_13_gram17_run0Rows.map Grid.ofRows
private theorem box10459_13_gram17_run0_eq : (box10459_13_gram15_right.bind (run row10459Orientation.signs 24 0xb480b45080baa0b8b0a85043b052b271a84021305397b184a07450749354718387438143a043804370434031b4a03240)) = box10459_13_gram17_run0 := by decide +kernel

private theorem box10459_13_gram17_run : box10459_13_gram15_right.bind (run row10459Orientation.signs 24 0xb480b45080baa0b8b0a85043b052b271a84021305397b184a07450749354718387438143a043804370434031b4a03240) = box10459_13_gram17_run0 :=
  box10459_13_gram17_run0_eq

def box10459_13_gram17 : Tree 12 := .close 24 0xb480b45080baa0b8b0a85043b052b271a84021305397b184a07450749354718387438143a043804370434031b4a03240
private theorem box10459_13_gram17_checked : box10459_13_gram17.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box10459_13_gram17_run (by decide +kernel)

def box10459_13_gram15 : Tree 12 := .split 86 0xb052b271423132402130b1844231b4a032402130b052b271423132402130b18450434231b4a0324021305397935442a3b052b271423132402130a3975397b184935442a350434231b4a032402130a3975397935442a3b052423132402130a3975397935442a35043423132402130a39753979354423132402130427132402130b4a8b0a8718387434271a840874032405397b09590a45374a0745074935442a381437143a043804370434031 3 4 (87303557903026) box10459_13_gram16 box10459_13_gram17
private theorem box10459_13_gram15_checked : box10459_13_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box10459_13_gram15_run box10459_13_gram15_left_eq box10459_13_gram15_right_eq box10459_13_gram16_checked box10459_13_gram17_checked

def box10459_13_gram13 : Tree 12 := .split 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a9747495a054534054974297 3 4 (75475717586077) box10459_13_gram14 box10459_13_gram15
private theorem box10459_13_gram13_checked : box10459_13_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_13_gram13_run box10459_13_gram13_left_eq box10459_13_gram13_right_eq box10459_13_gram14_checked box10459_13_gram15_checked

def box10459_13_gram3 : Tree 12 := .split 7 0x4380403143804031438040314380 4 7 (-83138848307995) box10459_13_gram4 box10459_13_gram13
private theorem box10459_13_gram3_checked : box10459_13_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_13_gram3_run box10459_13_gram3_left_eq box10459_13_gram3_right_eq box10459_13_gram4_checked box10459_13_gram13_checked

private def box10459_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram2_right.bind (run row10459Orientation.signs 32 0x4280824082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a481438043423140313240431042104031431042a340314310))).map Grid.toRows)
private def box10459_13_gram18_run0 : Option (Grid 12) := box10459_13_gram18_run0Rows.map Grid.ofRows
private theorem box10459_13_gram18_run0_eq : (box10459_13_gram2_right.bind (run row10459Orientation.signs 32 0x4280824082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a481438043423140313240431042104031431042a340314310)) = box10459_13_gram18_run0 := by decide +kernel

private def box10459_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_13_gram18_run0.bind (run row10459Orientation.signs 9 0x4280824082bab2a882b5b2a3a2434231a840))).map Grid.toRows)
private def box10459_13_gram18_run32 : Option (Grid 12) := box10459_13_gram18_run32Rows.map Grid.ofRows
private theorem box10459_13_gram18_run32_eq : (box10459_13_gram18_run0.bind (run row10459Orientation.signs 9 0x4280824082bab2a882b5b2a3a2434231a840)) = box10459_13_gram18_run32 := by decide +kernel

private theorem box10459_13_gram18_run : box10459_13_gram2_right.bind (run row10459Orientation.signs 41 0x4280824082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a481438043423140313240431042104031431042a340314310) = box10459_13_gram18_run32 :=
  run_from_eq row10459Orientation.signs 32 9 0x4280824082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a481438043423140313240431042104031431042a340314310 box10459_13_gram18_run0_eq (box10459_13_gram18_run32_eq)

def box10459_13_gram18 : Tree 12 := .close 41 0x4280824082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a481438043423140313240431042104031431042a340314310
private theorem box10459_13_gram18_checked : box10459_13_gram18.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_13_gram18_run (by decide +kernel)

def box10459_13_gram2 : Tree 12 := .split 2 0x40314380 3 4 (99131398219975) box10459_13_gram3 box10459_13_gram18
private theorem box10459_13_gram2_checked : box10459_13_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_13_gram2_run box10459_13_gram2_left_eq box10459_13_gram2_right_eq box10459_13_gram3_checked box10459_13_gram18_checked

def box10459_13_gram0 : Tree 12 := .split 4 0x2130b3a8a0833270 4 7 (-120454668336723) box10459_13_gram1 box10459_13_gram2
private theorem box10459_13_gram0_checked : box10459_13_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_13_start = true :=
  Tree.checkToFrom_split_eq box10459_13_gram0_run box10459_13_gram0_left_eq box10459_13_gram0_right_eq box10459_13_gram1_checked box10459_13_gram2_checked

def box10459_13 : CoherenceTree 12 := .box box10459_13_gram0

theorem box10459_13_checked : box10459_13.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10459_13_gram0)
    box10459_13_start_eq box10459_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
