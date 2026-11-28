module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12.Bounds

/-! # Gram checks for row 29675 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram2_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_12_gram34_run0 : Option (Grid 12) := box29675_12_gram34_run0Rows.map Grid.ofRows
private theorem box29675_12_gram34_run0_eq : (box29675_12_gram2_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_12_gram34_run0 := by decide +kernel

private theorem box29675_12_gram34_run : box29675_12_gram2_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_12_gram34_run0 :=
  box29675_12_gram34_run0_eq

private def box29675_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram34_run0 0 0 1 8 (-70292803086560) false).map Grid.toRows)
private def box29675_12_gram34_left : Option (Grid 12) := box29675_12_gram34_leftRows.map Grid.ofRows
private theorem box29675_12_gram34_left_eq : splitChild? row29675Orientation.signs box29675_12_gram34_run0 0 0 1 8 (-70292803086560) false = box29675_12_gram34_left := by decide +kernel

private def box29675_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram34_run0 0 0 1 8 (-70292803086560) true).map Grid.toRows)
private def box29675_12_gram34_right : Option (Grid 12) := box29675_12_gram34_rightRows.map Grid.ofRows
private theorem box29675_12_gram34_right_eq : splitChild? row29675Orientation.signs box29675_12_gram34_run0 0 0 1 8 (-70292803086560) true = box29675_12_gram34_right := by decide +kernel

private def box29675_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081))).map Grid.toRows)
private def box29675_12_gram35_run0 : Option (Grid 12) := box29675_12_gram35_run0Rows.map Grid.ofRows
private theorem box29675_12_gram35_run0_eq : (box29675_12_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081)) = box29675_12_gram35_run0 := by decide +kernel

private theorem box29675_12_gram35_run : box29675_12_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081) = box29675_12_gram35_run0 :=
  box29675_12_gram35_run0_eq

private def box29675_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram35_run0 0 0 0 8 (157658551680395) false).map Grid.toRows)
private def box29675_12_gram35_left : Option (Grid 12) := box29675_12_gram35_leftRows.map Grid.ofRows
private theorem box29675_12_gram35_left_eq : splitChild? row29675Orientation.signs box29675_12_gram35_run0 0 0 0 8 (157658551680395) false = box29675_12_gram35_left := by decide +kernel

private def box29675_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram35_run0 0 0 0 8 (157658551680395) true).map Grid.toRows)
private def box29675_12_gram35_right : Option (Grid 12) := box29675_12_gram35_rightRows.map Grid.ofRows
private theorem box29675_12_gram35_right_eq : splitChild? row29675Orientation.signs box29675_12_gram35_run0 0 0 0 8 (157658551680395) true = box29675_12_gram35_right := by decide +kernel

private def box29675_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram35_left.bind (run row29675Orientation.signs 1 0x7082))).map Grid.toRows)
private def box29675_12_gram36_run0 : Option (Grid 12) := box29675_12_gram36_run0Rows.map Grid.ofRows
private theorem box29675_12_gram36_run0_eq : (box29675_12_gram35_left.bind (run row29675Orientation.signs 1 0x7082)) = box29675_12_gram36_run0 := by decide +kernel

private theorem box29675_12_gram36_run : box29675_12_gram35_left.bind (run row29675Orientation.signs 1 0x7082) = box29675_12_gram36_run0 :=
  box29675_12_gram36_run0_eq

private def box29675_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram36_run0 0 0 0 8 (136704882131751) false).map Grid.toRows)
private def box29675_12_gram36_left : Option (Grid 12) := box29675_12_gram36_leftRows.map Grid.ofRows
private theorem box29675_12_gram36_left_eq : splitChild? row29675Orientation.signs box29675_12_gram36_run0 0 0 0 8 (136704882131751) false = box29675_12_gram36_left := by decide +kernel

private def box29675_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram36_run0 0 0 0 8 (136704882131751) true).map Grid.toRows)
private def box29675_12_gram36_right : Option (Grid 12) := box29675_12_gram36_rightRows.map Grid.ofRows
private theorem box29675_12_gram36_right_eq : splitChild? row29675Orientation.signs box29675_12_gram36_run0 0 0 0 8 (136704882131751) true = box29675_12_gram36_right := by decide +kernel

private theorem box29675_12_gram37_run : box29675_12_gram36_left.bind (run row29675Orientation.signs 0 0x0) = box29675_12_gram36_left :=
  run_from_zero row29675Orientation.signs 0 box29675_12_gram36_left

private def box29675_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram36_left 0 0 1 8 (-87035677144744) false).map Grid.toRows)
private def box29675_12_gram37_left : Option (Grid 12) := box29675_12_gram37_leftRows.map Grid.ofRows
private theorem box29675_12_gram37_left_eq : splitChild? row29675Orientation.signs box29675_12_gram36_left 0 0 1 8 (-87035677144744) false = box29675_12_gram37_left := by decide +kernel

private def box29675_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram36_left 0 0 1 8 (-87035677144744) true).map Grid.toRows)
private def box29675_12_gram37_right : Option (Grid 12) := box29675_12_gram37_rightRows.map Grid.ofRows
private theorem box29675_12_gram37_right_eq : splitChild? row29675Orientation.signs box29675_12_gram36_left 0 0 1 8 (-87035677144744) true = box29675_12_gram37_right := by decide +kernel

private def box29675_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram37_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_12_gram38_run0 : Option (Grid 12) := box29675_12_gram38_run0Rows.map Grid.ofRows
private theorem box29675_12_gram38_run0_eq : (box29675_12_gram37_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_12_gram38_run0 := by decide +kernel

private theorem box29675_12_gram38_run : box29675_12_gram37_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_12_gram38_run0 :=
  box29675_12_gram38_run0_eq

def box29675_12_gram38 : Tree 12 := .close 1 0x8210
private theorem box29675_12_gram38_checked : box29675_12_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram38_run (by decide +kernel)

private def box29675_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram37_right.bind (run row29675Orientation.signs 10 0xa541a143a4704350534140314350548143815081))).map Grid.toRows)
private def box29675_12_gram39_run0 : Option (Grid 12) := box29675_12_gram39_run0Rows.map Grid.ofRows
private theorem box29675_12_gram39_run0_eq : (box29675_12_gram37_right.bind (run row29675Orientation.signs 10 0xa541a143a4704350534140314350548143815081)) = box29675_12_gram39_run0 := by decide +kernel

private theorem box29675_12_gram39_run : box29675_12_gram37_right.bind (run row29675Orientation.signs 10 0xa541a143a4704350534140314350548143815081) = box29675_12_gram39_run0 :=
  box29675_12_gram39_run0_eq

private def box29675_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram39_run0 0 0 0 8 (126228047357429) false).map Grid.toRows)
private def box29675_12_gram39_left : Option (Grid 12) := box29675_12_gram39_leftRows.map Grid.ofRows
private theorem box29675_12_gram39_left_eq : splitChild? row29675Orientation.signs box29675_12_gram39_run0 0 0 0 8 (126228047357429) false = box29675_12_gram39_left := by decide +kernel

private def box29675_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram39_run0 0 0 0 8 (126228047357429) true).map Grid.toRows)
private def box29675_12_gram39_right : Option (Grid 12) := box29675_12_gram39_rightRows.map Grid.ofRows
private theorem box29675_12_gram39_right_eq : splitChild? row29675Orientation.signs box29675_12_gram39_run0 0 0 0 8 (126228047357429) true = box29675_12_gram39_right := by decide +kernel

private def box29675_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram39_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_12_gram40_run0 : Option (Grid 12) := box29675_12_gram40_run0Rows.map Grid.ofRows
private theorem box29675_12_gram40_run0_eq : (box29675_12_gram39_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_12_gram40_run0 := by decide +kernel

private theorem box29675_12_gram40_run : box29675_12_gram39_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_12_gram40_run0 :=
  box29675_12_gram40_run0_eq

private def box29675_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram40_run0 0 0 1 8 (-78664240115652) false).map Grid.toRows)
private def box29675_12_gram40_left : Option (Grid 12) := box29675_12_gram40_leftRows.map Grid.ofRows
private theorem box29675_12_gram40_left_eq : splitChild? row29675Orientation.signs box29675_12_gram40_run0 0 0 1 8 (-78664240115652) false = box29675_12_gram40_left := by decide +kernel

private def box29675_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram40_run0 0 0 1 8 (-78664240115652) true).map Grid.toRows)
private def box29675_12_gram40_right : Option (Grid 12) := box29675_12_gram40_rightRows.map Grid.ofRows
private theorem box29675_12_gram40_right_eq : splitChild? row29675Orientation.signs box29675_12_gram40_run0 0 0 1 8 (-78664240115652) true = box29675_12_gram40_right := by decide +kernel

private def box29675_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram40_left.bind (run row29675Orientation.signs 32 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184b052b7817681b7a04280a470ba4087407540b485b0945283b851534142314031b485b18575847184658361832183b89154814381928190815081328061808310))).map Grid.toRows)
private def box29675_12_gram41_run0 : Option (Grid 12) := box29675_12_gram41_run0Rows.map Grid.ofRows
private theorem box29675_12_gram41_run0_eq : (box29675_12_gram40_left.bind (run row29675Orientation.signs 32 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184b052b7817681b7a04280a470ba4087407540b485b0945283b851534142314031b485b18575847184658361832183b89154814381928190815081328061808310)) = box29675_12_gram41_run0 := by decide +kernel

private def box29675_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram41_run0.bind (run row29675Orientation.signs 32 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184))).map Grid.toRows)
private def box29675_12_gram41_run32 : Option (Grid 12) := box29675_12_gram41_run32Rows.map Grid.ofRows
private theorem box29675_12_gram41_run32_eq : (box29675_12_gram41_run0.bind (run row29675Orientation.signs 32 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184)) = box29675_12_gram41_run32 := by decide +kernel

private def box29675_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram41_run32.bind (run row29675Orientation.signs 25 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450))).map Grid.toRows)
private def box29675_12_gram41_run64 : Option (Grid 12) := box29675_12_gram41_run64Rows.map Grid.ofRows
private theorem box29675_12_gram41_run64_eq : (box29675_12_gram41_run32.bind (run row29675Orientation.signs 25 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450)) = box29675_12_gram41_run64 := by decide +kernel

private theorem box29675_12_gram41_run : box29675_12_gram40_left.bind (run row29675Orientation.signs 89 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184b052b7817681b7a04280a470ba4087407540b485b0945283b851534142314031b485b18575847184658361832183b89154814381928190815081328061808310) = box29675_12_gram41_run64 :=
  run_from_eq row29675Orientation.signs 32 57 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184b052b7817681b7a04280a470ba4087407540b485b0945283b851534142314031b485b18575847184658361832183b89154814381928190815081328061808310 box29675_12_gram41_run0_eq (run_from_eq row29675Orientation.signs 32 25 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184 box29675_12_gram41_run32_eq (box29675_12_gram41_run64_eq))

def box29675_12_gram41 : Tree 12 := .close 89 0x21b6b185b27561846481b84175a0b4a0a450b74064a7a5b6b7a6b485b175618465b265726481b851b84175a0b4a07680a450b250a5b6b485b175b075618460b2608286726572b85175b064a7b7a676806450b250b175b07560b2657275b0a4b0b7a6b075b2947681b470b7506187b7a67184b052b7817681b7a04280a470ba4087407540b485b0945283b851534142314031b485b18575847184658361832183b89154814381928190815081328061808310
private theorem box29675_12_gram41_checked : box29675_12_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram41_run (by decide +kernel)

private def box29675_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram40_right.bind (run row29675Orientation.signs 14 0xba404031a4704350b094a853534140314350a540b485548143815081))).map Grid.toRows)
private def box29675_12_gram42_run0 : Option (Grid 12) := box29675_12_gram42_run0Rows.map Grid.ofRows
private theorem box29675_12_gram42_run0_eq : (box29675_12_gram40_right.bind (run row29675Orientation.signs 14 0xba404031a4704350b094a853534140314350a540b485548143815081)) = box29675_12_gram42_run0 := by decide +kernel

private theorem box29675_12_gram42_run : box29675_12_gram40_right.bind (run row29675Orientation.signs 14 0xba404031a4704350b094a853534140314350a540b485548143815081) = box29675_12_gram42_run0 :=
  box29675_12_gram42_run0_eq

private def box29675_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram42_run0 0 0 0 8 (120989629970268) false).map Grid.toRows)
private def box29675_12_gram42_left : Option (Grid 12) := box29675_12_gram42_leftRows.map Grid.ofRows
private theorem box29675_12_gram42_left_eq : splitChild? row29675Orientation.signs box29675_12_gram42_run0 0 0 0 8 (120989629970268) false = box29675_12_gram42_left := by decide +kernel

private def box29675_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram42_run0 0 0 0 8 (120989629970268) true).map Grid.toRows)
private def box29675_12_gram42_right : Option (Grid 12) := box29675_12_gram42_rightRows.map Grid.ofRows
private theorem box29675_12_gram42_right_eq : splitChild? row29675Orientation.signs box29675_12_gram42_run0 0 0 0 8 (120989629970268) true = box29675_12_gram42_right := by decide +kernel

private def box29675_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram42_left.bind (run row29675Orientation.signs 32 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250b075b051b175b750b7a676a2a275a5b66572ba40a54076a24280a470a275758471848740a5b66572403176807584a25342536082653260324381328087408310))).map Grid.toRows)
private def box29675_12_gram43_run0 : Option (Grid 12) := box29675_12_gram43_run0Rows.map Grid.ofRows
private theorem box29675_12_gram43_run0_eq : (box29675_12_gram42_left.bind (run row29675Orientation.signs 32 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250b075b051b175b750b7a676a2a275a5b66572ba40a54076a24280a470a275758471848740a5b66572403176807584a25342536082653260324381328087408310)) = box29675_12_gram43_run0 := by decide +kernel

private def box29675_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram43_run0.bind (run row29675Orientation.signs 14 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250))).map Grid.toRows)
private def box29675_12_gram43_run32 : Option (Grid 12) := box29675_12_gram43_run32Rows.map Grid.ofRows
private theorem box29675_12_gram43_run32_eq : (box29675_12_gram43_run0.bind (run row29675Orientation.signs 14 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250)) = box29675_12_gram43_run32 := by decide +kernel

private theorem box29675_12_gram43_run : box29675_12_gram42_left.bind (run row29675Orientation.signs 46 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250b075b051b175b750b7a676a2a275a5b66572ba40a54076a24280a470a275758471848740a5b66572403176807584a25342536082653260324381328087408310) = box29675_12_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250b075b051b175b750b7a676a2a275a5b66572ba40a54076a24280a470a275758471848740a5b66572403176807584a25342536082653260324381328087408310 box29675_12_gram43_run0_eq (box29675_12_gram43_run32_eq)

def box29675_12_gram43 : Tree 12 := .close 46 0x412042b7b7a6b485b2757680b840b740b48560b2b891b4a0b870b250b075b051b175b750b7a676a2a275a5b66572ba40a54076a24280a470a275758471848740a5b66572403176807584a25342536082653260324381328087408310
private theorem box29675_12_gram43_checked : box29675_12_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram43_run (by decide +kernel)

private def box29675_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram42_right.bind (run row29675Orientation.signs 32 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a676a2b750a275b0947584b781a280a8408740a540a5b67184b754657240317680a870a470ba4087407540b0947584708265326032438190815081328087408310))).map Grid.toRows)
private def box29675_12_gram44_run0 : Option (Grid 12) := box29675_12_gram44_run0Rows.map Grid.ofRows
private theorem box29675_12_gram44_run0_eq : (box29675_12_gram42_right.bind (run row29675Orientation.signs 32 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a676a2b750a275b0947584b781a280a8408740a540a5b67184b754657240317680a870a470ba4087407540b0947584708265326032438190815081328087408310)) = box29675_12_gram44_run0 := by decide +kernel

private def box29675_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram44_run0.bind (run row29675Orientation.signs 13 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a6))).map Grid.toRows)
private def box29675_12_gram44_run32 : Option (Grid 12) := box29675_12_gram44_run32Rows.map Grid.ofRows
private theorem box29675_12_gram44_run32_eq : (box29675_12_gram44_run0.bind (run row29675Orientation.signs 13 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a6)) = box29675_12_gram44_run32 := by decide +kernel

private theorem box29675_12_gram44_run : box29675_12_gram42_right.bind (run row29675Orientation.signs 45 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a676a2b750a275b0947584b781a280a8408740a540a5b67184b754657240317680a870a470ba4087407540b0947584708265326032438190815081328087408310) = box29675_12_gram44_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a676a2b750a275b0947584b781a280a8408740a540a5b67184b754657240317680a870a470ba4087407540b0947584708265326032438190815081328087408310 box29675_12_gram44_run0_eq (box29675_12_gram44_run32_eq)

def box29675_12_gram44 : Tree 12 := .close 45 0xb752b7a0b25052b6b275b0756572b7a075a0a5b6b0756572b7a676a2b750a275b0947584b781a280a8408740a540a5b67184b754657240317680a870a470ba4087407540b0947584708265326032438190815081328087408310
private theorem box29675_12_gram44_checked : box29675_12_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram44_run (by decide +kernel)

def box29675_12_gram42 : Tree 12 := .split 14 0xba404031a4704350b094a853534140314350a540b485548143815081 0 8 (120989629970268) box29675_12_gram43 box29675_12_gram44
private theorem box29675_12_gram42_checked : box29675_12_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram42_run box29675_12_gram42_left_eq box29675_12_gram42_right_eq box29675_12_gram43_checked box29675_12_gram44_checked

def box29675_12_gram40 : Tree 12 := .split 1 0x6082 1 8 (-78664240115652) box29675_12_gram41 box29675_12_gram42
private theorem box29675_12_gram40_checked : box29675_12_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram40_run box29675_12_gram40_left_eq box29675_12_gram40_right_eq box29675_12_gram41_checked box29675_12_gram42_checked

private def box29675_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram39_right.bind (run row29675Orientation.signs 17 0xb7a6ba40b094763253414031a4707350b48575847082438190815081328087408310))).map Grid.toRows)
private def box29675_12_gram45_run0 : Option (Grid 12) := box29675_12_gram45_run0Rows.map Grid.ofRows
private theorem box29675_12_gram45_run0_eq : (box29675_12_gram39_right.bind (run row29675Orientation.signs 17 0xb7a6ba40b094763253414031a4707350b48575847082438190815081328087408310)) = box29675_12_gram45_run0 := by decide +kernel

private theorem box29675_12_gram45_run : box29675_12_gram39_right.bind (run row29675Orientation.signs 17 0xb7a6ba40b094763253414031a4707350b48575847082438190815081328087408310) = box29675_12_gram45_run0 :=
  box29675_12_gram45_run0_eq

private def box29675_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram45_run0 0 0 1 8 (-78664240115652) false).map Grid.toRows)
private def box29675_12_gram45_left : Option (Grid 12) := box29675_12_gram45_leftRows.map Grid.ofRows
private theorem box29675_12_gram45_left_eq : splitChild? row29675Orientation.signs box29675_12_gram45_run0 0 0 1 8 (-78664240115652) false = box29675_12_gram45_left := by decide +kernel

private def box29675_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram45_run0 0 0 1 8 (-78664240115652) true).map Grid.toRows)
private def box29675_12_gram45_right : Option (Grid 12) := box29675_12_gram45_rightRows.map Grid.ofRows
private theorem box29675_12_gram45_right_eq : splitChild? row29675Orientation.signs box29675_12_gram45_run0 0 0 1 8 (-78664240115652) true = box29675_12_gram45_right := by decide +kernel

private def box29675_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram45_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_12_gram46_run0 : Option (Grid 12) := box29675_12_gram46_run0Rows.map Grid.ofRows
private theorem box29675_12_gram46_run0_eq : (box29675_12_gram45_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_12_gram46_run0 := by decide +kernel

private theorem box29675_12_gram46_run : box29675_12_gram45_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_12_gram46_run0 :=
  box29675_12_gram46_run0_eq

def box29675_12_gram46 : Tree 12 := .close 1 0x8210
private theorem box29675_12_gram46_checked : box29675_12_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram46_run (by decide +kernel)

private def box29675_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram45_right.bind (run row29675Orientation.signs 27 0x50a45074a053a5b075b0a4b0b7a0a540b0a7b075a470b7507540b0a7a5b6b7a66572763253414031b750735075407584548143815081))).map Grid.toRows)
private def box29675_12_gram47_run0 : Option (Grid 12) := box29675_12_gram47_run0Rows.map Grid.ofRows
private theorem box29675_12_gram47_run0_eq : (box29675_12_gram45_right.bind (run row29675Orientation.signs 27 0x50a45074a053a5b075b0a4b0b7a0a540b0a7b075a470b7507540b0a7a5b6b7a66572763253414031b750735075407584548143815081)) = box29675_12_gram47_run0 := by decide +kernel

private theorem box29675_12_gram47_run : box29675_12_gram45_right.bind (run row29675Orientation.signs 27 0x50a45074a053a5b075b0a4b0b7a0a540b0a7b075a470b7507540b0a7a5b6b7a66572763253414031b750735075407584548143815081) = box29675_12_gram47_run0 :=
  box29675_12_gram47_run0_eq

def box29675_12_gram47 : Tree 12 := .close 27 0x50a45074a053a5b075b0a4b0b7a0a540b0a7b075a470b7507540b0a7a5b6b7a66572763253414031b750735075407584548143815081
private theorem box29675_12_gram47_checked : box29675_12_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram47_run (by decide +kernel)

def box29675_12_gram45 : Tree 12 := .split 17 0xb7a6ba40b094763253414031a4707350b48575847082438190815081328087408310 1 8 (-78664240115652) box29675_12_gram46 box29675_12_gram47
private theorem box29675_12_gram45_checked : box29675_12_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram45_run box29675_12_gram45_left_eq box29675_12_gram45_right_eq box29675_12_gram46_checked box29675_12_gram47_checked

def box29675_12_gram39 : Tree 12 := .split 10 0xa541a143a4704350534140314350548143815081 0 8 (126228047357429) box29675_12_gram40 box29675_12_gram45
private theorem box29675_12_gram39_checked : box29675_12_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram39_run box29675_12_gram39_left_eq box29675_12_gram39_right_eq box29675_12_gram40_checked box29675_12_gram45_checked

def box29675_12_gram37 : Tree 12 := .split 0 0x0 1 8 (-87035677144744) box29675_12_gram38 box29675_12_gram39
private theorem box29675_12_gram37_checked : box29675_12_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram37_run box29675_12_gram37_left_eq box29675_12_gram37_right_eq box29675_12_gram38_checked box29675_12_gram39_checked

private def box29675_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram36_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_12_gram48_run0 : Option (Grid 12) := box29675_12_gram48_run0Rows.map Grid.ofRows
private theorem box29675_12_gram48_run0_eq : (box29675_12_gram36_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_12_gram48_run0 := by decide +kernel

private theorem box29675_12_gram48_run : box29675_12_gram36_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_12_gram48_run0 :=
  box29675_12_gram48_run0_eq

def box29675_12_gram48 : Tree 12 := .close 1 0x8210
private theorem box29675_12_gram48_checked : box29675_12_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram48_run (by decide +kernel)

def box29675_12_gram36 : Tree 12 := .split 1 0x7082 0 8 (136704882131751) box29675_12_gram37 box29675_12_gram48
private theorem box29675_12_gram36_checked : box29675_12_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram36_run box29675_12_gram36_left_eq box29675_12_gram36_right_eq box29675_12_gram37_checked box29675_12_gram48_checked

private def box29675_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram35_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_12_gram49_run0 : Option (Grid 12) := box29675_12_gram49_run0Rows.map Grid.ofRows
private theorem box29675_12_gram49_run0_eq : (box29675_12_gram35_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_12_gram49_run0 := by decide +kernel

private theorem box29675_12_gram49_run : box29675_12_gram35_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_12_gram49_run0 :=
  box29675_12_gram49_run0_eq

def box29675_12_gram49 : Tree 12 := .close 1 0x8210
private theorem box29675_12_gram49_checked : box29675_12_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram49_run (by decide +kernel)

def box29675_12_gram35 : Tree 12 := .split 3 0xb185b8919081 0 8 (157658551680395) box29675_12_gram36 box29675_12_gram49
private theorem box29675_12_gram35_checked : box29675_12_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram35_run box29675_12_gram35_left_eq box29675_12_gram35_right_eq box29675_12_gram36_checked box29675_12_gram49_checked

private def box29675_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram34_right.bind (run row29675Orientation.signs 4 0x8154548181545481))).map Grid.toRows)
private def box29675_12_gram50_run0 : Option (Grid 12) := box29675_12_gram50_run0Rows.map Grid.ofRows
private theorem box29675_12_gram50_run0_eq : (box29675_12_gram34_right.bind (run row29675Orientation.signs 4 0x8154548181545481)) = box29675_12_gram50_run0 := by decide +kernel

private theorem box29675_12_gram50_run : box29675_12_gram34_right.bind (run row29675Orientation.signs 4 0x8154548181545481) = box29675_12_gram50_run0 :=
  box29675_12_gram50_run0_eq

def box29675_12_gram50 : Tree 12 := .close 4 0x8154548181545481
private theorem box29675_12_gram50_checked : box29675_12_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram50_run (by decide +kernel)

def box29675_12_gram34 : Tree 12 := .split 1 0x8740 1 8 (-70292803086560) box29675_12_gram35 box29675_12_gram50
theorem box29675_12_gram34_checked : box29675_12_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram34_run box29675_12_gram34_left_eq box29675_12_gram34_right_eq box29675_12_gram35_checked box29675_12_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
