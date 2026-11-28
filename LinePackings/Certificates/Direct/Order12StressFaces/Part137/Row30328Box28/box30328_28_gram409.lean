module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram395_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75))).map Grid.toRows)
private def box30328_28_gram409_run0 : Option (Grid 12) := box30328_28_gram409_run0Rows.map Grid.ofRows
private theorem box30328_28_gram409_run0_eq : (box30328_28_gram395_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75)) = box30328_28_gram409_run0 := by decide +kernel

private theorem box30328_28_gram409_run : box30328_28_gram395_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75) = box30328_28_gram409_run0 :=
  box30328_28_gram409_run0_eq

private def box30328_28_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram409_run0 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram409_left : Option (Grid 12) := box30328_28_gram409_leftRows.map Grid.ofRows
private theorem box30328_28_gram409_left_eq : splitChild? row30328Orientation.signs box30328_28_gram409_run0 0 0 0 5 (152780222060810) false = box30328_28_gram409_left := by decide +kernel

private def box30328_28_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram409_run0 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram409_right : Option (Grid 12) := box30328_28_gram409_rightRows.map Grid.ofRows
private theorem box30328_28_gram409_right_eq : splitChild? row30328Orientation.signs box30328_28_gram409_run0 0 0 0 5 (152780222060810) true = box30328_28_gram409_right := by decide +kernel

private def box30328_28_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram409_left.bind (run row30328Orientation.signs 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150))).map Grid.toRows)
private def box30328_28_gram410_run0 : Option (Grid 12) := box30328_28_gram410_run0Rows.map Grid.ofRows
private theorem box30328_28_gram410_run0_eq : (box30328_28_gram409_left.bind (run row30328Orientation.signs 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150)) = box30328_28_gram410_run0 := by decide +kernel

private theorem box30328_28_gram410_run : box30328_28_gram409_left.bind (run row30328Orientation.signs 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150) = box30328_28_gram410_run0 :=
  box30328_28_gram410_run0_eq

private def box30328_28_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram410_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram410_left : Option (Grid 12) := box30328_28_gram410_leftRows.map Grid.ofRows
private theorem box30328_28_gram410_left_eq : splitChild? row30328Orientation.signs box30328_28_gram410_run0 0 0 0 7 (107688636678228) false = box30328_28_gram410_left := by decide +kernel

private def box30328_28_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram410_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram410_right : Option (Grid 12) := box30328_28_gram410_rightRows.map Grid.ofRows
private theorem box30328_28_gram410_right_eq : splitChild? row30328Orientation.signs box30328_28_gram410_run0 0 0 0 7 (107688636678228) true = box30328_28_gram410_right := by decide +kernel

private def box30328_28_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram410_left.bind (run row30328Orientation.signs 15 0x5170715071b0b1a5a175b05271b0b210b0a771a5a051a1207120a0b7b052))).map Grid.toRows)
private def box30328_28_gram411_run0 : Option (Grid 12) := box30328_28_gram411_run0Rows.map Grid.ofRows
private theorem box30328_28_gram411_run0_eq : (box30328_28_gram410_left.bind (run row30328Orientation.signs 15 0x5170715071b0b1a5a175b05271b0b210b0a771a5a051a1207120a0b7b052)) = box30328_28_gram411_run0 := by decide +kernel

private theorem box30328_28_gram411_run : box30328_28_gram410_left.bind (run row30328Orientation.signs 15 0x5170715071b0b1a5a175b05271b0b210b0a771a5a051a1207120a0b7b052) = box30328_28_gram411_run0 :=
  box30328_28_gram411_run0_eq

def box30328_28_gram411 : Tree 12 := .close 15 0x5170715071b0b1a5a175b05271b0b210b0a771a5a051a1207120a0b7b052
private theorem box30328_28_gram411_checked : box30328_28_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram410_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram411_run (by decide +kernel)

private def box30328_28_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram410_right.bind (run row30328Orientation.signs 18 0xa17271a5a172b05272a0b2a671a5a672a072a1b072a071203120a0b7b0a7a073b0527230))).map Grid.toRows)
private def box30328_28_gram412_run0 : Option (Grid 12) := box30328_28_gram412_run0Rows.map Grid.ofRows
private theorem box30328_28_gram412_run0_eq : (box30328_28_gram410_right.bind (run row30328Orientation.signs 18 0xa17271a5a172b05272a0b2a671a5a672a072a1b072a071203120a0b7b0a7a073b0527230)) = box30328_28_gram412_run0 := by decide +kernel

private theorem box30328_28_gram412_run : box30328_28_gram410_right.bind (run row30328Orientation.signs 18 0xa17271a5a172b05272a0b2a671a5a672a072a1b072a071203120a0b7b0a7a073b0527230) = box30328_28_gram412_run0 :=
  box30328_28_gram412_run0_eq

private def box30328_28_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram412_run0 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram412_left : Option (Grid 12) := box30328_28_gram412_leftRows.map Grid.ofRows
private theorem box30328_28_gram412_left_eq : splitChild? row30328Orientation.signs box30328_28_gram412_run0 0 0 5 7 (-138766686591765) false = box30328_28_gram412_left := by decide +kernel

private def box30328_28_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram412_run0 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram412_right : Option (Grid 12) := box30328_28_gram412_rightRows.map Grid.ofRows
private theorem box30328_28_gram412_right_eq : splitChild? row30328Orientation.signs box30328_28_gram412_run0 0 0 5 7 (-138766686591765) true = box30328_28_gram412_right := by decide +kernel

private def box30328_28_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram412_left.bind (run row30328Orientation.signs 32 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a072a031707120a3b753b7a0b7b0a7a2b572b571a5b2753172b052a051a1b0b3a0b2a072a032a0a370a0b7a2b572b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75))).map Grid.toRows)
private def box30328_28_gram413_run0 : Option (Grid 12) := box30328_28_gram413_run0Rows.map Grid.ofRows
private theorem box30328_28_gram413_run0_eq : (box30328_28_gram412_left.bind (run row30328Orientation.signs 32 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a072a031707120a3b753b7a0b7b0a7a2b572b571a5b2753172b052a051a1b0b3a0b2a072a032a0a370a0b7a2b572b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75)) = box30328_28_gram413_run0 := by decide +kernel

private def box30328_28_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram413_run0.bind (run row30328Orientation.signs 29 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a0))).map Grid.toRows)
private def box30328_28_gram413_run32 : Option (Grid 12) := box30328_28_gram413_run32Rows.map Grid.ofRows
private theorem box30328_28_gram413_run32_eq : (box30328_28_gram413_run0.bind (run row30328Orientation.signs 29 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a0)) = box30328_28_gram413_run32 := by decide +kernel

private theorem box30328_28_gram413_run : box30328_28_gram412_left.bind (run row30328Orientation.signs 61 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a072a031707120a3b753b7a0b7b0a7a2b572b571a5b2753172b052a051a1b0b3a0b2a072a032a0a370a0b7a2b572b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75) = box30328_28_gram413_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a072a031707120a3b753b7a0b7b0a7a2b572b571a5b2753172b052a051a1b0b3a0b2a072a032a0a370a0b7a2b572b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75 box30328_28_gram413_run0_eq (box30328_28_gram413_run32_eq)

def box30328_28_gram413 : Tree 12 := .close 61 0x87628732763272a063b882b6a2b5b275865382536372653282a072a0b3705310321063b8a8b753b782b6a2b58675b2758073a85387536572b3a072a031707120a3b753b7a0b7b0a7a2b572b571a5b2753172b052a051a1b0b3a0b2a072a032a0a370a0b7a2b572b571a5b052a051a1b0b2a0a0b7b3a7b0a7ba75
private theorem box30328_28_gram413_checked : box30328_28_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram412_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram413_run (by decide +kernel)

private def box30328_28_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram412_right.bind (run row30328Orientation.signs 23 0x50b770b5b075b073b370b310b0a7b1a5a1753172b052a051a1b072a032a0a370b210a0b7b3a7b0a7a2b571a5ba75))).map Grid.toRows)
private def box30328_28_gram414_run0 : Option (Grid 12) := box30328_28_gram414_run0Rows.map Grid.ofRows
private theorem box30328_28_gram414_run0_eq : (box30328_28_gram412_right.bind (run row30328Orientation.signs 23 0x50b770b5b075b073b370b310b0a7b1a5a1753172b052a051a1b072a032a0a370b210a0b7b3a7b0a7a2b571a5ba75)) = box30328_28_gram414_run0 := by decide +kernel

private theorem box30328_28_gram414_run : box30328_28_gram412_right.bind (run row30328Orientation.signs 23 0x50b770b5b075b073b370b310b0a7b1a5a1753172b052a051a1b072a032a0a370b210a0b7b3a7b0a7a2b571a5ba75) = box30328_28_gram414_run0 :=
  box30328_28_gram414_run0_eq

def box30328_28_gram414 : Tree 12 := .close 23 0x50b770b5b075b073b370b310b0a7b1a5a1753172b052a051a1b072a032a0a370b210a0b7b3a7b0a7a2b571a5ba75
private theorem box30328_28_gram414_checked : box30328_28_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram412_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram414_run (by decide +kernel)

def box30328_28_gram412 : Tree 12 := .split 18 0xa17271a5a172b05272a0b2a671a5a672a072a1b072a071203120a0b7b0a7a073b0527230 5 7 (-138766686591765) box30328_28_gram413 box30328_28_gram414
private theorem box30328_28_gram412_checked : box30328_28_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram410_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram412_run box30328_28_gram412_left_eq box30328_28_gram412_right_eq box30328_28_gram413_checked box30328_28_gram414_checked

def box30328_28_gram410 : Tree 12 := .split 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150 0 7 (107688636678228) box30328_28_gram411 box30328_28_gram412
private theorem box30328_28_gram410_checked : box30328_28_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram409_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram410_run box30328_28_gram410_left_eq box30328_28_gram410_right_eq box30328_28_gram411_checked box30328_28_gram412_checked

private def box30328_28_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram409_right.bind (run row30328Orientation.signs 7 0x72b572a0b2a6a0b5a67272b52150))).map Grid.toRows)
private def box30328_28_gram415_run0 : Option (Grid 12) := box30328_28_gram415_run0Rows.map Grid.ofRows
private theorem box30328_28_gram415_run0_eq : (box30328_28_gram409_right.bind (run row30328Orientation.signs 7 0x72b572a0b2a6a0b5a67272b52150)) = box30328_28_gram415_run0 := by decide +kernel

private theorem box30328_28_gram415_run : box30328_28_gram409_right.bind (run row30328Orientation.signs 7 0x72b572a0b2a6a0b5a67272b52150) = box30328_28_gram415_run0 :=
  box30328_28_gram415_run0_eq

private def box30328_28_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram415_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram415_left : Option (Grid 12) := box30328_28_gram415_leftRows.map Grid.ofRows
private theorem box30328_28_gram415_left_eq : splitChild? row30328Orientation.signs box30328_28_gram415_run0 0 0 0 7 (107688636678228) false = box30328_28_gram415_left := by decide +kernel

private def box30328_28_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram415_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram415_right : Option (Grid 12) := box30328_28_gram415_rightRows.map Grid.ofRows
private theorem box30328_28_gram415_right_eq : splitChild? row30328Orientation.signs box30328_28_gram415_run0 0 0 0 7 (107688636678228) true = box30328_28_gram415_right := by decide +kernel

private def box30328_28_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram415_left.bind (run row30328Orientation.signs 14 0xa0b5b052b2a6b0a5a67272a072b5b2a6a67272b5b2a6a67263723270))).map Grid.toRows)
private def box30328_28_gram416_run0 : Option (Grid 12) := box30328_28_gram416_run0Rows.map Grid.ofRows
private theorem box30328_28_gram416_run0_eq : (box30328_28_gram415_left.bind (run row30328Orientation.signs 14 0xa0b5b052b2a6b0a5a67272a072b5b2a6a67272b5b2a6a67263723270)) = box30328_28_gram416_run0 := by decide +kernel

private theorem box30328_28_gram416_run : box30328_28_gram415_left.bind (run row30328Orientation.signs 14 0xa0b5b052b2a6b0a5a67272a072b5b2a6a67272b5b2a6a67263723270) = box30328_28_gram416_run0 :=
  box30328_28_gram416_run0_eq

private def box30328_28_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram416_run0 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram416_left : Option (Grid 12) := box30328_28_gram416_leftRows.map Grid.ofRows
private theorem box30328_28_gram416_left_eq : splitChild? row30328Orientation.signs box30328_28_gram416_run0 0 0 5 7 (-138766686591765) false = box30328_28_gram416_left := by decide +kernel

private def box30328_28_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram416_run0 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram416_right : Option (Grid 12) := box30328_28_gram416_rightRows.map Grid.ofRows
private theorem box30328_28_gram416_right_eq : splitChild? row30328Orientation.signs box30328_28_gram416_run0 0 0 5 7 (-138766686591765) true = box30328_28_gram416_right := by decide +kernel

private def box30328_28_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram416_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a0726072b052b071a6b071b0b3a072a032a0a370a0b7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b3a7b0a771a56072b052a051a1b0b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram417_run0 : Option (Grid 12) := box30328_28_gram417_run0Rows.map Grid.ofRows
private theorem box30328_28_gram417_run0_eq : (box30328_28_gram416_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a0726072b052b071a6b071b0b3a072a032a0a370a0b7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b3a7b0a771a56072b052a051a1b0b2a0a0b5b0a5ba75)) = box30328_28_gram417_run0 := by decide +kernel

private def box30328_28_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram417_run0.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a072))).map Grid.toRows)
private def box30328_28_gram417_run32 : Option (Grid 12) := box30328_28_gram417_run32Rows.map Grid.ofRows
private theorem box30328_28_gram417_run32_eq : (box30328_28_gram417_run0.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a072)) = box30328_28_gram417_run32 := by decide +kernel

private theorem box30328_28_gram417_run : box30328_28_gram416_left.bind (run row30328Orientation.signs 64 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a0726072b052b071a6b071b0b3a072a032a0a370a0b7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b3a7b0a771a56072b052a051a1b0b2a0a0b5b0a5ba75) = box30328_28_gram417_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a0726072b052b071a6b071b0b3a072a032a0a370a0b7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b3a7b0a771a56072b052a051a1b0b2a0a0b5b0a5ba75 box30328_28_gram417_run0_eq (box30328_28_gram417_run32_eq)

def box30328_28_gram417 : Tree 12 := .close 64 0x76535382653232a0825063b8a3b753b782b680b6a2b5b27580738653657272a0b3706370b310531063b8a2b5b1a58675b275a175876563a26572a3723172a0726072b052b071a6b071b0b3a072a032a0a370a0b7a2b572b5b1a571a5b275b052a051a1b0b2a07210a0b7b3a7b0a771a56072b052a051a1b0b2a0a0b5b0a5ba75
private theorem box30328_28_gram417_checked : box30328_28_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram416_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram417_run (by decide +kernel)

private def box30328_28_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram416_right.bind (run row30328Orientation.signs 32 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a37253726072b052a051b3a032a0a370a120b2107210a0b7b0a7a2b572b5b1a571a5b275a175b052a051a1b072a0712065b7a0b7b3a7b0a7b2a6a2b572b571a5ba75a1b0))).map Grid.toRows)
private def box30328_28_gram418_run0 : Option (Grid 12) := box30328_28_gram418_run0Rows.map Grid.ofRows
private theorem box30328_28_gram418_run0_eq : (box30328_28_gram416_right.bind (run row30328Orientation.signs 32 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a37253726072b052a051b3a032a0a370a120b2107210a0b7b0a7a2b572b5b1a571a5b275a175b052a051a1b072a0712065b7a0b7b3a7b0a7b2a6a2b572b571a5ba75a1b0)) = box30328_28_gram418_run0 := by decide +kernel

private def box30328_28_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram418_run0.bind (run row30328Orientation.signs 26 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a3725372))).map Grid.toRows)
private def box30328_28_gram418_run32 : Option (Grid 12) := box30328_28_gram418_run32Rows.map Grid.ofRows
private theorem box30328_28_gram418_run32_eq : (box30328_28_gram418_run0.bind (run row30328Orientation.signs 26 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a3725372)) = box30328_28_gram418_run32 := by decide +kernel

private theorem box30328_28_gram418_run : box30328_28_gram416_right.bind (run row30328Orientation.signs 58 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a37253726072b052a051b3a032a0a370a120b2107210a0b7b0a7a2b572b5b1a571a5b275a175b052a051a1b072a0712065b7a0b7b3a7b0a7b2a6a2b572b571a5ba75a1b0) = box30328_28_gram418_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a37253726072b052a051b3a032a0a370a120b2107210a0b7b0a7a2b572b5b1a571a5b275a175b052a051a1b072a0712065b7a0b7b3a7b0a7b2a6a2b572b571a5ba75a1b0 box30328_28_gram418_run0_eq (box30328_28_gram418_run32_eq)

def box30328_28_gram418 : Tree 12 := .close 58 0x876576838673876363a2a372873276326532a6b072a032a0873063b853b7a0b7b0a782b680b6a2b58675b27587656572a37253726072b052a051b3a032a0a370a120b2107210a0b7b0a7a2b572b5b1a571a5b275a175b052a051a1b072a0712065b7a0b7b3a7b0a7b2a6a2b572b571a5ba75a1b0
private theorem box30328_28_gram418_checked : box30328_28_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram416_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram418_run (by decide +kernel)

def box30328_28_gram416 : Tree 12 := .split 14 0xa0b5b052b2a6b0a5a67272a072b5b2a6a67272b5b2a6a67263723270 5 7 (-138766686591765) box30328_28_gram417 box30328_28_gram418
private theorem box30328_28_gram416_checked : box30328_28_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram415_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram416_run box30328_28_gram416_left_eq box30328_28_gram416_right_eq box30328_28_gram417_checked box30328_28_gram418_checked

private def box30328_28_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram415_right.bind (run row30328Orientation.signs 18 0xb052b2a072a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a6a073a672637232707230))).map Grid.toRows)
private def box30328_28_gram419_run0 : Option (Grid 12) := box30328_28_gram419_run0Rows.map Grid.ofRows
private theorem box30328_28_gram419_run0_eq : (box30328_28_gram415_right.bind (run row30328Orientation.signs 18 0xb052b2a072a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a6a073a672637232707230)) = box30328_28_gram419_run0 := by decide +kernel

private theorem box30328_28_gram419_run : box30328_28_gram415_right.bind (run row30328Orientation.signs 18 0xb052b2a072a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a6a073a672637232707230) = box30328_28_gram419_run0 :=
  box30328_28_gram419_run0_eq

private def box30328_28_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram419_run0 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram419_left : Option (Grid 12) := box30328_28_gram419_leftRows.map Grid.ofRows
private theorem box30328_28_gram419_left_eq : splitChild? row30328Orientation.signs box30328_28_gram419_run0 0 0 5 7 (-138766686591765) false = box30328_28_gram419_left := by decide +kernel

private def box30328_28_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram419_run0 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram419_right : Option (Grid 12) := box30328_28_gram419_rightRows.map Grid.ofRows
private theorem box30328_28_gram419_right_eq : splitChild? row30328Orientation.signs box30328_28_gram419_run0 0 0 5 7 (-138766686591765) true = box30328_28_gram419_right := by decide +kernel

private def box30328_28_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram419_left.bind (run row30328Orientation.signs 32 0x8073805282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a1b0b3a031706572a3723172607271b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram420_run0 : Option (Grid 12) := box30328_28_gram420_run0Rows.map Grid.ofRows
private theorem box30328_28_gram420_run0_eq : (box30328_28_gram419_left.bind (run row30328Orientation.signs 32 0x8073805282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a1b0b3a031706572a3723172607271b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75)) = box30328_28_gram420_run0 := by decide +kernel

private def box30328_28_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram420_run0.bind (run row30328Orientation.signs 10 0x8073805282b6876586538253653263b886738273))).map Grid.toRows)
private def box30328_28_gram420_run32 : Option (Grid 12) := box30328_28_gram420_run32Rows.map Grid.ofRows
private theorem box30328_28_gram420_run32_eq : (box30328_28_gram420_run0.bind (run row30328Orientation.signs 10 0x8073805282b6876586538253653263b886738273)) = box30328_28_gram420_run32 := by decide +kernel

private theorem box30328_28_gram420_run : box30328_28_gram419_left.bind (run row30328Orientation.signs 42 0x8073805282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a1b0b3a031706572a3723172607271b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75) = box30328_28_gram420_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x8073805282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a1b0b3a031706572a3723172607271b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75 box30328_28_gram420_run0_eq (box30328_28_gram420_run32_eq)

def box30328_28_gram420 : Tree 12 := .close 42 0x8073805282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a1b0b3a031706572a3723172607271b072a032a0a370a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a2b5a0b5b0a5ba75
private theorem box30328_28_gram420_checked : box30328_28_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram419_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram420_run (by decide +kernel)

private def box30328_28_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram419_right.bind (run row30328Orientation.signs 32 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a175876580736572a37231726072b05271b0b3a072a032a0a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a787b5a2b572b5a0b5b1a5ba75a1b0b2a0))).map Grid.toRows)
private def box30328_28_gram421_run0 : Option (Grid 12) := box30328_28_gram421_run0Rows.map Grid.ofRows
private theorem box30328_28_gram421_run0_eq : (box30328_28_gram419_right.bind (run row30328Orientation.signs 32 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a175876580736572a37231726072b05271b0b3a072a032a0a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a787b5a2b572b5a0b5b1a5ba75a1b0b2a0)) = box30328_28_gram421_run0 := by decide +kernel

private def box30328_28_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram421_run0.bind (run row30328Orientation.signs 32 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a1758765))).map Grid.toRows)
private def box30328_28_gram421_run32 : Option (Grid 12) := box30328_28_gram421_run32Rows.map Grid.ofRows
private theorem box30328_28_gram421_run32_eq : (box30328_28_gram421_run0.bind (run row30328Orientation.signs 32 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a1758765)) = box30328_28_gram421_run32 := by decide +kernel

private theorem box30328_28_gram421_run : box30328_28_gram419_right.bind (run row30328Orientation.signs 64 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a175876580736572a37231726072b05271b0b3a072a032a0a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a787b5a2b572b5a0b5b1a5ba75a1b0b2a0) = box30328_28_gram421_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a175876580736572a37231726072b05271b0b3a072a032a0a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a787b5a2b572b5a0b5b1a5ba75a1b0b2a0 box30328_28_gram421_run0_eq (box30328_28_gram421_run32_eq)

def box30328_28_gram421 : Tree 12 := .close 64 0x76535382857287326532726076305310321063b882b6607386538253653282a032a063703170b310531063b8a8b753b782b6a2b5b1a571a58675b275a175876580736572a37231726072b05271b0b3a072a032a0a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a787b5a2b572b5a0b5b1a5ba75a1b0b2a0
private theorem box30328_28_gram421_checked : box30328_28_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram419_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram421_run (by decide +kernel)

def box30328_28_gram419 : Tree 12 := .split 18 0xb052b2a072a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a6a073a672637232707230 5 7 (-138766686591765) box30328_28_gram420 box30328_28_gram421
private theorem box30328_28_gram419_checked : box30328_28_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram415_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram419_run box30328_28_gram419_left_eq box30328_28_gram419_right_eq box30328_28_gram420_checked box30328_28_gram421_checked

def box30328_28_gram415 : Tree 12 := .split 7 0x72b572a0b2a6a0b5a67272b52150 0 7 (107688636678228) box30328_28_gram416 box30328_28_gram419
private theorem box30328_28_gram415_checked : box30328_28_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram409_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram415_run box30328_28_gram415_left_eq box30328_28_gram415_right_eq box30328_28_gram416_checked box30328_28_gram419_checked

def box30328_28_gram409 : Tree 12 := .split 3 0x65a7b2a5ba75 0 5 (152780222060810) box30328_28_gram410 box30328_28_gram415
theorem box30328_28_gram409_checked : box30328_28_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram409_run box30328_28_gram409_left_eq box30328_28_gram409_right_eq box30328_28_gram410_checked box30328_28_gram415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
