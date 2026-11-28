module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1322_run : box17503_7_gram1321_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1321_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1321_left

private def box17503_7_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1321_left 0 0 8 10 (-20257553397647) false).map Grid.toRows)
private def box17503_7_gram1322_left : Option (Grid 11) := box17503_7_gram1322_leftRows.map Grid.ofRows
private theorem box17503_7_gram1322_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1321_left 0 0 8 10 (-20257553397647) false = box17503_7_gram1322_left := by decide +kernel

private def box17503_7_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1321_left 0 0 8 10 (-20257553397647) true).map Grid.toRows)
private def box17503_7_gram1322_right : Option (Grid 11) := box17503_7_gram1322_rightRows.map Grid.ofRows
private theorem box17503_7_gram1322_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1321_left 0 0 8 10 (-20257553397647) true = box17503_7_gram1322_right := by decide +kernel

private theorem box17503_7_gram1323_run : box17503_7_gram1322_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1322_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1322_left

private def box17503_7_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1322_left 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1323_left : Option (Grid 11) := box17503_7_gram1323_leftRows.map Grid.ofRows
private theorem box17503_7_gram1323_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1322_left 0 0 1 8 (123978338667382) false = box17503_7_gram1323_left := by decide +kernel

private def box17503_7_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1322_left 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1323_right : Option (Grid 11) := box17503_7_gram1323_rightRows.map Grid.ofRows
private theorem box17503_7_gram1323_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1322_left 0 0 1 8 (123978338667382) true = box17503_7_gram1323_right := by decide +kernel

private def box17503_7_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1323_left.bind (run row17503Orientation.signs 8 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a285918490844381408184a082a0a25050a890a440a1a0818031))).map Grid.toRows)
private def box17503_7_gram1324_run0 : Option (Grid 11) := box17503_7_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1324_run0_eq : (box17503_7_gram1323_left.bind (run row17503Orientation.signs 8 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a285918490844381408184a082a0a25050a890a440a1a0818031)) = box17503_7_gram1324_run0 := by decide +kernel

private def box17503_7_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1324_run0.bind (run row17503Orientation.signs 8 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a2859184908443814081))).map Grid.toRows)
private def box17503_7_gram1324_run8 : Option (Grid 11) := box17503_7_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1324_run8_eq : (box17503_7_gram1324_run0.bind (run row17503Orientation.signs 8 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a2859184908443814081)) = box17503_7_gram1324_run8 := by decide +kernel

private def box17503_7_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1324_run8.bind (run row17503Orientation.signs 8 0x431040989052923121a09580324043104298a285928593819081403182a0))).map Grid.toRows)
private def box17503_7_gram1324_run16 : Option (Grid 11) := box17503_7_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1324_run16_eq : (box17503_7_gram1324_run8.bind (run row17503Orientation.signs 8 0x431040989052923121a09580324043104298a285928593819081403182a0)) = box17503_7_gram1324_run16 := by decide +kernel

private def box17503_7_gram1324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1324_run16.bind (run row17503Orientation.signs 7 0x431040989052923121a095803240))).map Grid.toRows)
private def box17503_7_gram1324_run24 : Option (Grid 11) := box17503_7_gram1324_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1324_run24_eq : (box17503_7_gram1324_run16.bind (run row17503Orientation.signs 7 0x431040989052923121a095803240)) = box17503_7_gram1324_run24 := by decide +kernel

private theorem box17503_7_gram1324_run : box17503_7_gram1323_left.bind (run row17503Orientation.signs 31 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a285918490844381408184a082a0a25050a890a440a1a0818031) = box17503_7_gram1324_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a285918490844381408184a082a0a25050a890a440a1a0818031 box17503_7_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a2859184908443814081 box17503_7_gram1324_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x431040989052923121a09580324043104298a285928593819081403182a0 box17503_7_gram1324_run16_eq (box17503_7_gram1324_run24_eq)))

def box17503_7_gram1324 : Tree 11 := .close 31 0x431040989052923121a09580324043104298a285928593819081403182a042a095804310a285918490844381408184a082a0a25050a890a440a1a0818031
private theorem box17503_7_gram1324_checked : box17503_7_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1323_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1324_run (by decide +kernel)

private def box17503_7_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1323_right.bind (run row17503Orientation.signs 8 0x904151a491844081518384a140a1a0818031))).map Grid.toRows)
private def box17503_7_gram1325_run0 : Option (Grid 11) := box17503_7_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1325_run0_eq : (box17503_7_gram1323_right.bind (run row17503Orientation.signs 8 0x904151a491844081518384a140a1a0818031)) = box17503_7_gram1325_run0 := by decide +kernel

private def box17503_7_gram1325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1325_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_7_gram1325_run8 : Option (Grid 11) := box17503_7_gram1325_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1325_run8_eq : (box17503_7_gram1325_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_7_gram1325_run8 := by decide +kernel

private theorem box17503_7_gram1325_run : box17503_7_gram1323_right.bind (run row17503Orientation.signs 9 0x904151a491844081518384a140a1a0818031) = box17503_7_gram1325_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x904151a491844081518384a140a1a0818031 box17503_7_gram1325_run0_eq (box17503_7_gram1325_run8_eq)

private def box17503_7_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1325_run8 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1325_left : Option (Grid 11) := box17503_7_gram1325_leftRows.map Grid.ofRows
private theorem box17503_7_gram1325_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1325_run8 0 0 1 10 (159642561373885) false = box17503_7_gram1325_left := by decide +kernel

private def box17503_7_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1325_run8 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1325_right : Option (Grid 11) := box17503_7_gram1325_rightRows.map Grid.ofRows
private theorem box17503_7_gram1325_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1325_run8 0 0 1 10 (159642561373885) true = box17503_7_gram1325_right := by decide +kernel

private def box17503_7_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1325_left.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a89184908450a14381a25184a0431051a840a1a081))).map Grid.toRows)
private def box17503_7_gram1326_run0 : Option (Grid 11) := box17503_7_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run0_eq : (box17503_7_gram1325_left.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a89184908450a14381a25184a0431051a840a1a081)) = box17503_7_gram1326_run0 := by decide +kernel

private def box17503_7_gram1326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_run0.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a891849084))).map Grid.toRows)
private def box17503_7_gram1326_run8 : Option (Grid 11) := box17503_7_gram1326_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run8_eq : (box17503_7_gram1326_run0.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a891849084)) = box17503_7_gram1326_run8 := by decide +kernel

private def box17503_7_gram1326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_run8.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1326_run16 : Option (Grid 11) := box17503_7_gram1326_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run16_eq : (box17503_7_gram1326_run8.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a0)) = box17503_7_gram1326_run16 := by decide +kernel

private def box17503_7_gram1326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_run16.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298))).map Grid.toRows)
private def box17503_7_gram1326_run24 : Option (Grid 11) := box17503_7_gram1326_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run24_eq : (box17503_7_gram1326_run16.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298)) = box17503_7_gram1326_run24 := by decide +kernel

private def box17503_7_gram1326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_run24.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a9823240))).map Grid.toRows)
private def box17503_7_gram1326_run32 : Option (Grid 11) := box17503_7_gram1326_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run32_eq : (box17503_7_gram1326_run24.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a9823240)) = box17503_7_gram1326_run32 := by decide +kernel

private def box17503_7_gram1326_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_run32.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a4))).map Grid.toRows)
private def box17503_7_gram1326_run40 : Option (Grid 11) := box17503_7_gram1326_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run40_eq : (box17503_7_gram1326_run32.bind (run row17503Orientation.signs 8 0x91a49243a98295829052a9819381908191a49243a982a981938191a4)) = box17503_7_gram1326_run40 := by decide +kernel

private def box17503_7_gram1326_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_run40.bind (run row17503Orientation.signs 6 0x91a49243a98295829052a981))).map Grid.toRows)
private def box17503_7_gram1326_run48 : Option (Grid 11) := box17503_7_gram1326_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1326_run48_eq : (box17503_7_gram1326_run40.bind (run row17503Orientation.signs 6 0x91a49243a98295829052a981)) = box17503_7_gram1326_run48 := by decide +kernel

private theorem box17503_7_gram1326_run : box17503_7_gram1325_left.bind (run row17503Orientation.signs 54 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a89184908450a14381a25184a0431051a840a1a081) = box17503_7_gram1326_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a89184908450a14381a25184a0431051a840a1a081 box17503_7_gram1326_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a891849084 box17503_7_gram1326_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a0 box17503_7_gram1326_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298 box17503_7_gram1326_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a9823240 box17503_7_gram1326_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x91a49243a98295829052a9819381908191a49243a982a981938191a4 box17503_7_gram1326_run40_eq (box17503_7_gram1326_run48_eq))))))

private def box17503_7_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1326_run48 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1326_left : Option (Grid 11) := box17503_7_gram1326_leftRows.map Grid.ofRows
private theorem box17503_7_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1326_run48 0 0 8 10 (-32928917759124) false = box17503_7_gram1326_left := by decide +kernel

private def box17503_7_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1326_run48 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1326_right : Option (Grid 11) := box17503_7_gram1326_rightRows.map Grid.ofRows
private theorem box17503_7_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1326_run48 0 0 8 10 (-32928917759124) true = box17503_7_gram1326_right := by decide +kernel

private def box17503_7_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_left.bind (run row17503Orientation.signs 8 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a92050a8a28591a4a9829052a98190819580))).map Grid.toRows)
private def box17503_7_gram1327_run0 : Option (Grid 11) := box17503_7_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1327_run0_eq : (box17503_7_gram1326_left.bind (run row17503Orientation.signs 8 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a92050a8a28591a4a9829052a98190819580)) = box17503_7_gram1327_run0 := by decide +kernel

private def box17503_7_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1327_run0.bind (run row17503Orientation.signs 8 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a920))).map Grid.toRows)
private def box17503_7_gram1327_run8 : Option (Grid 11) := box17503_7_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1327_run8_eq : (box17503_7_gram1327_run0.bind (run row17503Orientation.signs 8 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a920)) = box17503_7_gram1327_run8 := by decide +kernel

private def box17503_7_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1327_run8.bind (run row17503Orientation.signs 8 0xa92191a0a980a94021404210409891a421a4a982))).map Grid.toRows)
private def box17503_7_gram1327_run16 : Option (Grid 11) := box17503_7_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1327_run16_eq : (box17503_7_gram1327_run8.bind (run row17503Orientation.signs 8 0xa92191a0a980a94021404210409891a421a4a982)) = box17503_7_gram1327_run16 := by decide +kernel

private def box17503_7_gram1327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1327_run16.bind (run row17503Orientation.signs 2 0xa92191a0))).map Grid.toRows)
private def box17503_7_gram1327_run24 : Option (Grid 11) := box17503_7_gram1327_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1327_run24_eq : (box17503_7_gram1327_run16.bind (run row17503Orientation.signs 2 0xa92191a0)) = box17503_7_gram1327_run24 := by decide +kernel

private theorem box17503_7_gram1327_run : box17503_7_gram1326_left.bind (run row17503Orientation.signs 26 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a92050a8a28591a4a9829052a98190819580) = box17503_7_gram1327_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a92050a8a28591a4a9829052a98190819580 box17503_7_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a920 box17503_7_gram1327_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa92191a0a980a94021404210409891a421a4a982 box17503_7_gram1327_run16_eq (box17503_7_gram1327_run24_eq)))

def box17503_7_gram1327 : Tree 11 := .close 26 0xa92191a0a980a94021404210409891a421a4a982905292a142a1a981908121a09580a92050a8a28591a4a9829052a98190819580
private theorem box17503_7_gram1327_checked : box17503_7_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1326_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1327_run (by decide +kernel)

private def box17503_7_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1326_right.bind (run row17503Orientation.signs 8 0x321021a43294429393814381923184a042a021a03240429891a4a9824381a08184a082a0))).map Grid.toRows)
private def box17503_7_gram1328_run0 : Option (Grid 11) := box17503_7_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1328_run0_eq : (box17503_7_gram1326_right.bind (run row17503Orientation.signs 8 0x321021a43294429393814381923184a042a021a03240429891a4a9824381a08184a082a0)) = box17503_7_gram1328_run0 := by decide +kernel

private def box17503_7_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1328_run0.bind (run row17503Orientation.signs 8 0x321021a43294429393814381923184a042a021a0))).map Grid.toRows)
private def box17503_7_gram1328_run8 : Option (Grid 11) := box17503_7_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1328_run8_eq : (box17503_7_gram1328_run0.bind (run row17503Orientation.signs 8 0x321021a43294429393814381923184a042a021a0)) = box17503_7_gram1328_run8 := by decide +kernel

private def box17503_7_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1328_run8.bind (run row17503Orientation.signs 2 0x321021a4))).map Grid.toRows)
private def box17503_7_gram1328_run16 : Option (Grid 11) := box17503_7_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1328_run16_eq : (box17503_7_gram1328_run8.bind (run row17503Orientation.signs 2 0x321021a4)) = box17503_7_gram1328_run16 := by decide +kernel

private theorem box17503_7_gram1328_run : box17503_7_gram1326_right.bind (run row17503Orientation.signs 18 0x321021a43294429393814381923184a042a021a03240429891a4a9824381a08184a082a0) = box17503_7_gram1328_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321021a43294429393814381923184a042a021a03240429891a4a9824381a08184a082a0 box17503_7_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a43294429393814381923184a042a021a0 box17503_7_gram1328_run8_eq (box17503_7_gram1328_run16_eq))

def box17503_7_gram1328 : Tree 11 := .close 18 0x321021a43294429393814381923184a042a021a03240429891a4a9824381a08184a082a0
private theorem box17503_7_gram1328_checked : box17503_7_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1326_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1328_run (by decide +kernel)

def box17503_7_gram1326 : Tree 11 := .split 54 0x91a49243a98295829052a9819381908191a49243a982a981938191a49243a982a981938191a49243a98232404298a285924382a042a0324032a84298a285928582a042a0a28582a0a28582a09580a285a981938182a050a89184908450a14381a25184a0431051a840a1a081 8 10 (-32928917759124) box17503_7_gram1327 box17503_7_gram1328
private theorem box17503_7_gram1326_checked : box17503_7_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1325_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1326_run box17503_7_gram1326_left_eq box17503_7_gram1326_right_eq box17503_7_gram1327_checked box17503_7_gram1328_checked

private def box17503_7_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1325_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a050a1a25151a851a4918484a154a1a041))).map Grid.toRows)
private def box17503_7_gram1329_run0 : Option (Grid 11) := box17503_7_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1329_run0_eq : (box17503_7_gram1325_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a050a1a25151a851a4918484a154a1a041)) = box17503_7_gram1329_run0 := by decide +kernel

private def box17503_7_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1329_run0.bind (run row17503Orientation.signs 7 0x82a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1329_run8 : Option (Grid 11) := box17503_7_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1329_run8_eq : (box17503_7_gram1329_run0.bind (run row17503Orientation.signs 7 0x82a0a28582a0a28582a0a28582a0)) = box17503_7_gram1329_run8 := by decide +kernel

private theorem box17503_7_gram1329_run : box17503_7_gram1325_right.bind (run row17503Orientation.signs 15 0x82a0a28582a0a28582a0a28582a050a1a25151a851a4918484a154a1a041) = box17503_7_gram1329_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a0a28582a0a28582a0a28582a050a1a25151a851a4918484a154a1a041 box17503_7_gram1329_run0_eq (box17503_7_gram1329_run8_eq)

private def box17503_7_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1329_run8 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1329_left : Option (Grid 11) := box17503_7_gram1329_leftRows.map Grid.ofRows
private theorem box17503_7_gram1329_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1329_run8 0 0 8 10 (-32928917759124) false = box17503_7_gram1329_left := by decide +kernel

private def box17503_7_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1329_run8 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1329_right : Option (Grid 11) := box17503_7_gram1329_rightRows.map Grid.ofRows
private theorem box17503_7_gram1329_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1329_run8 0 0 8 10 (-32928917759124) true = box17503_7_gram1329_right := by decide +kernel

private def box17503_7_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1329_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a381))).map Grid.toRows)
private def box17503_7_gram1330_run0 : Option (Grid 11) := box17503_7_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1330_run0_eq : (box17503_7_gram1329_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a381)) = box17503_7_gram1330_run0 := by decide +kernel

private theorem box17503_7_gram1330_run : box17503_7_gram1329_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a381) = box17503_7_gram1330_run0 :=
  box17503_7_gram1330_run0_eq

private def box17503_7_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1330_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1330_left : Option (Grid 11) := box17503_7_gram1330_leftRows.map Grid.ofRows
private theorem box17503_7_gram1330_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1330_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1330_left := by decide +kernel

private def box17503_7_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1330_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1330_right : Option (Grid 11) := box17503_7_gram1330_rightRows.map Grid.ofRows
private theorem box17503_7_gram1330_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1330_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1330_right := by decide +kernel

private def box17503_7_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1330_left.bind (run row17503Orientation.signs 8 0x409880949052408184a050a89285954393814381a0818031))).map Grid.toRows)
private def box17503_7_gram1331_run0 : Option (Grid 11) := box17503_7_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1331_run0_eq : (box17503_7_gram1330_left.bind (run row17503Orientation.signs 8 0x409880949052408184a050a89285954393814381a0818031)) = box17503_7_gram1331_run0 := by decide +kernel

private def box17503_7_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1331_run0.bind (run row17503Orientation.signs 4 0x4098809490524081))).map Grid.toRows)
private def box17503_7_gram1331_run8 : Option (Grid 11) := box17503_7_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1331_run8_eq : (box17503_7_gram1331_run0.bind (run row17503Orientation.signs 4 0x4098809490524081)) = box17503_7_gram1331_run8 := by decide +kernel

private theorem box17503_7_gram1331_run : box17503_7_gram1330_left.bind (run row17503Orientation.signs 12 0x409880949052408184a050a89285954393814381a0818031) = box17503_7_gram1331_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x409880949052408184a050a89285954393814381a0818031 box17503_7_gram1331_run0_eq (box17503_7_gram1331_run8_eq)

def box17503_7_gram1331 : Tree 11 := .close 12 0x409880949052408184a050a89285954393814381a0818031
private theorem box17503_7_gram1331_checked : box17503_7_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1330_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1331_run (by decide +kernel)

private def box17503_7_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1330_right.bind (run row17503Orientation.signs 8 0x409880949052408150a89285954384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1332_run0 : Option (Grid 11) := box17503_7_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1332_run0_eq : (box17503_7_gram1330_right.bind (run row17503Orientation.signs 8 0x409880949052408150a89285954384a193814381a0818031)) = box17503_7_gram1332_run0 := by decide +kernel

private def box17503_7_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1332_run0.bind (run row17503Orientation.signs 4 0x4098809490524081))).map Grid.toRows)
private def box17503_7_gram1332_run8 : Option (Grid 11) := box17503_7_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1332_run8_eq : (box17503_7_gram1332_run0.bind (run row17503Orientation.signs 4 0x4098809490524081)) = box17503_7_gram1332_run8 := by decide +kernel

private theorem box17503_7_gram1332_run : box17503_7_gram1330_right.bind (run row17503Orientation.signs 12 0x409880949052408150a89285954384a193814381a0818031) = box17503_7_gram1332_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x409880949052408150a89285954384a193814381a0818031 box17503_7_gram1332_run0_eq (box17503_7_gram1332_run8_eq)

def box17503_7_gram1332 : Tree 11 := .close 12 0x409880949052408150a89285954384a193814381a0818031
private theorem box17503_7_gram1332_checked : box17503_7_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1330_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1332_run (by decide +kernel)

def box17503_7_gram1330 : Tree 11 := .split 4 0x54a153a851a8a381 1 8 (136258057965871) box17503_7_gram1331 box17503_7_gram1332
private theorem box17503_7_gram1330_checked : box17503_7_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1329_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1330_run box17503_7_gram1330_left_eq box17503_7_gram1330_right_eq box17503_7_gram1331_checked box17503_7_gram1332_checked

private def box17503_7_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1329_right.bind (run row17503Orientation.signs 8 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a851a850a8a285918484a140a1a081a380))).map Grid.toRows)
private def box17503_7_gram1333_run0 : Option (Grid 11) := box17503_7_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1333_run0_eq : (box17503_7_gram1329_right.bind (run row17503Orientation.signs 8 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a851a850a8a285918484a140a1a081a380)) = box17503_7_gram1333_run0 := by decide +kernel

private def box17503_7_gram1333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1333_run0.bind (run row17503Orientation.signs 8 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a8))).map Grid.toRows)
private def box17503_7_gram1333_run8 : Option (Grid 11) := box17503_7_gram1333_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1333_run8_eq : (box17503_7_gram1333_run0.bind (run row17503Orientation.signs 8 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a8)) = box17503_7_gram1333_run8 := by decide +kernel

private def box17503_7_gram1333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1333_run8.bind (run row17503Orientation.signs 8 0xa041409890529243958242a0324032a84298a2859285))).map Grid.toRows)
private def box17503_7_gram1333_run16 : Option (Grid 11) := box17503_7_gram1333_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1333_run16_eq : (box17503_7_gram1333_run8.bind (run row17503Orientation.signs 8 0xa041409890529243958242a0324032a84298a2859285)) = box17503_7_gram1333_run16 := by decide +kernel

private def box17503_7_gram1333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1333_run16.bind (run row17503Orientation.signs 3 0xa04140989052))).map Grid.toRows)
private def box17503_7_gram1333_run24 : Option (Grid 11) := box17503_7_gram1333_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1333_run24_eq : (box17503_7_gram1333_run16.bind (run row17503Orientation.signs 3 0xa04140989052)) = box17503_7_gram1333_run24 := by decide +kernel

private theorem box17503_7_gram1333_run : box17503_7_gram1329_right.bind (run row17503Orientation.signs 27 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a851a850a8a285918484a140a1a081a380) = box17503_7_gram1333_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a851a850a8a285918484a140a1a081a380 box17503_7_gram1333_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a8 box17503_7_gram1333_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa041409890529243958242a0324032a84298a2859285 box17503_7_gram1333_run16_eq (box17503_7_gram1333_run24_eq)))

def box17503_7_gram1333 : Tree 11 := .close 27 0xa041409890529243958242a0324032a84298a2859285954354a19381438182a042a0431053a851a850a8a285918484a140a1a081a380
private theorem box17503_7_gram1333_checked : box17503_7_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1329_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1333_run (by decide +kernel)

def box17503_7_gram1329 : Tree 11 := .split 15 0x82a0a28582a0a28582a0a28582a050a1a25151a851a4918484a154a1a041 8 10 (-32928917759124) box17503_7_gram1330 box17503_7_gram1333
private theorem box17503_7_gram1329_checked : box17503_7_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1325_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1329_run box17503_7_gram1329_left_eq box17503_7_gram1329_right_eq box17503_7_gram1330_checked box17503_7_gram1333_checked

def box17503_7_gram1325 : Tree 11 := .split 9 0x904151a491844081518384a140a1a0818031 1 10 (159642561373885) box17503_7_gram1326 box17503_7_gram1329
private theorem box17503_7_gram1325_checked : box17503_7_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1323_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1325_run box17503_7_gram1325_left_eq box17503_7_gram1325_right_eq box17503_7_gram1326_checked box17503_7_gram1329_checked

def box17503_7_gram1323 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram1324 box17503_7_gram1325
private theorem box17503_7_gram1323_checked : box17503_7_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1322_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1323_run box17503_7_gram1323_left_eq box17503_7_gram1323_right_eq box17503_7_gram1324_checked box17503_7_gram1325_checked

private def box17503_7_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1322_right.bind (run row17503Orientation.signs 3 0x84a040a1a081))).map Grid.toRows)
private def box17503_7_gram1334_run0 : Option (Grid 11) := box17503_7_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1334_run0_eq : (box17503_7_gram1322_right.bind (run row17503Orientation.signs 3 0x84a040a1a081)) = box17503_7_gram1334_run0 := by decide +kernel

private theorem box17503_7_gram1334_run : box17503_7_gram1322_right.bind (run row17503Orientation.signs 3 0x84a040a1a081) = box17503_7_gram1334_run0 :=
  box17503_7_gram1334_run0_eq

private def box17503_7_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1334_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1334_left : Option (Grid 11) := box17503_7_gram1334_leftRows.map Grid.ofRows
private theorem box17503_7_gram1334_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1334_run0 0 0 1 8 (123978338667382) false = box17503_7_gram1334_left := by decide +kernel

private def box17503_7_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1334_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1334_right : Option (Grid 11) := box17503_7_gram1334_rightRows.map Grid.ofRows
private theorem box17503_7_gram1334_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1334_run0 0 0 1 8 (123978338667382) true = box17503_7_gram1334_right := by decide +kernel

private def box17503_7_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1334_left.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a0431091844381403184a043104381a08140818031))).map Grid.toRows)
private def box17503_7_gram1335_run0 : Option (Grid 11) := box17503_7_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1335_run0_eq : (box17503_7_gram1334_left.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a0431091844381403184a043104381a08140818031)) = box17503_7_gram1335_run0 := by decide +kernel

private def box17503_7_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1335_run0.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a043109184))).map Grid.toRows)
private def box17503_7_gram1335_run8 : Option (Grid 11) := box17503_7_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1335_run8_eq : (box17503_7_gram1335_run0.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a043109184)) = box17503_7_gram1335_run8 := by decide +kernel

private def box17503_7_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1335_run8.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a9439381))).map Grid.toRows)
private def box17503_7_gram1335_run16 : Option (Grid 11) := box17503_7_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1335_run16_eq : (box17503_7_gram1335_run8.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a9439381)) = box17503_7_gram1335_run16 := by decide +kernel

private def box17503_7_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1335_run16.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a34180418431))).map Grid.toRows)
private def box17503_7_gram1335_run24 : Option (Grid 11) := box17503_7_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1335_run24_eq : (box17503_7_gram1335_run16.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a0431070a87296918487a39781a34180418431)) = box17503_7_gram1335_run24 := by decide +kernel

private def box17503_7_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1335_run24.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a04310))).map Grid.toRows)
private def box17503_7_gram1335_run32 : Option (Grid 11) := box17503_7_gram1335_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1335_run32_eq : (box17503_7_gram1335_run24.bind (run row17503Orientation.signs 8 0x9076908460728041973184314031972184a04310)) = box17503_7_gram1335_run32 := by decide +kernel

private def box17503_7_gram1335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1335_run32.bind (run row17503Orientation.signs 2 0x90769084))).map Grid.toRows)
private def box17503_7_gram1335_run40 : Option (Grid 11) := box17503_7_gram1335_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1335_run40_eq : (box17503_7_gram1335_run32.bind (run row17503Orientation.signs 2 0x90769084)) = box17503_7_gram1335_run40 := by decide +kernel

private theorem box17503_7_gram1335_run : box17503_7_gram1334_left.bind (run row17503Orientation.signs 42 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a0431091844381403184a043104381a08140818031) = box17503_7_gram1335_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a0431091844381403184a043104381a08140818031 box17503_7_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a043109184 box17503_7_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a9439381 box17503_7_gram1335_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9076908460728041973184314031972184a0431070a87296918487a39781a34180418431 box17503_7_gram1335_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9076908460728041973184314031972184a04310 box17503_7_gram1335_run32_eq (box17503_7_gram1335_run40_eq)))))

def box17503_7_gram1335 : Tree 11 := .close 42 0x9076908460728041973184314031972184a0431070a87296918487a39781a3418041843192314031431093a8918487a3a94393814381a941a3419041403184a0431091844381403184a043104381a08140818031
private theorem box17503_7_gram1335_checked : box17503_7_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1334_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1335_run (by decide +kernel)

private def box17503_7_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1334_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_7_gram1336_run0 : Option (Grid 11) := box17503_7_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1336_run0_eq : (box17503_7_gram1334_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_7_gram1336_run0 := by decide +kernel

private theorem box17503_7_gram1336_run : box17503_7_gram1334_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_7_gram1336_run0 :=
  box17503_7_gram1336_run0_eq

private def box17503_7_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1336_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1336_left : Option (Grid 11) := box17503_7_gram1336_leftRows.map Grid.ofRows
private theorem box17503_7_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1336_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1336_left := by decide +kernel

private def box17503_7_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1336_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1336_right : Option (Grid 11) := box17503_7_gram1336_rightRows.map Grid.ofRows
private theorem box17503_7_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1336_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1336_right := by decide +kernel

private def box17503_7_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1336_left.bind (run row17503Orientation.signs 8 0x82a0431093814381a25151a4918484a054a051a850a840a1a081))).map Grid.toRows)
private def box17503_7_gram1337_run0 : Option (Grid 11) := box17503_7_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1337_run0_eq : (box17503_7_gram1336_left.bind (run row17503Orientation.signs 8 0x82a0431093814381a25151a4918484a054a051a850a840a1a081)) = box17503_7_gram1337_run0 := by decide +kernel

private def box17503_7_gram1337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1337_run0.bind (run row17503Orientation.signs 5 0x82a0431093814381a251))).map Grid.toRows)
private def box17503_7_gram1337_run8 : Option (Grid 11) := box17503_7_gram1337_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1337_run8_eq : (box17503_7_gram1337_run0.bind (run row17503Orientation.signs 5 0x82a0431093814381a251)) = box17503_7_gram1337_run8 := by decide +kernel

private theorem box17503_7_gram1337_run : box17503_7_gram1336_left.bind (run row17503Orientation.signs 13 0x82a0431093814381a25151a4918484a054a051a850a840a1a081) = box17503_7_gram1337_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0431093814381a25151a4918484a054a051a850a840a1a081 box17503_7_gram1337_run0_eq (box17503_7_gram1337_run8_eq)

private def box17503_7_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1337_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1337_left : Option (Grid 11) := box17503_7_gram1337_leftRows.map Grid.ofRows
private theorem box17503_7_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1337_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1337_left := by decide +kernel

private def box17503_7_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1337_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1337_right : Option (Grid 11) := box17503_7_gram1337_rightRows.map Grid.ofRows
private theorem box17503_7_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1337_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1337_right := by decide +kernel

private def box17503_7_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1337_left.bind (run row17503Orientation.signs 8 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285923182a042a032a8a28582a0a285a381))).map Grid.toRows)
private def box17503_7_gram1338_run0 : Option (Grid 11) := box17503_7_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1338_run0_eq : (box17503_7_gram1337_left.bind (run row17503Orientation.signs 8 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285923182a042a032a8a28582a0a285a381)) = box17503_7_gram1338_run0 := by decide +kernel

private def box17503_7_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1338_run0.bind (run row17503Orientation.signs 8 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285))).map Grid.toRows)
private def box17503_7_gram1338_run8 : Option (Grid 11) := box17503_7_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1338_run8_eq : (box17503_7_gram1338_run0.bind (run row17503Orientation.signs 8 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285)) = box17503_7_gram1338_run8 := by decide +kernel

private def box17503_7_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1338_run8.bind (run row17503Orientation.signs 8 0x943242a1329192319321432121303210a28521a4))).map Grid.toRows)
private def box17503_7_gram1338_run16 : Option (Grid 11) := box17503_7_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1338_run16_eq : (box17503_7_gram1338_run8.bind (run row17503Orientation.signs 8 0x943242a1329192319321432121303210a28521a4)) = box17503_7_gram1338_run16 := by decide +kernel

private def box17503_7_gram1338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1338_run16.bind (run row17503Orientation.signs 2 0x943242a1))).map Grid.toRows)
private def box17503_7_gram1338_run24 : Option (Grid 11) := box17503_7_gram1338_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1338_run24_eq : (box17503_7_gram1338_run16.bind (run row17503Orientation.signs 2 0x943242a1)) = box17503_7_gram1338_run24 := by decide +kernel

private theorem box17503_7_gram1338_run : box17503_7_gram1337_left.bind (run row17503Orientation.signs 26 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285923182a042a032a8a28582a0a285a381) = box17503_7_gram1338_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285923182a042a032a8a28582a0a285a381 box17503_7_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285 box17503_7_gram1338_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x943242a1329192319321432121303210a28521a4 box17503_7_gram1338_run16_eq (box17503_7_gram1338_run24_eq)))

def box17503_7_gram1338 : Tree 11 := .close 26 0x943242a1329192319321432121303210a28521a44293923182a042a021a032404298a285923182a042a032a8a28582a0a285a381
private theorem box17503_7_gram1338_checked : box17503_7_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1337_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1338_run (by decide +kernel)

private def box17503_7_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1337_right.bind (run row17503Orientation.signs 8 0x9321213032102193938132a0213032109184a25184a021a0a38051a8a285a081))).map Grid.toRows)
private def box17503_7_gram1339_run0 : Option (Grid 11) := box17503_7_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1339_run0_eq : (box17503_7_gram1337_right.bind (run row17503Orientation.signs 8 0x9321213032102193938132a0213032109184a25184a021a0a38051a8a285a081)) = box17503_7_gram1339_run0 := by decide +kernel

private def box17503_7_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1339_run0.bind (run row17503Orientation.signs 8 0x9321213032102193938132a021303210))).map Grid.toRows)
private def box17503_7_gram1339_run8 : Option (Grid 11) := box17503_7_gram1339_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1339_run8_eq : (box17503_7_gram1339_run0.bind (run row17503Orientation.signs 8 0x9321213032102193938132a021303210)) = box17503_7_gram1339_run8 := by decide +kernel

private theorem box17503_7_gram1339_run : box17503_7_gram1337_right.bind (run row17503Orientation.signs 16 0x9321213032102193938132a0213032109184a25184a021a0a38051a8a285a081) = box17503_7_gram1339_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9321213032102193938132a0213032109184a25184a021a0a38051a8a285a081 box17503_7_gram1339_run0_eq (box17503_7_gram1339_run8_eq)

def box17503_7_gram1339 : Tree 11 := .close 16 0x9321213032102193938132a0213032109184a25184a021a0a38051a8a285a081
private theorem box17503_7_gram1339_checked : box17503_7_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1337_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1339_run (by decide +kernel)

def box17503_7_gram1337 : Tree 11 := .split 13 0x82a0431093814381a25151a4918484a054a051a850a840a1a081 8 10 (-7586189036171) box17503_7_gram1338 box17503_7_gram1339
private theorem box17503_7_gram1337_checked : box17503_7_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1336_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1337_run box17503_7_gram1337_left_eq box17503_7_gram1337_right_eq box17503_7_gram1338_checked box17503_7_gram1339_checked

private def box17503_7_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1336_right.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a1938151a4918454a1438184a0431051a840a1a041))).map Grid.toRows)
private def box17503_7_gram1340_run0 : Option (Grid 11) := box17503_7_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1340_run0_eq : (box17503_7_gram1336_right.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a1938151a4918454a1438184a0431051a840a1a041)) = box17503_7_gram1340_run0 := by decide +kernel

private def box17503_7_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1340_run0.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a1938151a4))).map Grid.toRows)
private def box17503_7_gram1340_run8 : Option (Grid 11) := box17503_7_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1340_run8_eq : (box17503_7_gram1340_run0.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a1938151a4)) = box17503_7_gram1340_run8 := by decide +kernel

private theorem box17503_7_gram1340_run : box17503_7_gram1336_right.bind (run row17503Orientation.signs 16 0x82a0a25151a454a151a454a1938151a4918454a1438184a0431051a840a1a041) = box17503_7_gram1340_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a25151a454a151a454a1938151a4918454a1438184a0431051a840a1a041 box17503_7_gram1340_run0_eq (box17503_7_gram1340_run8_eq)

private def box17503_7_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1340_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1340_left : Option (Grid 11) := box17503_7_gram1340_leftRows.map Grid.ofRows
private theorem box17503_7_gram1340_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1340_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1340_left := by decide +kernel

private def box17503_7_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1340_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1340_right : Option (Grid 11) := box17503_7_gram1340_rightRows.map Grid.ofRows
private theorem box17503_7_gram1340_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1340_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1340_right := by decide +kernel

private def box17503_7_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1340_left.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8a28554a150a182a051a8a285a981a381))).map Grid.toRows)
private def box17503_7_gram1341_run0 : Option (Grid 11) := box17503_7_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1341_run0_eq : (box17503_7_gram1340_left.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8a28554a150a182a051a8a285a981a381)) = box17503_7_gram1341_run0 := by decide +kernel

private def box17503_7_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1341_run0.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8))).map Grid.toRows)
private def box17503_7_gram1341_run8 : Option (Grid 11) := box17503_7_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1341_run8_eq : (box17503_7_gram1341_run0.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8)) = box17503_7_gram1341_run8 := by decide +kernel

private def box17503_7_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1341_run8.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a0))).map Grid.toRows)
private def box17503_7_gram1341_run16 : Option (Grid 11) := box17503_7_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1341_run16_eq : (box17503_7_gram1341_run8.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a0)) = box17503_7_gram1341_run16 := by decide +kernel

private def box17503_7_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1341_run16.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298))).map Grid.toRows)
private def box17503_7_gram1341_run24 : Option (Grid 11) := box17503_7_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1341_run24_eq : (box17503_7_gram1341_run16.bind (run row17503Orientation.signs 8 0x409880949062905250426032923121a032404298)) = box17503_7_gram1341_run24 := by decide +kernel

private def box17503_7_gram1341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1341_run24.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_7_gram1341_run32 : Option (Grid 11) := box17503_7_gram1341_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1341_run32_eq : (box17503_7_gram1341_run24.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_7_gram1341_run32 := by decide +kernel

private theorem box17503_7_gram1341_run : box17503_7_gram1340_left.bind (run row17503Orientation.signs 34 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8a28554a150a182a051a8a285a981a381) = box17503_7_gram1341_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8a28554a150a182a051a8a285a981a381 box17503_7_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8 box17503_7_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a0 box17503_7_gram1341_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x409880949062905250426032923121a032404298 box17503_7_gram1341_run24_eq (box17503_7_gram1341_run32_eq))))

def box17503_7_gram1341 : Tree 11 := .close 34 0x409880949062905250426032923121a032404298a28591a4a9829582923182a042a021a032404298a285923182a042a032a050a8a28554a150a182a051a8a285a981a381
private theorem box17503_7_gram1341_checked : box17503_7_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1340_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1341_run (by decide +kernel)

private def box17503_7_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1340_right.bind (run row17503Orientation.signs 8 0x90626032923190313210219332a093a83285a943a981938182a053a89184a25184a0a380431051a8a28540a1a081))).map Grid.toRows)
private def box17503_7_gram1342_run0 : Option (Grid 11) := box17503_7_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1342_run0_eq : (box17503_7_gram1340_right.bind (run row17503Orientation.signs 8 0x90626032923190313210219332a093a83285a943a981938182a053a89184a25184a0a380431051a8a28540a1a081)) = box17503_7_gram1342_run0 := by decide +kernel

private def box17503_7_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1342_run0.bind (run row17503Orientation.signs 8 0x90626032923190313210219332a093a83285a943a981938182a053a89184))).map Grid.toRows)
private def box17503_7_gram1342_run8 : Option (Grid 11) := box17503_7_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1342_run8_eq : (box17503_7_gram1342_run0.bind (run row17503Orientation.signs 8 0x90626032923190313210219332a093a83285a943a981938182a053a89184)) = box17503_7_gram1342_run8 := by decide +kernel

private def box17503_7_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1342_run8.bind (run row17503Orientation.signs 7 0x90626032923190313210219332a0))).map Grid.toRows)
private def box17503_7_gram1342_run16 : Option (Grid 11) := box17503_7_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1342_run16_eq : (box17503_7_gram1342_run8.bind (run row17503Orientation.signs 7 0x90626032923190313210219332a0)) = box17503_7_gram1342_run16 := by decide +kernel

private theorem box17503_7_gram1342_run : box17503_7_gram1340_right.bind (run row17503Orientation.signs 23 0x90626032923190313210219332a093a83285a943a981938182a053a89184a25184a0a380431051a8a28540a1a081) = box17503_7_gram1342_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90626032923190313210219332a093a83285a943a981938182a053a89184a25184a0a380431051a8a28540a1a081 box17503_7_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90626032923190313210219332a093a83285a943a981938182a053a89184 box17503_7_gram1342_run8_eq (box17503_7_gram1342_run16_eq))

def box17503_7_gram1342 : Tree 11 := .close 23 0x90626032923190313210219332a093a83285a943a981938182a053a89184a25184a0a380431051a8a28540a1a081
private theorem box17503_7_gram1342_checked : box17503_7_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1340_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1342_run (by decide +kernel)

def box17503_7_gram1340 : Tree 11 := .split 16 0x82a0a25151a454a151a454a1938151a4918454a1438184a0431051a840a1a041 8 10 (-7586189036171) box17503_7_gram1341 box17503_7_gram1342
private theorem box17503_7_gram1340_checked : box17503_7_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1340_run box17503_7_gram1340_left_eq box17503_7_gram1340_right_eq box17503_7_gram1341_checked box17503_7_gram1342_checked

def box17503_7_gram1336 : Tree 11 := .split 2 0xa0818031 1 10 (159642561373885) box17503_7_gram1337 box17503_7_gram1340
private theorem box17503_7_gram1336_checked : box17503_7_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1334_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1336_run box17503_7_gram1336_left_eq box17503_7_gram1336_right_eq box17503_7_gram1337_checked box17503_7_gram1340_checked

def box17503_7_gram1334 : Tree 11 := .split 3 0x84a040a1a081 1 8 (123978338667382) box17503_7_gram1335 box17503_7_gram1336
private theorem box17503_7_gram1334_checked : box17503_7_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1322_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1334_run box17503_7_gram1334_left_eq box17503_7_gram1334_right_eq box17503_7_gram1335_checked box17503_7_gram1336_checked

def box17503_7_gram1322 : Tree 11 := .split 0 0x0 8 10 (-20257553397647) box17503_7_gram1323 box17503_7_gram1334
theorem box17503_7_gram1322_checked : box17503_7_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1321_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1322_run box17503_7_gram1322_left_eq box17503_7_gram1322_right_eq box17503_7_gram1323_checked box17503_7_gram1334_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
