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
private def box17503_7_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1321_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram1343_run0 : Option (Grid 11) := box17503_7_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1343_run0_eq : (box17503_7_gram1321_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram1343_run0 := by decide +kernel

private theorem box17503_7_gram1343_run : box17503_7_gram1321_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram1343_run0 :=
  box17503_7_gram1343_run0_eq

private def box17503_7_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1343_run0 0 0 8 10 (-20257553397647) false).map Grid.toRows)
private def box17503_7_gram1343_left : Option (Grid 11) := box17503_7_gram1343_leftRows.map Grid.ofRows
private theorem box17503_7_gram1343_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1343_run0 0 0 8 10 (-20257553397647) false = box17503_7_gram1343_left := by decide +kernel

private def box17503_7_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1343_run0 0 0 8 10 (-20257553397647) true).map Grid.toRows)
private def box17503_7_gram1343_right : Option (Grid 11) := box17503_7_gram1343_rightRows.map Grid.ofRows
private theorem box17503_7_gram1343_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1343_run0 0 0 8 10 (-20257553397647) true = box17503_7_gram1343_right := by decide +kernel

private theorem box17503_7_gram1344_run : box17503_7_gram1343_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1343_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1343_left

private def box17503_7_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1343_left 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1344_left : Option (Grid 11) := box17503_7_gram1344_leftRows.map Grid.ofRows
private theorem box17503_7_gram1344_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1343_left 0 0 1 8 (123978338667382) false = box17503_7_gram1344_left := by decide +kernel

private def box17503_7_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1343_left 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1344_right : Option (Grid 11) := box17503_7_gram1344_rightRows.map Grid.ofRows
private theorem box17503_7_gram1344_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1343_left 0 0 1 8 (123978338667382) true = box17503_7_gram1344_right := by decide +kernel

private def box17503_7_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1344_left.bind (run row17503Orientation.signs 8 0x9285958050a850a290813280a28582a0a285904182a0a2859184408184a082a0a08140818031))).map Grid.toRows)
private def box17503_7_gram1345_run0 : Option (Grid 11) := box17503_7_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1345_run0_eq : (box17503_7_gram1344_left.bind (run row17503Orientation.signs 8 0x9285958050a850a290813280a28582a0a285904182a0a2859184408184a082a0a08140818031)) = box17503_7_gram1345_run0 := by decide +kernel

private def box17503_7_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1345_run0.bind (run row17503Orientation.signs 8 0x9285958050a850a290813280a28582a0a285904182a0))).map Grid.toRows)
private def box17503_7_gram1345_run8 : Option (Grid 11) := box17503_7_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1345_run8_eq : (box17503_7_gram1345_run0.bind (run row17503Orientation.signs 8 0x9285958050a850a290813280a28582a0a285904182a0)) = box17503_7_gram1345_run8 := by decide +kernel

private def box17503_7_gram1345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1345_run8.bind (run row17503Orientation.signs 3 0x9285958050a8))).map Grid.toRows)
private def box17503_7_gram1345_run16 : Option (Grid 11) := box17503_7_gram1345_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1345_run16_eq : (box17503_7_gram1345_run8.bind (run row17503Orientation.signs 3 0x9285958050a8)) = box17503_7_gram1345_run16 := by decide +kernel

private theorem box17503_7_gram1345_run : box17503_7_gram1344_left.bind (run row17503Orientation.signs 19 0x9285958050a850a290813280a28582a0a285904182a0a2859184408184a082a0a08140818031) = box17503_7_gram1345_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9285958050a850a290813280a28582a0a285904182a0a2859184408184a082a0a08140818031 box17503_7_gram1345_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9285958050a850a290813280a28582a0a285904182a0 box17503_7_gram1345_run8_eq (box17503_7_gram1345_run16_eq))

private def box17503_7_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1345_run16 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1345_left : Option (Grid 11) := box17503_7_gram1345_leftRows.map Grid.ofRows
private theorem box17503_7_gram1345_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1345_run16 0 0 1 10 (184985290096838) false = box17503_7_gram1345_left := by decide +kernel

private def box17503_7_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1345_run16 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1345_right : Option (Grid 11) := box17503_7_gram1345_rightRows.map Grid.ofRows
private theorem box17503_7_gram1345_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1345_run16 0 0 1 10 (184985290096838) true = box17503_7_gram1345_right := by decide +kernel

private def box17503_7_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1345_left.bind (run row17503Orientation.signs 8 0x91839342923142a021a0a24032404298a28591849381438184a082a042a0431040a1a081))).map Grid.toRows)
private def box17503_7_gram1346_run0 : Option (Grid 11) := box17503_7_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1346_run0_eq : (box17503_7_gram1345_left.bind (run row17503Orientation.signs 8 0x91839342923142a021a0a24032404298a28591849381438184a082a042a0431040a1a081)) = box17503_7_gram1346_run0 := by decide +kernel

private def box17503_7_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1346_run0.bind (run row17503Orientation.signs 8 0x91839342923142a021a0a24032404298a2859184))).map Grid.toRows)
private def box17503_7_gram1346_run8 : Option (Grid 11) := box17503_7_gram1346_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1346_run8_eq : (box17503_7_gram1346_run0.bind (run row17503Orientation.signs 8 0x91839342923142a021a0a24032404298a2859184)) = box17503_7_gram1346_run8 := by decide +kernel

private def box17503_7_gram1346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1346_run8.bind (run row17503Orientation.signs 2 0x91839342))).map Grid.toRows)
private def box17503_7_gram1346_run16 : Option (Grid 11) := box17503_7_gram1346_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1346_run16_eq : (box17503_7_gram1346_run8.bind (run row17503Orientation.signs 2 0x91839342)) = box17503_7_gram1346_run16 := by decide +kernel

private theorem box17503_7_gram1346_run : box17503_7_gram1345_left.bind (run row17503Orientation.signs 18 0x91839342923142a021a0a24032404298a28591849381438184a082a042a0431040a1a081) = box17503_7_gram1346_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91839342923142a021a0a24032404298a28591849381438184a082a042a0431040a1a081 box17503_7_gram1346_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91839342923142a021a0a24032404298a2859184 box17503_7_gram1346_run8_eq (box17503_7_gram1346_run16_eq))

def box17503_7_gram1346 : Tree 11 := .close 18 0x91839342923142a021a0a24032404298a28591849381438184a082a042a0431040a1a081
private theorem box17503_7_gram1346_checked : box17503_7_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1345_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1346_run (by decide +kernel)

private def box17503_7_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1345_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184438184a082a042a0431050a840a1a041))).map Grid.toRows)
private def box17503_7_gram1347_run0 : Option (Grid 11) := box17503_7_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1347_run0_eq : (box17503_7_gram1345_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184438184a082a042a0431050a840a1a041)) = box17503_7_gram1347_run0 := by decide +kernel

private def box17503_7_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1347_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184))).map Grid.toRows)
private def box17503_7_gram1347_run8 : Option (Grid 11) := box17503_7_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1347_run8_eq : (box17503_7_gram1347_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184)) = box17503_7_gram1347_run8 := by decide +kernel

private def box17503_7_gram1347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1347_run8.bind (run row17503Orientation.signs 8 0x90a2905292a19081a941a980918090529243))).map Grid.toRows)
private def box17503_7_gram1347_run16 : Option (Grid 11) := box17503_7_gram1347_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1347_run16_eq : (box17503_7_gram1347_run8.bind (run row17503Orientation.signs 8 0x90a2905292a19081a941a980918090529243)) = box17503_7_gram1347_run16 := by decide +kernel

private def box17503_7_gram1347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1347_run16.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_7_gram1347_run24 : Option (Grid 11) := box17503_7_gram1347_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1347_run24_eq : (box17503_7_gram1347_run16.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_7_gram1347_run24 := by decide +kernel

private theorem box17503_7_gram1347_run : box17503_7_gram1345_right.bind (run row17503Orientation.signs 25 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184438184a082a042a0431050a840a1a041) = box17503_7_gram1347_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184438184a082a042a0431050a840a1a041 box17503_7_gram1347_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184 box17503_7_gram1347_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2905292a19081a941a980918090529243 box17503_7_gram1347_run16_eq (box17503_7_gram1347_run24_eq)))

def box17503_7_gram1347 : Tree 11 := .close 25 0x90a2905292a19081a941a980918090529243938142a021a0958032404298a2859184438184a082a042a0431050a840a1a041
private theorem box17503_7_gram1347_checked : box17503_7_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1345_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1347_run (by decide +kernel)

def box17503_7_gram1345 : Tree 11 := .split 19 0x9285958050a850a290813280a28582a0a285904182a0a2859184408184a082a0a08140818031 1 10 (184985290096838) box17503_7_gram1346 box17503_7_gram1347
private theorem box17503_7_gram1345_checked : box17503_7_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1344_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1345_run box17503_7_gram1345_left_eq box17503_7_gram1345_right_eq box17503_7_gram1346_checked box17503_7_gram1347_checked

private def box17503_7_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1344_right.bind (run row17503Orientation.signs 4 0x51a484a0a0818031))).map Grid.toRows)
private def box17503_7_gram1348_run0 : Option (Grid 11) := box17503_7_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1348_run0_eq : (box17503_7_gram1344_right.bind (run row17503Orientation.signs 4 0x51a484a0a0818031)) = box17503_7_gram1348_run0 := by decide +kernel

private theorem box17503_7_gram1348_run : box17503_7_gram1344_right.bind (run row17503Orientation.signs 4 0x51a484a0a0818031) = box17503_7_gram1348_run0 :=
  box17503_7_gram1348_run0_eq

private def box17503_7_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1348_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1348_left : Option (Grid 11) := box17503_7_gram1348_leftRows.map Grid.ofRows
private theorem box17503_7_gram1348_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1348_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1348_left := by decide +kernel

private def box17503_7_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1348_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1348_right : Option (Grid 11) := box17503_7_gram1348_rightRows.map Grid.ofRows
private theorem box17503_7_gram1348_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1348_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1348_right := by decide +kernel

private def box17503_7_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1348_left.bind (run row17503Orientation.signs 6 0x904151a450a454a140a1a081))).map Grid.toRows)
private def box17503_7_gram1349_run0 : Option (Grid 11) := box17503_7_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1349_run0_eq : (box17503_7_gram1348_left.bind (run row17503Orientation.signs 6 0x904151a450a454a140a1a081)) = box17503_7_gram1349_run0 := by decide +kernel

private theorem box17503_7_gram1349_run : box17503_7_gram1348_left.bind (run row17503Orientation.signs 6 0x904151a450a454a140a1a081) = box17503_7_gram1349_run0 :=
  box17503_7_gram1349_run0_eq

private def box17503_7_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1349_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1349_left : Option (Grid 11) := box17503_7_gram1349_leftRows.map Grid.ofRows
private theorem box17503_7_gram1349_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1349_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1349_left := by decide +kernel

private def box17503_7_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1349_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1349_right : Option (Grid 11) := box17503_7_gram1349_rightRows.map Grid.ofRows
private theorem box17503_7_gram1349_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1349_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1349_right := by decide +kernel

private def box17503_7_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1349_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_7_gram1350_run0 : Option (Grid 11) := box17503_7_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1350_run0_eq : (box17503_7_gram1349_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_7_gram1350_run0 := by decide +kernel

private theorem box17503_7_gram1350_run : box17503_7_gram1349_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_7_gram1350_run0 :=
  box17503_7_gram1350_run0_eq

private def box17503_7_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1350_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1350_left : Option (Grid 11) := box17503_7_gram1350_leftRows.map Grid.ofRows
private theorem box17503_7_gram1350_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1350_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1350_left := by decide +kernel

private def box17503_7_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1350_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1350_right : Option (Grid 11) := box17503_7_gram1350_rightRows.map Grid.ofRows
private theorem box17503_7_gram1350_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1350_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1350_right := by decide +kernel

private def box17503_7_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1350_left.bind (run row17503Orientation.signs 8 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a053a851a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1351_run0 : Option (Grid 11) := box17503_7_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1351_run0_eq : (box17503_7_gram1350_left.bind (run row17503Orientation.signs 8 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a053a851a8918484a140a1a381a0818031)) = box17503_7_gram1351_run0 := by decide +kernel

private def box17503_7_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1351_run0.bind (run row17503Orientation.signs 8 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a0))).map Grid.toRows)
private def box17503_7_gram1351_run8 : Option (Grid 11) := box17503_7_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1351_run8_eq : (box17503_7_gram1351_run0.bind (run row17503Orientation.signs 8 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a0)) = box17503_7_gram1351_run8 := by decide +kernel

private def box17503_7_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1351_run8.bind (run row17503Orientation.signs 8 0x934242a143213240213032a993a832a84298a2859285))).map Grid.toRows)
private def box17503_7_gram1351_run16 : Option (Grid 11) := box17503_7_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1351_run16_eq : (box17503_7_gram1351_run8.bind (run row17503Orientation.signs 8 0x934242a143213240213032a993a832a84298a2859285)) = box17503_7_gram1351_run16 := by decide +kernel

private def box17503_7_gram1351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1351_run16.bind (run row17503Orientation.signs 3 0x934242a14321))).map Grid.toRows)
private def box17503_7_gram1351_run24 : Option (Grid 11) := box17503_7_gram1351_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1351_run24_eq : (box17503_7_gram1351_run16.bind (run row17503Orientation.signs 3 0x934242a14321)) = box17503_7_gram1351_run24 := by decide +kernel

private theorem box17503_7_gram1351_run : box17503_7_gram1350_left.bind (run row17503Orientation.signs 27 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a053a851a8918484a140a1a381a0818031) = box17503_7_gram1351_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a053a851a8918484a140a1a381a0818031 box17503_7_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a0 box17503_7_gram1351_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a143213240213032a993a832a84298a2859285 box17503_7_gram1351_run16_eq (box17503_7_gram1351_run24_eq)))

def box17503_7_gram1351 : Tree 11 := .close 27 0x934242a143213240213032a993a832a84298a2859285a943954354a1a9819381438182a042a053a851a8918484a140a1a381a0818031
private theorem box17503_7_gram1351_checked : box17503_7_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1350_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1351_run (by decide +kernel)

private def box17503_7_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1350_right.bind (run row17503Orientation.signs 8 0x8094905292a892a3a943954354a1a9819381408182a0328053a850a8918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1352_run0 : Option (Grid 11) := box17503_7_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1352_run0_eq : (box17503_7_gram1350_right.bind (run row17503Orientation.signs 8 0x8094905292a892a3a943954354a1a9819381408182a0328053a850a8918484a1a3814381a0818031)) = box17503_7_gram1352_run0 := by decide +kernel

private def box17503_7_gram1352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1352_run0.bind (run row17503Orientation.signs 8 0x8094905292a892a3a943954354a1a9819381408182a03280))).map Grid.toRows)
private def box17503_7_gram1352_run8 : Option (Grid 11) := box17503_7_gram1352_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1352_run8_eq : (box17503_7_gram1352_run0.bind (run row17503Orientation.signs 8 0x8094905292a892a3a943954354a1a9819381408182a03280)) = box17503_7_gram1352_run8 := by decide +kernel

private def box17503_7_gram1352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1352_run8.bind (run row17503Orientation.signs 4 0x8094905292a892a3))).map Grid.toRows)
private def box17503_7_gram1352_run16 : Option (Grid 11) := box17503_7_gram1352_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1352_run16_eq : (box17503_7_gram1352_run8.bind (run row17503Orientation.signs 4 0x8094905292a892a3)) = box17503_7_gram1352_run16 := by decide +kernel

private theorem box17503_7_gram1352_run : box17503_7_gram1350_right.bind (run row17503Orientation.signs 20 0x8094905292a892a3a943954354a1a9819381408182a0328053a850a8918484a1a3814381a0818031) = box17503_7_gram1352_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a892a3a943954354a1a9819381408182a0328053a850a8918484a1a3814381a0818031 box17503_7_gram1352_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a892a3a943954354a1a9819381408182a03280 box17503_7_gram1352_run8_eq (box17503_7_gram1352_run16_eq))

def box17503_7_gram1352 : Tree 11 := .close 20 0x8094905292a892a3a943954354a1a9819381408182a0328053a850a8918484a1a3814381a0818031
private theorem box17503_7_gram1352_checked : box17503_7_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1350_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1352_run (by decide +kernel)

def box17503_7_gram1350 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (136258057965871) box17503_7_gram1351 box17503_7_gram1352
private theorem box17503_7_gram1350_checked : box17503_7_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1349_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1350_run box17503_7_gram1350_left_eq box17503_7_gram1350_right_eq box17503_7_gram1351_checked box17503_7_gram1352_checked

private def box17503_7_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1349_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a050a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram1353_run0 : Option (Grid 11) := box17503_7_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1353_run0_eq : (box17503_7_gram1349_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a050a1a25151a8918484a1a081)) = box17503_7_gram1353_run0 := by decide +kernel

private def box17503_7_gram1353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1353_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_7_gram1353_run8 : Option (Grid 11) := box17503_7_gram1353_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1353_run8_eq : (box17503_7_gram1353_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_7_gram1353_run8 := by decide +kernel

private theorem box17503_7_gram1353_run : box17503_7_gram1349_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a050a1a25151a8918484a1a081) = box17503_7_gram1353_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a050a1a25151a8918484a1a081 box17503_7_gram1353_run0_eq (box17503_7_gram1353_run8_eq)

private def box17503_7_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1353_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1353_left : Option (Grid 11) := box17503_7_gram1353_leftRows.map Grid.ofRows
private theorem box17503_7_gram1353_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1353_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1353_left := by decide +kernel

private def box17503_7_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1353_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1353_right : Option (Grid 11) := box17503_7_gram1353_rightRows.map Grid.ofRows
private theorem box17503_7_gram1353_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1353_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1353_right := by decide +kernel

private def box17503_7_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1353_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a98182a09184a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1354_run0 : Option (Grid 11) := box17503_7_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1354_run0_eq : (box17503_7_gram1353_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943a98182a09184a38193814381a0818031)) = box17503_7_gram1354_run0 := by decide +kernel

private def box17503_7_gram1354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1354_run0.bind (run row17503Orientation.signs 6 0x82a992a8a298a28592a3a943))).map Grid.toRows)
private def box17503_7_gram1354_run8 : Option (Grid 11) := box17503_7_gram1354_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1354_run8_eq : (box17503_7_gram1354_run0.bind (run row17503Orientation.signs 6 0x82a992a8a298a28592a3a943)) = box17503_7_gram1354_run8 := by decide +kernel

private theorem box17503_7_gram1354_run : box17503_7_gram1353_left.bind (run row17503Orientation.signs 14 0x82a992a8a298a28592a3a943a98182a09184a38193814381a0818031) = box17503_7_gram1354_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a992a8a298a28592a3a943a98182a09184a38193814381a0818031 box17503_7_gram1354_run0_eq (box17503_7_gram1354_run8_eq)

def box17503_7_gram1354 : Tree 11 := .close 14 0x82a992a8a298a28592a3a943a98182a09184a38193814381a0818031
private theorem box17503_7_gram1354_checked : box17503_7_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1353_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1354_run (by decide +kernel)

private def box17503_7_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1353_right.bind (run row17503Orientation.signs 8 0x9052958092a890a850a892a3a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1355_run0 : Option (Grid 11) := box17503_7_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1355_run0_eq : (box17503_7_gram1353_right.bind (run row17503Orientation.signs 8 0x9052958092a890a850a892a3a943a981a38193814381a0818031)) = box17503_7_gram1355_run0 := by decide +kernel

private def box17503_7_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1355_run0.bind (run row17503Orientation.signs 5 0x9052958092a890a850a8))).map Grid.toRows)
private def box17503_7_gram1355_run8 : Option (Grid 11) := box17503_7_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1355_run8_eq : (box17503_7_gram1355_run0.bind (run row17503Orientation.signs 5 0x9052958092a890a850a8)) = box17503_7_gram1355_run8 := by decide +kernel

private theorem box17503_7_gram1355_run : box17503_7_gram1353_right.bind (run row17503Orientation.signs 13 0x9052958092a890a850a892a3a943a981a38193814381a0818031) = box17503_7_gram1355_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9052958092a890a850a892a3a943a981a38193814381a0818031 box17503_7_gram1355_run0_eq (box17503_7_gram1355_run8_eq)

def box17503_7_gram1355 : Tree 11 := .close 13 0x9052958092a890a850a892a3a943a981a38193814381a0818031
private theorem box17503_7_gram1355_checked : box17503_7_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1353_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1355_run (by decide +kernel)

def box17503_7_gram1353 : Tree 11 := .split 10 0xa28582a0a28582a050a1a25151a8918484a1a081 1 8 (136258057965871) box17503_7_gram1354 box17503_7_gram1355
private theorem box17503_7_gram1353_checked : box17503_7_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1349_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1353_run box17503_7_gram1353_left_eq box17503_7_gram1353_right_eq box17503_7_gram1354_checked box17503_7_gram1355_checked

def box17503_7_gram1349 : Tree 11 := .split 6 0x904151a450a454a140a1a081 8 10 (-32928917759124) box17503_7_gram1350 box17503_7_gram1353
private theorem box17503_7_gram1349_checked : box17503_7_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1348_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1349_run box17503_7_gram1349_left_eq box17503_7_gram1349_right_eq box17503_7_gram1350_checked box17503_7_gram1353_checked

private def box17503_7_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1348_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram1356_run0 : Option (Grid 11) := box17503_7_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1356_run0_eq : (box17503_7_gram1348_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram1356_run0 := by decide +kernel

private theorem box17503_7_gram1356_run : box17503_7_gram1348_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram1356_run0 :=
  box17503_7_gram1356_run0_eq

private def box17503_7_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1356_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1356_left : Option (Grid 11) := box17503_7_gram1356_leftRows.map Grid.ofRows
private theorem box17503_7_gram1356_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1356_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1356_left := by decide +kernel

private def box17503_7_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1356_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1356_right : Option (Grid 11) := box17503_7_gram1356_rightRows.map Grid.ofRows
private theorem box17503_7_gram1356_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1356_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1356_right := by decide +kernel

private def box17503_7_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1356_left.bind (run row17503Orientation.signs 4 0x50a151a454a151a8))).map Grid.toRows)
private def box17503_7_gram1357_run0 : Option (Grid 11) := box17503_7_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1357_run0_eq : (box17503_7_gram1356_left.bind (run row17503Orientation.signs 4 0x50a151a454a151a8)) = box17503_7_gram1357_run0 := by decide +kernel

private theorem box17503_7_gram1357_run : box17503_7_gram1356_left.bind (run row17503Orientation.signs 4 0x50a151a454a151a8) = box17503_7_gram1357_run0 :=
  box17503_7_gram1357_run0_eq

private def box17503_7_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1357_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1357_left : Option (Grid 11) := box17503_7_gram1357_leftRows.map Grid.ofRows
private theorem box17503_7_gram1357_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1357_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1357_left := by decide +kernel

private def box17503_7_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1357_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1357_right : Option (Grid 11) := box17503_7_gram1357_rightRows.map Grid.ofRows
private theorem box17503_7_gram1357_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1357_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1357_right := by decide +kernel

private def box17503_7_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1357_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1358_run0 : Option (Grid 11) := box17503_7_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1358_run0_eq : (box17503_7_gram1357_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a851a850a8918484a1a3819381a0818031)) = box17503_7_gram1358_run0 := by decide +kernel

private def box17503_7_gram1358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1358_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a8))).map Grid.toRows)
private def box17503_7_gram1358_run8 : Option (Grid 11) := box17503_7_gram1358_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1358_run8_eq : (box17503_7_gram1358_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a8)) = box17503_7_gram1358_run8 := by decide +kernel

private def box17503_7_gram1358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1358_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a943))).map Grid.toRows)
private def box17503_7_gram1358_run16 : Option (Grid 11) := box17503_7_gram1358_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1358_run16_eq : (box17503_7_gram1358_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a943)) = box17503_7_gram1358_run16 := by decide +kernel

private def box17503_7_gram1358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1358_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543))).map Grid.toRows)
private def box17503_7_gram1358_run24 : Option (Grid 11) := box17503_7_gram1358_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1358_run24_eq : (box17503_7_gram1358_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543)) = box17503_7_gram1358_run24 := by decide +kernel

private def box17503_7_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1358_run24.bind (run row17503Orientation.signs 7 0xa941a92191802130a92032a993a8))).map Grid.toRows)
private def box17503_7_gram1358_run32 : Option (Grid 11) := box17503_7_gram1358_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1358_run32_eq : (box17503_7_gram1358_run24.bind (run row17503Orientation.signs 7 0xa941a92191802130a92032a993a8)) = box17503_7_gram1358_run32 := by decide +kernel

private theorem box17503_7_gram1358_run : box17503_7_gram1357_left.bind (run row17503Orientation.signs 39 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a851a850a8918484a1a3819381a0818031) = box17503_7_gram1358_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a851a850a8918484a1a3819381a0818031 box17503_7_gram1358_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a8 box17503_7_gram1358_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a943 box17503_7_gram1358_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543 box17503_7_gram1358_run24_eq (box17503_7_gram1358_run32_eq))))

def box17503_7_gram1358 : Tree 11 := .close 39 0xa941a92191802130a92032a993a832a890a8a298a285928591a4a9439543905282a093a892a8a285928595a3a94354a1a98193814381903182a0a25053a851a850a8918484a1a3819381a0818031
private theorem box17503_7_gram1358_checked : box17503_7_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1357_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1358_run (by decide +kernel)

private def box17503_7_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1357_right.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a8918487a37183a08387a184a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1359_run0 : Option (Grid 11) := box17503_7_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1359_run0_eq : (box17503_7_gram1357_right.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a8918487a37183a08387a184a1a381a0818031)) = box17503_7_gram1359_run0 := by decide +kernel

private def box17503_7_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1359_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a89184))).map Grid.toRows)
private def box17503_7_gram1359_run8 : Option (Grid 11) := box17503_7_gram1359_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1359_run8_eq : (box17503_7_gram1359_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a89184)) = box17503_7_gram1359_run8 := by decide +kernel

private def box17503_7_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1359_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a943))).map Grid.toRows)
private def box17503_7_gram1359_run16 : Option (Grid 11) := box17503_7_gram1359_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1359_run16_eq : (box17503_7_gram1359_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a943)) = box17503_7_gram1359_run16 := by decide +kernel

private def box17503_7_gram1359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1359_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943))).map Grid.toRows)
private def box17503_7_gram1359_run24 : Option (Grid 11) := box17503_7_gram1359_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1359_run24_eq : (box17503_7_gram1359_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5a285928591a4a293a943)) = box17503_7_gram1359_run24 := by decide +kernel

private def box17503_7_gram1359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1359_run24.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram1359_run32 : Option (Grid 11) := box17503_7_gram1359_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1359_run32_eq : (box17503_7_gram1359_run24.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram1359_run32 := by decide +kernel

private theorem box17503_7_gram1359_run : box17503_7_gram1357_right.bind (run row17503Orientation.signs 34 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a8918487a37183a08387a184a1a381a0818031) = box17503_7_gram1359_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a8918487a37183a08387a184a1a381a0818031 box17503_7_gram1359_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a89184 box17503_7_gram1359_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a943 box17503_7_gram1359_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a993a8219882a5a285928591a4a293a943 box17503_7_gram1359_run24_eq (box17503_7_gram1359_run32_eq))))

def box17503_7_gram1359 : Tree 11 := .close 34 0x312032a993a8219882a5a285928591a4a293a943a37182a095a893a8a28595a37183a94393814381a371a94182a053a891a8918487a37183a08387a184a1a381a0818031
private theorem box17503_7_gram1359_checked : box17503_7_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1357_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1359_run (by decide +kernel)

def box17503_7_gram1357 : Tree 11 := .split 4 0x50a151a454a151a8 1 8 (136258057965871) box17503_7_gram1358 box17503_7_gram1359
private theorem box17503_7_gram1357_checked : box17503_7_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1356_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1357_run box17503_7_gram1357_left_eq box17503_7_gram1357_right_eq box17503_7_gram1358_checked box17503_7_gram1359_checked

private def box17503_7_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1356_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a1a28582a0a28582a053a8a285904182a051a8918484a1a381a081))).map Grid.toRows)
private def box17503_7_gram1360_run0 : Option (Grid 11) := box17503_7_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1360_run0_eq : (box17503_7_gram1356_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a1a28582a0a28582a053a8a285904182a051a8918484a1a381a081)) = box17503_7_gram1360_run0 := by decide +kernel

private def box17503_7_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1360_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a1a28582a0a28582a053a8))).map Grid.toRows)
private def box17503_7_gram1360_run8 : Option (Grid 11) := box17503_7_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1360_run8_eq : (box17503_7_gram1360_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a1a28582a0a28582a053a8)) = box17503_7_gram1360_run8 := by decide +kernel

private def box17503_7_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1360_run8.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_7_gram1360_run16 : Option (Grid 11) := box17503_7_gram1360_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1360_run16_eq : (box17503_7_gram1360_run8.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_7_gram1360_run16 := by decide +kernel

private theorem box17503_7_gram1360_run : box17503_7_gram1356_right.bind (run row17503Orientation.signs 17 0x51a454a151a454a1a28582a0a28582a053a8a285904182a051a8918484a1a381a081) = box17503_7_gram1360_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51a454a151a454a1a28582a0a28582a053a8a285904182a051a8918484a1a381a081 box17503_7_gram1360_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a1a28582a0a28582a053a8 box17503_7_gram1360_run8_eq (box17503_7_gram1360_run16_eq))

private def box17503_7_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1360_run16 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1360_left : Option (Grid 11) := box17503_7_gram1360_leftRows.map Grid.ofRows
private theorem box17503_7_gram1360_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1360_run16 0 0 1 8 (136258057965871) false = box17503_7_gram1360_left := by decide +kernel

private def box17503_7_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1360_run16 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1360_right : Option (Grid 11) := box17503_7_gram1360_rightRows.map Grid.ofRows
private theorem box17503_7_gram1360_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1360_run16 0 0 1 8 (136258057965871) true = box17503_7_gram1360_right := by decide +kernel

private def box17503_7_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1360_left.bind (run row17503Orientation.signs 8 0x432032a993a84298a285928595a3a943a9819381438182a0918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1361_run0 : Option (Grid 11) := box17503_7_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1361_run0_eq : (box17503_7_gram1360_left.bind (run row17503Orientation.signs 8 0x432032a993a84298a285928595a3a943a9819381438182a0918484a140a1a381a0818031)) = box17503_7_gram1361_run0 := by decide +kernel

private def box17503_7_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1361_run0.bind (run row17503Orientation.signs 8 0x432032a993a84298a285928595a3a943a9819381))).map Grid.toRows)
private def box17503_7_gram1361_run8 : Option (Grid 11) := box17503_7_gram1361_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1361_run8_eq : (box17503_7_gram1361_run0.bind (run row17503Orientation.signs 8 0x432032a993a84298a285928595a3a943a9819381)) = box17503_7_gram1361_run8 := by decide +kernel

private def box17503_7_gram1361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1361_run8.bind (run row17503Orientation.signs 2 0x432032a9))).map Grid.toRows)
private def box17503_7_gram1361_run16 : Option (Grid 11) := box17503_7_gram1361_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1361_run16_eq : (box17503_7_gram1361_run8.bind (run row17503Orientation.signs 2 0x432032a9)) = box17503_7_gram1361_run16 := by decide +kernel

private theorem box17503_7_gram1361_run : box17503_7_gram1360_left.bind (run row17503Orientation.signs 18 0x432032a993a84298a285928595a3a943a9819381438182a0918484a140a1a381a0818031) = box17503_7_gram1361_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x432032a993a84298a285928595a3a943a9819381438182a0918484a140a1a381a0818031 box17503_7_gram1361_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x432032a993a84298a285928595a3a943a9819381 box17503_7_gram1361_run8_eq (box17503_7_gram1361_run16_eq))

def box17503_7_gram1361 : Tree 11 := .close 18 0x432032a993a84298a285928595a3a943a9819381438182a0918484a140a1a381a0818031
private theorem box17503_7_gram1361_checked : box17503_7_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1360_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1361_run (by decide +kernel)

private def box17503_7_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1360_right.bind (run row17503Orientation.signs 8 0x409880949052408192a890a850a8928595a3a94384a1a981a38193814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1362_run0 : Option (Grid 11) := box17503_7_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1362_run0_eq : (box17503_7_gram1360_right.bind (run row17503Orientation.signs 8 0x409880949052408192a890a850a8928595a3a94384a1a981a38193814381a08150818031)) = box17503_7_gram1362_run0 := by decide +kernel

private def box17503_7_gram1362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1362_run0.bind (run row17503Orientation.signs 8 0x409880949052408192a890a850a8928595a3a943))).map Grid.toRows)
private def box17503_7_gram1362_run8 : Option (Grid 11) := box17503_7_gram1362_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1362_run8_eq : (box17503_7_gram1362_run0.bind (run row17503Orientation.signs 8 0x409880949052408192a890a850a8928595a3a943)) = box17503_7_gram1362_run8 := by decide +kernel

private def box17503_7_gram1362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1362_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_7_gram1362_run16 : Option (Grid 11) := box17503_7_gram1362_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1362_run16_eq : (box17503_7_gram1362_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_7_gram1362_run16 := by decide +kernel

private theorem box17503_7_gram1362_run : box17503_7_gram1360_right.bind (run row17503Orientation.signs 18 0x409880949052408192a890a850a8928595a3a94384a1a981a38193814381a08150818031) = box17503_7_gram1362_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409880949052408192a890a850a8928595a3a94384a1a981a38193814381a08150818031 box17503_7_gram1362_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409880949052408192a890a850a8928595a3a943 box17503_7_gram1362_run8_eq (box17503_7_gram1362_run16_eq))

def box17503_7_gram1362 : Tree 11 := .close 18 0x409880949052408192a890a850a8928595a3a94384a1a981a38193814381a08150818031
private theorem box17503_7_gram1362_checked : box17503_7_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1360_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1362_run (by decide +kernel)

def box17503_7_gram1360 : Tree 11 := .split 17 0x51a454a151a454a1a28582a0a28582a053a8a285904182a051a8918484a1a381a081 1 8 (136258057965871) box17503_7_gram1361 box17503_7_gram1362
private theorem box17503_7_gram1360_checked : box17503_7_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1356_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1360_run box17503_7_gram1360_left_eq box17503_7_gram1360_right_eq box17503_7_gram1361_checked box17503_7_gram1362_checked

def box17503_7_gram1356 : Tree 11 := .split 1 0xa041 8 10 (-32928917759124) box17503_7_gram1357 box17503_7_gram1360
private theorem box17503_7_gram1356_checked : box17503_7_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1348_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1356_run box17503_7_gram1356_left_eq box17503_7_gram1356_right_eq box17503_7_gram1357_checked box17503_7_gram1360_checked

def box17503_7_gram1348 : Tree 11 := .split 4 0x51a484a0a0818031 1 10 (184985290096838) box17503_7_gram1349 box17503_7_gram1356
private theorem box17503_7_gram1348_checked : box17503_7_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1344_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1348_run box17503_7_gram1348_left_eq box17503_7_gram1348_right_eq box17503_7_gram1349_checked box17503_7_gram1356_checked

def box17503_7_gram1344 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram1345 box17503_7_gram1348
private theorem box17503_7_gram1344_checked : box17503_7_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1343_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1344_run box17503_7_gram1344_left_eq box17503_7_gram1344_right_eq box17503_7_gram1345_checked box17503_7_gram1348_checked

private def box17503_7_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1343_right.bind (run row17503Orientation.signs 2 0x84a053a8))).map Grid.toRows)
private def box17503_7_gram1363_run0 : Option (Grid 11) := box17503_7_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1363_run0_eq : (box17503_7_gram1343_right.bind (run row17503Orientation.signs 2 0x84a053a8)) = box17503_7_gram1363_run0 := by decide +kernel

private theorem box17503_7_gram1363_run : box17503_7_gram1343_right.bind (run row17503Orientation.signs 2 0x84a053a8) = box17503_7_gram1363_run0 :=
  box17503_7_gram1363_run0_eq

private def box17503_7_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1363_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1363_left : Option (Grid 11) := box17503_7_gram1363_leftRows.map Grid.ofRows
private theorem box17503_7_gram1363_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1363_run0 0 0 1 8 (123978338667382) false = box17503_7_gram1363_left := by decide +kernel

private def box17503_7_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1363_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1363_right : Option (Grid 11) := box17503_7_gram1363_rightRows.map Grid.ofRows
private theorem box17503_7_gram1363_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1363_run0 0 0 1 8 (123978338667382) true = box17503_7_gram1363_right := by decide +kernel

private def box17503_7_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1363_left.bind (run row17503Orientation.signs 8 0x93a850a4a943938143819081a941403184a054a0431091844381408184a0a38050a8a08140818031))).map Grid.toRows)
private def box17503_7_gram1364_run0 : Option (Grid 11) := box17503_7_gram1364_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1364_run0_eq : (box17503_7_gram1363_left.bind (run row17503Orientation.signs 8 0x93a850a4a943938143819081a941403184a054a0431091844381408184a0a38050a8a08140818031)) = box17503_7_gram1364_run0 := by decide +kernel

private def box17503_7_gram1364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1364_run0.bind (run row17503Orientation.signs 8 0x93a850a4a943938143819081a941403184a054a043109184))).map Grid.toRows)
private def box17503_7_gram1364_run8 : Option (Grid 11) := box17503_7_gram1364_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1364_run8_eq : (box17503_7_gram1364_run0.bind (run row17503Orientation.signs 8 0x93a850a4a943938143819081a941403184a054a043109184)) = box17503_7_gram1364_run8 := by decide +kernel

private def box17503_7_gram1364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1364_run8.bind (run row17503Orientation.signs 4 0x93a850a4a9439381))).map Grid.toRows)
private def box17503_7_gram1364_run16 : Option (Grid 11) := box17503_7_gram1364_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1364_run16_eq : (box17503_7_gram1364_run8.bind (run row17503Orientation.signs 4 0x93a850a4a9439381)) = box17503_7_gram1364_run16 := by decide +kernel

private theorem box17503_7_gram1364_run : box17503_7_gram1363_left.bind (run row17503Orientation.signs 20 0x93a850a4a943938143819081a941403184a054a0431091844381408184a0a38050a8a08140818031) = box17503_7_gram1364_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a850a4a943938143819081a941403184a054a0431091844381408184a0a38050a8a08140818031 box17503_7_gram1364_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a850a4a943938143819081a941403184a054a043109184 box17503_7_gram1364_run8_eq (box17503_7_gram1364_run16_eq))

private def box17503_7_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1364_run16 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1364_left : Option (Grid 11) := box17503_7_gram1364_leftRows.map Grid.ofRows
private theorem box17503_7_gram1364_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1364_run16 0 0 1 10 (184985290096838) false = box17503_7_gram1364_left := by decide +kernel

private def box17503_7_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1364_run16 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1364_right : Option (Grid 11) := box17503_7_gram1364_rightRows.map Grid.ofRows
private theorem box17503_7_gram1364_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1364_run16 0 0 1 10 (184985290096838) true = box17503_7_gram1364_right := by decide +kernel

private def box17503_7_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1364_left.bind (run row17503Orientation.signs 8 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a850a851a4a9814381a081403184a04310))).map Grid.toRows)
private def box17503_7_gram1365_run0 : Option (Grid 11) := box17503_7_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1365_run0_eq : (box17503_7_gram1364_left.bind (run row17503Orientation.signs 8 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a850a851a4a9814381a081403184a04310)) = box17503_7_gram1365_run0 := by decide +kernel

private def box17503_7_gram1365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1365_run0.bind (run row17503Orientation.signs 8 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a8))).map Grid.toRows)
private def box17503_7_gram1365_run8 : Option (Grid 11) := box17503_7_gram1365_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1365_run8_eq : (box17503_7_gram1365_run0.bind (run row17503Orientation.signs 8 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a8)) = box17503_7_gram1365_run8 := by decide +kernel

private def box17503_7_gram1365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1365_run8.bind (run row17503Orientation.signs 8 0x9052923132a0958093a890a850a49184a254a9434251))).map Grid.toRows)
private def box17503_7_gram1365_run16 : Option (Grid 11) := box17503_7_gram1365_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1365_run16_eq : (box17503_7_gram1365_run8.bind (run row17503Orientation.signs 8 0x9052923132a0958093a890a850a49184a254a9434251)) = box17503_7_gram1365_run16 := by decide +kernel

private def box17503_7_gram1365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1365_run16.bind (run row17503Orientation.signs 3 0x9052923132a0))).map Grid.toRows)
private def box17503_7_gram1365_run24 : Option (Grid 11) := box17503_7_gram1365_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1365_run24_eq : (box17503_7_gram1365_run16.bind (run row17503Orientation.signs 3 0x9052923132a0)) = box17503_7_gram1365_run24 := by decide +kernel

private theorem box17503_7_gram1365_run : box17503_7_gram1364_left.bind (run row17503Orientation.signs 27 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a850a851a4a9814381a081403184a04310) = box17503_7_gram1365_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a850a851a4a9814381a081403184a04310 box17503_7_gram1365_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a8 box17503_7_gram1365_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9052923132a0958093a890a850a49184a254a9434251 box17503_7_gram1365_run16_eq (box17503_7_gram1365_run24_eq)))

def box17503_7_gram1365 : Tree 11 := .close 27 0x9052923132a0958093a890a850a49184a254a94342518431403184a054a0a310431095a851a850a851a4a9814381a081403184a04310
private theorem box17503_7_gram1365_checked : box17503_7_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1364_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1365_run (by decide +kernel)

private def box17503_7_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1364_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25093a891a890a850a4a943a341a041403154a04310))).map Grid.toRows)
private def box17503_7_gram1366_run0 : Option (Grid 11) := box17503_7_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1366_run0_eq : (box17503_7_gram1364_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25093a891a890a850a4a943a341a041403154a04310)) = box17503_7_gram1366_run0 := by decide +kernel

private def box17503_7_gram1366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1366_run0.bind (run row17503Orientation.signs 7 0x9052923132a09580a25093a891a8))).map Grid.toRows)
private def box17503_7_gram1366_run8 : Option (Grid 11) := box17503_7_gram1366_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1366_run8_eq : (box17503_7_gram1366_run0.bind (run row17503Orientation.signs 7 0x9052923132a09580a25093a891a8)) = box17503_7_gram1366_run8 := by decide +kernel

private theorem box17503_7_gram1366_run : box17503_7_gram1364_right.bind (run row17503Orientation.signs 15 0x9052923132a09580a25093a891a890a850a4a943a341a041403154a04310) = box17503_7_gram1366_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9052923132a09580a25093a891a890a850a4a943a341a041403154a04310 box17503_7_gram1366_run0_eq (box17503_7_gram1366_run8_eq)

def box17503_7_gram1366 : Tree 11 := .close 15 0x9052923132a09580a25093a891a890a850a4a943a341a041403154a04310
private theorem box17503_7_gram1366_checked : box17503_7_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1364_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1366_run (by decide +kernel)

def box17503_7_gram1364 : Tree 11 := .split 20 0x93a850a4a943938143819081a941403184a054a0431091844381408184a0a38050a8a08140818031 1 10 (184985290096838) box17503_7_gram1365 box17503_7_gram1366
private theorem box17503_7_gram1364_checked : box17503_7_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1363_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1364_run box17503_7_gram1364_left_eq box17503_7_gram1364_right_eq box17503_7_gram1365_checked box17503_7_gram1366_checked

private def box17503_7_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1363_right.bind (run row17503Orientation.signs 7 0x90319184518384a19381a0818031))).map Grid.toRows)
private def box17503_7_gram1367_run0 : Option (Grid 11) := box17503_7_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1367_run0_eq : (box17503_7_gram1363_right.bind (run row17503Orientation.signs 7 0x90319184518384a19381a0818031)) = box17503_7_gram1367_run0 := by decide +kernel

private theorem box17503_7_gram1367_run : box17503_7_gram1363_right.bind (run row17503Orientation.signs 7 0x90319184518384a19381a0818031) = box17503_7_gram1367_run0 :=
  box17503_7_gram1367_run0_eq

private def box17503_7_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1367_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1367_left : Option (Grid 11) := box17503_7_gram1367_leftRows.map Grid.ofRows
private theorem box17503_7_gram1367_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1367_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1367_left := by decide +kernel

private def box17503_7_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1367_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1367_right : Option (Grid 11) := box17503_7_gram1367_rightRows.map Grid.ofRows
private theorem box17503_7_gram1367_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1367_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1367_right := by decide +kernel

private def box17503_7_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1367_left.bind (run row17503Orientation.signs 8 0x82a051a454a151a454a151a851a4918484a1a081))).map Grid.toRows)
private def box17503_7_gram1368_run0 : Option (Grid 11) := box17503_7_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1368_run0_eq : (box17503_7_gram1367_left.bind (run row17503Orientation.signs 8 0x82a051a454a151a454a151a851a4918484a1a081)) = box17503_7_gram1368_run0 := by decide +kernel

private def box17503_7_gram1368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1368_run0.bind (run row17503Orientation.signs 2 0x82a051a4))).map Grid.toRows)
private def box17503_7_gram1368_run8 : Option (Grid 11) := box17503_7_gram1368_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1368_run8_eq : (box17503_7_gram1368_run0.bind (run row17503Orientation.signs 2 0x82a051a4)) = box17503_7_gram1368_run8 := by decide +kernel

private theorem box17503_7_gram1368_run : box17503_7_gram1367_left.bind (run row17503Orientation.signs 10 0x82a051a454a151a454a151a851a4918484a1a081) = box17503_7_gram1368_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a051a454a151a454a151a851a4918484a1a081 box17503_7_gram1368_run0_eq (box17503_7_gram1368_run8_eq)

private def box17503_7_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1368_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1368_left : Option (Grid 11) := box17503_7_gram1368_leftRows.map Grid.ofRows
private theorem box17503_7_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1368_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1368_left := by decide +kernel

private def box17503_7_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1368_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1368_right : Option (Grid 11) := box17503_7_gram1368_rightRows.map Grid.ofRows
private theorem box17503_7_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1368_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1368_right := by decide +kernel

private def box17503_7_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1368_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram1369_run0 : Option (Grid 11) := box17503_7_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1369_run0_eq : (box17503_7_gram1368_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a28582a0a285)) = box17503_7_gram1369_run0 := by decide +kernel

private theorem box17503_7_gram1369_run : box17503_7_gram1368_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0a28582a0a285) = box17503_7_gram1369_run0 :=
  box17503_7_gram1369_run0_eq

private def box17503_7_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1369_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1369_left : Option (Grid 11) := box17503_7_gram1369_leftRows.map Grid.ofRows
private theorem box17503_7_gram1369_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1369_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1369_left := by decide +kernel

private def box17503_7_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1369_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1369_right : Option (Grid 11) := box17503_7_gram1369_rightRows.map Grid.ofRows
private theorem box17503_7_gram1369_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1369_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1369_right := by decide +kernel

private def box17503_7_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1369_left.bind (run row17503Orientation.signs 8 0x932132a02130321032a993a821a8a298918492a3a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1370_run0 : Option (Grid 11) := box17503_7_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1370_run0_eq : (box17503_7_gram1369_left.bind (run row17503Orientation.signs 8 0x932132a02130321032a993a821a8a298918492a3a94384a1a981a38193814381a0818031)) = box17503_7_gram1370_run0 := by decide +kernel

private def box17503_7_gram1370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1370_run0.bind (run row17503Orientation.signs 8 0x932132a02130321032a993a821a8a298918492a3))).map Grid.toRows)
private def box17503_7_gram1370_run8 : Option (Grid 11) := box17503_7_gram1370_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1370_run8_eq : (box17503_7_gram1370_run0.bind (run row17503Orientation.signs 8 0x932132a02130321032a993a821a8a298918492a3)) = box17503_7_gram1370_run8 := by decide +kernel

private def box17503_7_gram1370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1370_run8.bind (run row17503Orientation.signs 2 0x932132a0))).map Grid.toRows)
private def box17503_7_gram1370_run16 : Option (Grid 11) := box17503_7_gram1370_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1370_run16_eq : (box17503_7_gram1370_run8.bind (run row17503Orientation.signs 2 0x932132a0)) = box17503_7_gram1370_run16 := by decide +kernel

private theorem box17503_7_gram1370_run : box17503_7_gram1369_left.bind (run row17503Orientation.signs 18 0x932132a02130321032a993a821a8a298918492a3a94384a1a981a38193814381a0818031) = box17503_7_gram1370_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x932132a02130321032a993a821a8a298918492a3a94384a1a981a38193814381a0818031 box17503_7_gram1370_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x932132a02130321032a993a821a8a298918492a3 box17503_7_gram1370_run8_eq (box17503_7_gram1370_run16_eq))

def box17503_7_gram1370 : Tree 11 := .close 18 0x932132a02130321032a993a821a8a298918492a3a94384a1a981a38193814381a0818031
private theorem box17503_7_gram1370_checked : box17503_7_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1369_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1370_run (by decide +kernel)

private def box17503_7_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1369_right.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a892a3a943a981a38193814381))).map Grid.toRows)
private def box17503_7_gram1371_run0 : Option (Grid 11) := box17503_7_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1371_run0_eq : (box17503_7_gram1369_right.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a892a3a943a981a38193814381)) = box17503_7_gram1371_run0 := by decide +kernel

private def box17503_7_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1371_run0.bind (run row17503Orientation.signs 5 0x93213280213082a932a9))).map Grid.toRows)
private def box17503_7_gram1371_run8 : Option (Grid 11) := box17503_7_gram1371_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1371_run8_eq : (box17503_7_gram1371_run0.bind (run row17503Orientation.signs 5 0x93213280213082a932a9)) = box17503_7_gram1371_run8 := by decide +kernel

private theorem box17503_7_gram1371_run : box17503_7_gram1369_right.bind (run row17503Orientation.signs 13 0x93213280213082a932a993a892a892a3a943a981a38193814381) = box17503_7_gram1371_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93213280213082a932a993a892a892a3a943a981a38193814381 box17503_7_gram1371_run0_eq (box17503_7_gram1371_run8_eq)

def box17503_7_gram1371 : Tree 11 := .close 13 0x93213280213082a932a993a892a892a3a943a981a38193814381
private theorem box17503_7_gram1371_checked : box17503_7_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1369_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1371_run (by decide +kernel)

def box17503_7_gram1369 : Tree 11 := .split 8 0x21a0a28582a0a28582a0a28582a0a285 1 8 (136258057965871) box17503_7_gram1370 box17503_7_gram1371
private theorem box17503_7_gram1369_checked : box17503_7_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1368_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1369_run box17503_7_gram1369_left_eq box17503_7_gram1369_right_eq box17503_7_gram1370_checked box17503_7_gram1371_checked

private def box17503_7_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1368_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251a94184a0a380431051a8a28540a1a081))).map Grid.toRows)
private def box17503_7_gram1372_run0 : Option (Grid 11) := box17503_7_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1372_run0_eq : (box17503_7_gram1368_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251a94184a0a380431051a8a28540a1a081)) = box17503_7_gram1372_run0 := by decide +kernel

private def box17503_7_gram1372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1372_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251))).map Grid.toRows)
private def box17503_7_gram1372_run8 : Option (Grid 11) := box17503_7_gram1372_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1372_run8_eq : (box17503_7_gram1372_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251)) = box17503_7_gram1372_run8 := by decide +kernel

private def box17503_7_gram1372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1372_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a0))).map Grid.toRows)
private def box17503_7_gram1372_run16 : Option (Grid 11) := box17503_7_gram1372_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1372_run16_eq : (box17503_7_gram1372_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a0)) = box17503_7_gram1372_run16 := by decide +kernel

private def box17503_7_gram1372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1372_run16.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a943))).map Grid.toRows)
private def box17503_7_gram1372_run24 : Option (Grid 11) := box17503_7_gram1372_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1372_run24_eq : (box17503_7_gram1372_run16.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a943)) = box17503_7_gram1372_run24 := by decide +kernel

private theorem box17503_7_gram1372_run : box17503_7_gram1368_right.bind (run row17503Orientation.signs 32 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251a94184a0a380431051a8a28540a1a081) = box17503_7_gram1372_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251a94184a0a380431051a8a28540a1a081 box17503_7_gram1372_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251 box17503_7_gram1372_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a0 box17503_7_gram1372_run16_eq (box17503_7_gram1372_run24_eq)))

def box17503_7_gram1372 : Tree 11 := .close 32 0x9062603292312130321090a82193a94332a0213093a83285a943a251a94182a093a853a851a4918454a193814381a251a94184a0a380431051a8a28540a1a081
private theorem box17503_7_gram1372_checked : box17503_7_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1368_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1372_run (by decide +kernel)

def box17503_7_gram1368 : Tree 11 := .split 10 0x82a051a454a151a454a151a851a4918484a1a081 8 10 (-7586189036171) box17503_7_gram1369 box17503_7_gram1372
private theorem box17503_7_gram1368_checked : box17503_7_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1367_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1368_run box17503_7_gram1368_left_eq box17503_7_gram1368_right_eq box17503_7_gram1369_checked box17503_7_gram1372_checked

private def box17503_7_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1367_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a1a94151a4918484a1a041))).map Grid.toRows)
private def box17503_7_gram1373_run0 : Option (Grid 11) := box17503_7_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1373_run0_eq : (box17503_7_gram1367_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a1a94151a4918484a1a041)) = box17503_7_gram1373_run0 := by decide +kernel

private def box17503_7_gram1373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1373_run0.bind (run row17503Orientation.signs 4 0xa25151a454a151a4))).map Grid.toRows)
private def box17503_7_gram1373_run8 : Option (Grid 11) := box17503_7_gram1373_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1373_run8_eq : (box17503_7_gram1373_run0.bind (run row17503Orientation.signs 4 0xa25151a454a151a4)) = box17503_7_gram1373_run8 := by decide +kernel

private theorem box17503_7_gram1373_run : box17503_7_gram1367_right.bind (run row17503Orientation.signs 12 0xa25151a454a151a454a151a454a1a94151a4918484a1a041) = box17503_7_gram1373_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25151a454a151a454a151a454a1a94151a4918484a1a041 box17503_7_gram1373_run0_eq (box17503_7_gram1373_run8_eq)

private def box17503_7_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1373_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1373_left : Option (Grid 11) := box17503_7_gram1373_leftRows.map Grid.ofRows
private theorem box17503_7_gram1373_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1373_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1373_left := by decide +kernel

private def box17503_7_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1373_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1373_right : Option (Grid 11) := box17503_7_gram1373_rightRows.map Grid.ofRows
private theorem box17503_7_gram1373_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1373_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1373_right := by decide +kernel

private def box17503_7_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1373_left.bind (run row17503Orientation.signs 7 0x32a8a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1374_run0 : Option (Grid 11) := box17503_7_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1374_run0_eq : (box17503_7_gram1373_left.bind (run row17503Orientation.signs 7 0x32a8a28582a0a28582a0a28582a0)) = box17503_7_gram1374_run0 := by decide +kernel

private theorem box17503_7_gram1374_run : box17503_7_gram1373_left.bind (run row17503Orientation.signs 7 0x32a8a28582a0a28582a0a28582a0) = box17503_7_gram1374_run0 :=
  box17503_7_gram1374_run0_eq

private def box17503_7_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1374_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1374_left : Option (Grid 11) := box17503_7_gram1374_leftRows.map Grid.ofRows
private theorem box17503_7_gram1374_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1374_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1374_left := by decide +kernel

private def box17503_7_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1374_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1374_right : Option (Grid 11) := box17503_7_gram1374_rightRows.map Grid.ofRows
private theorem box17503_7_gram1374_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1374_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1374_right := by decide +kernel

private def box17503_7_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1374_left.bind (run row17503Orientation.signs 8 0x932132a0a380213032a993a8a298918492a3a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1375_run0 : Option (Grid 11) := box17503_7_gram1375_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1375_run0_eq : (box17503_7_gram1374_left.bind (run row17503Orientation.signs 8 0x932132a0a380213032a993a8a298918492a3a94384a1a981a38193814381a0818031)) = box17503_7_gram1375_run0 := by decide +kernel

private def box17503_7_gram1375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1375_run0.bind (run row17503Orientation.signs 8 0x932132a0a380213032a993a8a298918492a3))).map Grid.toRows)
private def box17503_7_gram1375_run8 : Option (Grid 11) := box17503_7_gram1375_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1375_run8_eq : (box17503_7_gram1375_run0.bind (run row17503Orientation.signs 8 0x932132a0a380213032a993a8a298918492a3)) = box17503_7_gram1375_run8 := by decide +kernel

private def box17503_7_gram1375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1375_run8.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_7_gram1375_run16 : Option (Grid 11) := box17503_7_gram1375_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1375_run16_eq : (box17503_7_gram1375_run8.bind (run row17503Orientation.signs 1 0x9321)) = box17503_7_gram1375_run16 := by decide +kernel

private theorem box17503_7_gram1375_run : box17503_7_gram1374_left.bind (run row17503Orientation.signs 17 0x932132a0a380213032a993a8a298918492a3a94384a1a981a38193814381a0818031) = box17503_7_gram1375_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x932132a0a380213032a993a8a298918492a3a94384a1a981a38193814381a0818031 box17503_7_gram1375_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x932132a0a380213032a993a8a298918492a3 box17503_7_gram1375_run8_eq (box17503_7_gram1375_run16_eq))

def box17503_7_gram1375 : Tree 11 := .close 17 0x932132a0a380213032a993a8a298918492a3a94384a1a981a38193814381a0818031
private theorem box17503_7_gram1375_checked : box17503_7_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1374_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1375_run (by decide +kernel)

private def box17503_7_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1374_right.bind (run row17503Orientation.signs 8 0x9132329132519231213032a993a891a8a943a38193814381))).map Grid.toRows)
private def box17503_7_gram1376_run0 : Option (Grid 11) := box17503_7_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1376_run0_eq : (box17503_7_gram1374_right.bind (run row17503Orientation.signs 8 0x9132329132519231213032a993a891a8a943a38193814381)) = box17503_7_gram1376_run0 := by decide +kernel

private def box17503_7_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1376_run0.bind (run row17503Orientation.signs 4 0x9132329132519231))).map Grid.toRows)
private def box17503_7_gram1376_run8 : Option (Grid 11) := box17503_7_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1376_run8_eq : (box17503_7_gram1376_run0.bind (run row17503Orientation.signs 4 0x9132329132519231)) = box17503_7_gram1376_run8 := by decide +kernel

private theorem box17503_7_gram1376_run : box17503_7_gram1374_right.bind (run row17503Orientation.signs 12 0x9132329132519231213032a993a891a8a943a38193814381) = box17503_7_gram1376_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9132329132519231213032a993a891a8a943a38193814381 box17503_7_gram1376_run0_eq (box17503_7_gram1376_run8_eq)

def box17503_7_gram1376 : Tree 11 := .close 12 0x9132329132519231213032a993a891a8a943a38193814381
private theorem box17503_7_gram1376_checked : box17503_7_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1374_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1376_run (by decide +kernel)

def box17503_7_gram1374 : Tree 11 := .split 7 0x32a8a28582a0a28582a0a28582a0 1 8 (136258057965871) box17503_7_gram1375 box17503_7_gram1376
private theorem box17503_7_gram1374_checked : box17503_7_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1373_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1374_run box17503_7_gram1374_left_eq box17503_7_gram1374_right_eq box17503_7_gram1375_checked box17503_7_gram1376_checked

private def box17503_7_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1373_right.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a380431093a851a8a285918484a140a1a081a380))).map Grid.toRows)
private def box17503_7_gram1377_run0 : Option (Grid 11) := box17503_7_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1377_run0_eq : (box17503_7_gram1373_right.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a380431093a851a8a285918484a140a1a081a380)) = box17503_7_gram1377_run0 := by decide +kernel

private def box17503_7_gram1377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1377_run0.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a3804310))).map Grid.toRows)
private def box17503_7_gram1377_run8 : Option (Grid 11) := box17503_7_gram1377_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1377_run8_eq : (box17503_7_gram1377_run0.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a3804310)) = box17503_7_gram1377_run8 := by decide +kernel

private def box17503_7_gram1377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1377_run8.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a8))).map Grid.toRows)
private def box17503_7_gram1377_run16 : Option (Grid 11) := box17503_7_gram1377_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1377_run16_eq : (box17503_7_gram1377_run8.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a8)) = box17503_7_gram1377_run16 := by decide +kernel

private def box17503_7_gram1377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1377_run16.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8))).map Grid.toRows)
private def box17503_7_gram1377_run24 : Option (Grid 11) := box17503_7_gram1377_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1377_run24_eq : (box17503_7_gram1377_run16.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8)) = box17503_7_gram1377_run24 := by decide +kernel

private def box17503_7_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1377_run24.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a293))).map Grid.toRows)
private def box17503_7_gram1377_run32 : Option (Grid 11) := box17503_7_gram1377_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1377_run32_eq : (box17503_7_gram1377_run24.bind (run row17503Orientation.signs 8 0x10939143439290626032425192312130321042a521a5a293)) = box17503_7_gram1377_run32 := by decide +kernel

private def box17503_7_gram1377_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1377_run32.bind (run row17503Orientation.signs 4 0x1093914343929062))).map Grid.toRows)
private def box17503_7_gram1377_run40 : Option (Grid 11) := box17503_7_gram1377_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1377_run40_eq : (box17503_7_gram1377_run32.bind (run row17503Orientation.signs 4 0x1093914343929062)) = box17503_7_gram1377_run40 := by decide +kernel

private theorem box17503_7_gram1377_run : box17503_7_gram1373_right.bind (run row17503Orientation.signs 44 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a380431093a851a8a285918484a140a1a081a380) = box17503_7_gram1377_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a380431093a851a8a285918484a140a1a081a380 box17503_7_gram1377_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a3804310 box17503_7_gram1377_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a8 box17503_7_gram1377_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8 box17503_7_gram1377_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x10939143439290626032425192312130321042a521a5a293 box17503_7_gram1377_run32_eq (box17503_7_gram1377_run40_eq)))))

def box17503_7_gram1377 : Tree 11 := .close 44 0x10939143439290626032425192312130321042a521a5a2933240213042a5a29354a1425132a093a8328551a4a94354a1a25182a093a853a851a4a94354a14381a251a941a380431093a851a8a285918484a140a1a081a380
private theorem box17503_7_gram1377_checked : box17503_7_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1373_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1377_run (by decide +kernel)

def box17503_7_gram1373 : Tree 11 := .split 12 0xa25151a454a151a454a151a454a1a94151a4918484a1a041 8 10 (-7586189036171) box17503_7_gram1374 box17503_7_gram1377
private theorem box17503_7_gram1373_checked : box17503_7_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1367_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1373_run box17503_7_gram1373_left_eq box17503_7_gram1373_right_eq box17503_7_gram1374_checked box17503_7_gram1377_checked

def box17503_7_gram1367 : Tree 11 := .split 7 0x90319184518384a19381a0818031 1 10 (184985290096838) box17503_7_gram1368 box17503_7_gram1373
private theorem box17503_7_gram1367_checked : box17503_7_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1363_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1367_run box17503_7_gram1367_left_eq box17503_7_gram1367_right_eq box17503_7_gram1368_checked box17503_7_gram1373_checked

def box17503_7_gram1363 : Tree 11 := .split 2 0x84a053a8 1 8 (123978338667382) box17503_7_gram1364 box17503_7_gram1367
private theorem box17503_7_gram1363_checked : box17503_7_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1343_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1363_run box17503_7_gram1363_left_eq box17503_7_gram1363_right_eq box17503_7_gram1364_checked box17503_7_gram1367_checked

def box17503_7_gram1343 : Tree 11 := .split 1 0xa041 8 10 (-20257553397647) box17503_7_gram1344 box17503_7_gram1363
theorem box17503_7_gram1343_checked : box17503_7_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1321_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1343_run box17503_7_gram1343_left_eq box17503_7_gram1343_right_eq box17503_7_gram1344_checked box17503_7_gram1363_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
