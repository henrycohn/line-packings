module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1374_run : box17503_15_gram1373_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1373_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1373_left

private def box17503_15_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1373_left 0 0 8 10 (-53751889668118) false).map Grid.toRows)
private def box17503_15_gram1374_left : Option (Grid 11) := box17503_15_gram1374_leftRows.map Grid.ofRows
private theorem box17503_15_gram1374_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1373_left 0 0 8 10 (-53751889668118) false = box17503_15_gram1374_left := by decide +kernel

private def box17503_15_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1373_left 0 0 8 10 (-53751889668118) true).map Grid.toRows)
private def box17503_15_gram1374_right : Option (Grid 11) := box17503_15_gram1374_rightRows.map Grid.ofRows
private theorem box17503_15_gram1374_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1373_left 0 0 8 10 (-53751889668118) true = box17503_15_gram1374_right := by decide +kernel

private theorem box17503_15_gram1375_run : box17503_15_gram1374_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1374_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1374_left

private def box17503_15_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1374_left 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram1375_left : Option (Grid 11) := box17503_15_gram1375_leftRows.map Grid.ofRows
private theorem box17503_15_gram1375_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1374_left 0 0 1 8 (57881936604164) false = box17503_15_gram1375_left := by decide +kernel

private def box17503_15_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1374_left 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram1375_right : Option (Grid 11) := box17503_15_gram1375_rightRows.map Grid.ofRows
private theorem box17503_15_gram1375_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1374_left 0 0 1 8 (57881936604164) true = box17503_15_gram1375_right := by decide +kernel

private def box17503_15_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1375_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a18043104381a041403184a0a1804310a081a0714031438170818731))).map Grid.toRows)
private def box17503_15_gram1376_run0 : Option (Grid 11) := box17503_15_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1376_run0_eq : (box17503_15_gram1375_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a18043104381a041403184a0a1804310a081a0714031438170818731)) = box17503_15_gram1376_run0 := by decide +kernel

private def box17503_15_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1376_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a18043104381a041403184a0))).map Grid.toRows)
private def box17503_15_gram1376_run8 : Option (Grid 11) := box17503_15_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1376_run8_eq : (box17503_15_gram1376_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a18043104381a041403184a0)) = box17503_15_gram1376_run8 := by decide +kernel

private def box17503_15_gram1376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1376_run8.bind (run row17503Orientation.signs 6 0x8041403184a043104381a041))).map Grid.toRows)
private def box17503_15_gram1376_run16 : Option (Grid 11) := box17503_15_gram1376_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1376_run16_eq : (box17503_15_gram1376_run8.bind (run row17503Orientation.signs 6 0x8041403184a043104381a041)) = box17503_15_gram1376_run16 := by decide +kernel

private theorem box17503_15_gram1376_run : box17503_15_gram1375_left.bind (run row17503Orientation.signs 22 0x8041403184a043104381a041403184a0a18043104381a041403184a0a1804310a081a0714031438170818731) = box17503_15_gram1376_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8041403184a043104381a041403184a0a18043104381a041403184a0a1804310a081a0714031438170818731 box17503_15_gram1376_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8041403184a043104381a041403184a0a18043104381a041403184a0 box17503_15_gram1376_run8_eq (box17503_15_gram1376_run16_eq))

def box17503_15_gram1376 : Tree 11 := .close 22 0x8041403184a043104381a041403184a0a18043104381a041403184a0a1804310a081a0714031438170818731
private theorem box17503_15_gram1376_checked : box17503_15_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1375_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1376_run (by decide +kernel)

private def box17503_15_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1375_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram1377_run0 : Option (Grid 11) := box17503_15_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1377_run0_eq : (box17503_15_gram1375_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1377_run0 := by decide +kernel

private theorem box17503_15_gram1377_run : box17503_15_gram1375_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1377_run0 :=
  box17503_15_gram1377_run0_eq

private def box17503_15_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1377_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
private def box17503_15_gram1377_left : Option (Grid 11) := box17503_15_gram1377_leftRows.map Grid.ofRows
private theorem box17503_15_gram1377_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1377_run0 0 0 1 10 (127423732327198) false = box17503_15_gram1377_left := by decide +kernel

private def box17503_15_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1377_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
private def box17503_15_gram1377_right : Option (Grid 11) := box17503_15_gram1377_rightRows.map Grid.ofRows
private theorem box17503_15_gram1377_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1377_run0 0 0 1 10 (127423732327198) true = box17503_15_gram1377_right := by decide +kernel

private def box17503_15_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1377_left.bind (run row17503Orientation.signs 8 0x2130321021a040a1a081a04140814031438184a1))).map Grid.toRows)
private def box17503_15_gram1378_run0 : Option (Grid 11) := box17503_15_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1378_run0_eq : (box17503_15_gram1377_left.bind (run row17503Orientation.signs 8 0x2130321021a040a1a081a04140814031438184a1)) = box17503_15_gram1378_run0 := by decide +kernel

private def box17503_15_gram1378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1378_run0.bind (run row17503Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17503_15_gram1378_run8 : Option (Grid 11) := box17503_15_gram1378_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1378_run8_eq : (box17503_15_gram1378_run0.bind (run row17503Orientation.signs 2 0x21303210)) = box17503_15_gram1378_run8 := by decide +kernel

private theorem box17503_15_gram1378_run : box17503_15_gram1377_left.bind (run row17503Orientation.signs 10 0x2130321021a040a1a081a04140814031438184a1) = box17503_15_gram1378_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x2130321021a040a1a081a04140814031438184a1 box17503_15_gram1378_run0_eq (box17503_15_gram1378_run8_eq)

private def box17503_15_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1378_run8 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram1378_left : Option (Grid 11) := box17503_15_gram1378_leftRows.map Grid.ofRows
private theorem box17503_15_gram1378_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1378_run8 0 0 8 10 (-78309170554478) false = box17503_15_gram1378_left := by decide +kernel

private def box17503_15_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1378_run8 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram1378_right : Option (Grid 11) := box17503_15_gram1378_rightRows.map Grid.ofRows
private theorem box17503_15_gram1378_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1378_run8 0 0 8 10 (-78309170554478) true = box17503_15_gram1378_right := by decide +kernel

private def box17503_15_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1378_left.bind (run row17503Orientation.signs 7 0x904184a09184408184a021303210))).map Grid.toRows)
private def box17503_15_gram1379_run0 : Option (Grid 11) := box17503_15_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1379_run0_eq : (box17503_15_gram1378_left.bind (run row17503Orientation.signs 7 0x904184a09184408184a021303210)) = box17503_15_gram1379_run0 := by decide +kernel

private theorem box17503_15_gram1379_run : box17503_15_gram1378_left.bind (run row17503Orientation.signs 7 0x904184a09184408184a021303210) = box17503_15_gram1379_run0 :=
  box17503_15_gram1379_run0_eq

private def box17503_15_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1379_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1379_left : Option (Grid 11) := box17503_15_gram1379_leftRows.map Grid.ofRows
private theorem box17503_15_gram1379_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1379_run0 0 0 1 8 (81750876334516) false = box17503_15_gram1379_left := by decide +kernel

private def box17503_15_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1379_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1379_right : Option (Grid 11) := box17503_15_gram1379_rightRows.map Grid.ofRows
private theorem box17503_15_gram1379_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1379_run0 0 0 1 8 (81750876334516) true = box17503_15_gram1379_right := by decide +kernel

private def box17503_15_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1379_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_15_gram1380_run0 : Option (Grid 11) := box17503_15_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1380_run0_eq : (box17503_15_gram1379_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_15_gram1380_run0 := by decide +kernel

private theorem box17503_15_gram1380_run : box17503_15_gram1379_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_15_gram1380_run0 :=
  box17503_15_gram1380_run0_eq

def box17503_15_gram1380 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_15_gram1380_checked : box17503_15_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1379_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1380_run (by decide +kernel)

private def box17503_15_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1379_right.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a1408184a021a0a21050a8a381a08140818031))).map Grid.toRows)
private def box17503_15_gram1381_run0 : Option (Grid 11) := box17503_15_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run0_eq : (box17503_15_gram1379_right.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a1408184a021a0a21050a8a381a08140818031)) = box17503_15_gram1381_run0 := by decide +kernel

private def box17503_15_gram1381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run0.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a14081))).map Grid.toRows)
private def box17503_15_gram1381_run8 : Option (Grid 11) := box17503_15_gram1381_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run8_eq : (box17503_15_gram1381_run0.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a14081)) = box17503_15_gram1381_run8 := by decide +kernel

private def box17503_15_gram1381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run8.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1381_run16 : Option (Grid 11) := box17503_15_gram1381_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run16_eq : (box17503_15_gram1381_run8.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a285)) = box17503_15_gram1381_run16 := by decide +kernel

private def box17503_15_gram1381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run16.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0))).map Grid.toRows)
private def box17503_15_gram1381_run24 : Option (Grid 11) := box17503_15_gram1381_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run24_eq : (box17503_15_gram1381_run16.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0)) = box17503_15_gram1381_run24 := by decide +kernel

private def box17503_15_gram1381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run24.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298))).map Grid.toRows)
private def box17503_15_gram1381_run32 : Option (Grid 11) := box17503_15_gram1381_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run32_eq : (box17503_15_gram1381_run24.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298)) = box17503_15_gram1381_run32 := by decide +kernel

private def box17503_15_gram1381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run32.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081))).map Grid.toRows)
private def box17503_15_gram1381_run40 : Option (Grid 11) := box17503_15_gram1381_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run40_eq : (box17503_15_gram1381_run32.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081)) = box17503_15_gram1381_run40 := by decide +kernel

private def box17503_15_gram1381_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run40.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184))).map Grid.toRows)
private def box17503_15_gram1381_run48 : Option (Grid 11) := box17503_15_gram1381_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run48_eq : (box17503_15_gram1381_run40.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184)) = box17503_15_gram1381_run48 := by decide +kernel

private def box17503_15_gram1381_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run48.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0))).map Grid.toRows)
private def box17503_15_gram1381_run56 : Option (Grid 11) := box17503_15_gram1381_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run56_eq : (box17503_15_gram1381_run48.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0)) = box17503_15_gram1381_run56 := by decide +kernel

private def box17503_15_gram1381_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run56.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a9819081))).map Grid.toRows)
private def box17503_15_gram1381_run64 : Option (Grid 11) := box17503_15_gram1381_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run64_eq : (box17503_15_gram1381_run56.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a9819081)) = box17503_15_gram1381_run64 := by decide +kernel

private def box17503_15_gram1381_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run64.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580))).map Grid.toRows)
private def box17503_15_gram1381_run72 : Option (Grid 11) := box17503_15_gram1381_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run72_eq : (box17503_15_gram1381_run64.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580)) = box17503_15_gram1381_run72 := by decide +kernel

private def box17503_15_gram1381_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run72.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a9402130))).map Grid.toRows)
private def box17503_15_gram1381_run80 : Option (Grid 11) := box17503_15_gram1381_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run80_eq : (box17503_15_gram1381_run72.bind (run row17503Orientation.signs 8 0x21a9409891a4809490a292a14081a92142a084909180a9402130)) = box17503_15_gram1381_run80 := by decide +kernel

private def box17503_15_gram1381_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_run80.bind (run row17503Orientation.signs 5 0x21a9409891a4809490a2))).map Grid.toRows)
private def box17503_15_gram1381_run88 : Option (Grid 11) := box17503_15_gram1381_run88Rows.map Grid.ofRows
private theorem box17503_15_gram1381_run88_eq : (box17503_15_gram1381_run80.bind (run row17503Orientation.signs 5 0x21a9409891a4809490a2)) = box17503_15_gram1381_run88 := by decide +kernel

private theorem box17503_15_gram1381_run : box17503_15_gram1379_right.bind (run row17503Orientation.signs 93 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a1408184a021a0a21050a8a381a08140818031) = box17503_15_gram1381_run88 :=
  run_from_eq row17503Orientation.signs 8 85 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a1408184a021a0a21050a8a381a08140818031 box17503_15_gram1381_run0_eq (run_from_eq row17503Orientation.signs 8 77 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a14081 box17503_15_gram1381_run8_eq (run_from_eq row17503Orientation.signs 8 69 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a285 box17503_15_gram1381_run16_eq (run_from_eq row17503Orientation.signs 8 61 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0 box17503_15_gram1381_run24_eq (run_from_eq row17503Orientation.signs 8 53 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298 box17503_15_gram1381_run32_eq (run_from_eq row17503Orientation.signs 8 45 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081 box17503_15_gram1381_run40_eq (run_from_eq row17503Orientation.signs 8 37 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184 box17503_15_gram1381_run48_eq (run_from_eq row17503Orientation.signs 8 29 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0 box17503_15_gram1381_run56_eq (run_from_eq row17503Orientation.signs 8 21 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a9819081 box17503_15_gram1381_run64_eq (run_from_eq row17503Orientation.signs 8 13 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580 box17503_15_gram1381_run72_eq (run_from_eq row17503Orientation.signs 8 5 0x21a9409891a4809490a292a14081a92142a084909180a9402130 box17503_15_gram1381_run80_eq (box17503_15_gram1381_run88_eq)))))))))))

private def box17503_15_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1381_run88 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1381_left : Option (Grid 11) := box17503_15_gram1381_leftRows.map Grid.ofRows
private theorem box17503_15_gram1381_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1381_run88 0 0 1 10 (115145091884018) false = box17503_15_gram1381_left := by decide +kernel

private def box17503_15_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1381_run88 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1381_right : Option (Grid 11) := box17503_15_gram1381_rightRows.map Grid.ofRows
private theorem box17503_15_gram1381_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1381_run88 0 0 1 10 (115145091884018) true = box17503_15_gram1381_right := by decide +kernel

private def box17503_15_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_left.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_15_gram1382_run0 : Option (Grid 11) := box17503_15_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1382_run0_eq : (box17503_15_gram1381_left.bind (run row17503Orientation.signs 1 0x4210)) = box17503_15_gram1382_run0 := by decide +kernel

private theorem box17503_15_gram1382_run : box17503_15_gram1381_left.bind (run row17503Orientation.signs 1 0x4210) = box17503_15_gram1382_run0 :=
  box17503_15_gram1382_run0_eq

def box17503_15_gram1382 : Tree 11 := .close 1 0x4210
private theorem box17503_15_gram1382_checked : box17503_15_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1381_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1382_run (by decide +kernel)

private def box17503_15_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1381_right.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_15_gram1383_run0 : Option (Grid 11) := box17503_15_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1383_run0_eq : (box17503_15_gram1381_right.bind (run row17503Orientation.signs 1 0x4210)) = box17503_15_gram1383_run0 := by decide +kernel

private theorem box17503_15_gram1383_run : box17503_15_gram1381_right.bind (run row17503Orientation.signs 1 0x4210) = box17503_15_gram1383_run0 :=
  box17503_15_gram1383_run0_eq

def box17503_15_gram1383 : Tree 11 := .close 1 0x4210
private theorem box17503_15_gram1383_checked : box17503_15_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1381_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1383_run (by decide +kernel)

def box17503_15_gram1381 : Tree 11 := .split 93 0x21a9409891a4809490a292a14081a92142a084909180a94021303210219891a491a290a2905292a19580a9402130a920a285905292a1a981908182a0958032404298a28591a4908182a0a920905292a195802130a920a2859184924395829062603292a1a98193819081408184a082a042a03240213043104298a28591844381408184a082a042a032a0a2859285408184a082a0a28582a0a28582a1958021303210a285908482a1408184a021a0a21050a8a381a08140818031 1 10 (115145091884018) box17503_15_gram1382 box17503_15_gram1383
private theorem box17503_15_gram1381_checked : box17503_15_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1379_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1381_run box17503_15_gram1381_left_eq box17503_15_gram1381_right_eq box17503_15_gram1382_checked box17503_15_gram1383_checked

def box17503_15_gram1379 : Tree 11 := .split 7 0x904184a09184408184a021303210 1 8 (81750876334516) box17503_15_gram1380 box17503_15_gram1381
private theorem box17503_15_gram1379_checked : box17503_15_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1378_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1379_run box17503_15_gram1379_left_eq box17503_15_gram1379_right_eq box17503_15_gram1380_checked box17503_15_gram1381_checked

private def box17503_15_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1378_right.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285918482a140a1a08184a02130a2103210))).map Grid.toRows)
private def box17503_15_gram1384_run0 : Option (Grid 11) := box17503_15_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run0_eq : (box17503_15_gram1378_right.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285918482a140a1a08184a02130a2103210)) = box17503_15_gram1384_run0 := by decide +kernel

private def box17503_15_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run0.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285))).map Grid.toRows)
private def box17503_15_gram1384_run8 : Option (Grid 11) := box17503_15_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run8_eq : (box17503_15_gram1384_run0.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285)) = box17503_15_gram1384_run8 := by decide +kernel

private def box17503_15_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run8.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a4))).map Grid.toRows)
private def box17503_15_gram1384_run16 : Option (Grid 11) := box17503_15_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run16_eq : (box17503_15_gram1384_run8.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a4)) = box17503_15_gram1384_run16 := by decide +kernel

private def box17503_15_gram1384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run16.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a285))).map Grid.toRows)
private def box17503_15_gram1384_run24 : Option (Grid 11) := box17503_15_gram1384_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run24_eq : (box17503_15_gram1384_run16.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a285)) = box17503_15_gram1384_run24 := by decide +kernel

private def box17503_15_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run24.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a0213043103210))).map Grid.toRows)
private def box17503_15_gram1384_run32 : Option (Grid 11) := box17503_15_gram1384_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run32_eq : (box17503_15_gram1384_run24.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a0213043103210)) = box17503_15_gram1384_run32 := by decide +kernel

private def box17503_15_gram1384_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run32.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8))).map Grid.toRows)
private def box17503_15_gram1384_run40 : Option (Grid 11) := box17503_15_gram1384_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run40_eq : (box17503_15_gram1384_run32.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8)) = box17503_15_gram1384_run40 := by decide +kernel

private def box17503_15_gram1384_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run40.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a285))).map Grid.toRows)
private def box17503_15_gram1384_run48 : Option (Grid 11) := box17503_15_gram1384_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run48_eq : (box17503_15_gram1384_run40.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a285)) = box17503_15_gram1384_run48 := by decide +kernel

private def box17503_15_gram1384_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run48.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a285))).map Grid.toRows)
private def box17503_15_gram1384_run56 : Option (Grid 11) := box17503_15_gram1384_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run56_eq : (box17503_15_gram1384_run48.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a285)) = box17503_15_gram1384_run56 := by decide +kernel

private def box17503_15_gram1384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run56.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a285))).map Grid.toRows)
private def box17503_15_gram1384_run64 : Option (Grid 11) := box17503_15_gram1384_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run64_eq : (box17503_15_gram1384_run56.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a285)) = box17503_15_gram1384_run64 := by decide +kernel

private def box17503_15_gram1384_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run64.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a285))).map Grid.toRows)
private def box17503_15_gram1384_run72 : Option (Grid 11) := box17503_15_gram1384_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run72_eq : (box17503_15_gram1384_run64.bind (run row17503Orientation.signs 8 0xa28582a021303210a285403182a0213043103210a285)) = box17503_15_gram1384_run72 := by decide +kernel

private def box17503_15_gram1384_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_run72.bind (run row17503Orientation.signs 3 0xa28582a02130))).map Grid.toRows)
private def box17503_15_gram1384_run80 : Option (Grid 11) := box17503_15_gram1384_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1384_run80_eq : (box17503_15_gram1384_run72.bind (run row17503Orientation.signs 3 0xa28582a02130)) = box17503_15_gram1384_run80 := by decide +kernel

private theorem box17503_15_gram1384_run : box17503_15_gram1378_right.bind (run row17503Orientation.signs 83 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285918482a140a1a08184a02130a2103210) = box17503_15_gram1384_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285918482a140a1a08184a02130a2103210 box17503_15_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 67 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285 box17503_15_gram1384_run8_eq (run_from_eq row17503Orientation.signs 8 59 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a4 box17503_15_gram1384_run16_eq (run_from_eq row17503Orientation.signs 8 51 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a285 box17503_15_gram1384_run24_eq (run_from_eq row17503Orientation.signs 8 43 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a0213043103210 box17503_15_gram1384_run32_eq (run_from_eq row17503Orientation.signs 8 35 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8 box17503_15_gram1384_run40_eq (run_from_eq row17503Orientation.signs 8 27 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a285 box17503_15_gram1384_run48_eq (run_from_eq row17503Orientation.signs 8 19 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a285 box17503_15_gram1384_run56_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a285 box17503_15_gram1384_run64_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a021303210a285403182a0213043103210a285 box17503_15_gram1384_run72_eq (box17503_15_gram1384_run80_eq))))))))))

private def box17503_15_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1384_run80 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1384_left : Option (Grid 11) := box17503_15_gram1384_leftRows.map Grid.ofRows
private theorem box17503_15_gram1384_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1384_run80 0 0 1 8 (81750876334516) false = box17503_15_gram1384_left := by decide +kernel

private def box17503_15_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1384_run80 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1384_right : Option (Grid 11) := box17503_15_gram1384_rightRows.map Grid.ofRows
private theorem box17503_15_gram1384_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1384_run80 0 0 1 8 (81750876334516) true = box17503_15_gram1384_right := by decide +kernel

private def box17503_15_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_15_gram1385_run0 : Option (Grid 11) := box17503_15_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1385_run0_eq : (box17503_15_gram1384_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_15_gram1385_run0 := by decide +kernel

private theorem box17503_15_gram1385_run : box17503_15_gram1384_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_15_gram1385_run0 :=
  box17503_15_gram1385_run0_eq

def box17503_15_gram1385 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_15_gram1385_checked : box17503_15_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1384_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1385_run (by decide +kernel)

private def box17503_15_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1384_right.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a3819381a08190814081803184a082a03210))).map Grid.toRows)
private def box17503_15_gram1386_run0 : Option (Grid 11) := box17503_15_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run0_eq : (box17503_15_gram1384_right.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a3819381a08190814081803184a082a03210)) = box17503_15_gram1386_run0 := by decide +kernel

private def box17503_15_gram1386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run0.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a381))).map Grid.toRows)
private def box17503_15_gram1386_run8 : Option (Grid 11) := box17503_15_gram1386_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run8_eq : (box17503_15_gram1386_run0.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a381)) = box17503_15_gram1386_run8 := by decide +kernel

private def box17503_15_gram1386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run8.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0))).map Grid.toRows)
private def box17503_15_gram1386_run16 : Option (Grid 11) := box17503_15_gram1386_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run16_eq : (box17503_15_gram1386_run8.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0)) = box17503_15_gram1386_run16 := by decide +kernel

private def box17503_15_gram1386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run16.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a285))).map Grid.toRows)
private def box17503_15_gram1386_run24 : Option (Grid 11) := box17503_15_gram1386_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run24_eq : (box17503_15_gram1386_run16.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a285)) = box17503_15_gram1386_run24 := by decide +kernel

private def box17503_15_gram1386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run24.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081))).map Grid.toRows)
private def box17503_15_gram1386_run32 : Option (Grid 11) := box17503_15_gram1386_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run32_eq : (box17503_15_gram1386_run24.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081)) = box17503_15_gram1386_run32 := by decide +kernel

private def box17503_15_gram1386_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run32.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a940))).map Grid.toRows)
private def box17503_15_gram1386_run40 : Option (Grid 11) := box17503_15_gram1386_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run40_eq : (box17503_15_gram1386_run32.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a940)) = box17503_15_gram1386_run40 := by decide +kernel

private def box17503_15_gram1386_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run40.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a490626032))).map Grid.toRows)
private def box17503_15_gram1386_run48 : Option (Grid 11) := box17503_15_gram1386_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run48_eq : (box17503_15_gram1386_run40.bind (run row17503Orientation.signs 8 0x903193219180213093103210219891a490626032)) = box17503_15_gram1386_run48 := by decide +kernel

private def box17503_15_gram1386_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1386_run48.bind (run row17503Orientation.signs 2 0x90319321))).map Grid.toRows)
private def box17503_15_gram1386_run56 : Option (Grid 11) := box17503_15_gram1386_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1386_run56_eq : (box17503_15_gram1386_run48.bind (run row17503Orientation.signs 2 0x90319321)) = box17503_15_gram1386_run56 := by decide +kernel

private theorem box17503_15_gram1386_run : box17503_15_gram1384_right.bind (run row17503Orientation.signs 58 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a3819381a08190814081803184a082a03210) = box17503_15_gram1386_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a3819381a08190814081803184a082a03210 box17503_15_gram1386_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a381 box17503_15_gram1386_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0 box17503_15_gram1386_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a285 box17503_15_gram1386_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081 box17503_15_gram1386_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a940 box17503_15_gram1386_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x903193219180213093103210219891a490626032 box17503_15_gram1386_run48_eq (box17503_15_gram1386_run56_eq)))))))

def box17503_15_gram1386 : Tree 11 := .close 58 0x903193219180213093103210219891a49062603292a19381908182a032a0a9809180a94021302198a28591a49062603292a19081403182a032a0a9809180a9404310a28591a49062438190814081923184a082a0a980a28591a49062603292a1a981a3819381a08190814081803184a082a03210
private theorem box17503_15_gram1386_checked : box17503_15_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1384_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1386_run (by decide +kernel)

def box17503_15_gram1384 : Tree 11 := .split 83 0xa28582a021303210a285403182a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a0213043103210a2854381403184a082a021304310321021a8a2854381403184a082a021304310321021a8a28591a4a981403182a04310a28591a482a1a981403121303210a28591a482a1a9814381904184a021a04310a285918482a140a1a08184a02130a2103210 1 8 (81750876334516) box17503_15_gram1385 box17503_15_gram1386
private theorem box17503_15_gram1384_checked : box17503_15_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1378_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1384_run box17503_15_gram1384_left_eq box17503_15_gram1384_right_eq box17503_15_gram1385_checked box17503_15_gram1386_checked

def box17503_15_gram1378 : Tree 11 := .split 10 0x2130321021a040a1a081a04140814031438184a1 8 10 (-78309170554478) box17503_15_gram1379 box17503_15_gram1384
private theorem box17503_15_gram1378_checked : box17503_15_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1377_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1378_run box17503_15_gram1378_left_eq box17503_15_gram1378_right_eq box17503_15_gram1379_checked box17503_15_gram1384_checked

private def box17503_15_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1377_right.bind (run row17503Orientation.signs 2 0x40a1a041))).map Grid.toRows)
private def box17503_15_gram1387_run0 : Option (Grid 11) := box17503_15_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1387_run0_eq : (box17503_15_gram1377_right.bind (run row17503Orientation.signs 2 0x40a1a041)) = box17503_15_gram1387_run0 := by decide +kernel

private theorem box17503_15_gram1387_run : box17503_15_gram1377_right.bind (run row17503Orientation.signs 2 0x40a1a041) = box17503_15_gram1387_run0 :=
  box17503_15_gram1387_run0_eq

private def box17503_15_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1387_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram1387_left : Option (Grid 11) := box17503_15_gram1387_leftRows.map Grid.ofRows
private theorem box17503_15_gram1387_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1387_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram1387_left := by decide +kernel

private def box17503_15_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1387_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram1387_right : Option (Grid 11) := box17503_15_gram1387_rightRows.map Grid.ofRows
private theorem box17503_15_gram1387_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1387_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram1387_right := by decide +kernel

private theorem box17503_15_gram1388_run : box17503_15_gram1387_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1387_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1387_left

private def box17503_15_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1387_left 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1388_left : Option (Grid 11) := box17503_15_gram1388_leftRows.map Grid.ofRows
private theorem box17503_15_gram1388_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1387_left 0 0 1 8 (81750876334516) false = box17503_15_gram1388_left := by decide +kernel

private def box17503_15_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1387_left 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1388_right : Option (Grid 11) := box17503_15_gram1388_rightRows.map Grid.ofRows
private theorem box17503_15_gram1388_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1387_left 0 0 1 8 (81750876334516) true = box17503_15_gram1388_right := by decide +kernel

private def box17503_15_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1388_left.bind (run row17503Orientation.signs 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980a250431050a850a240a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1389_run0 : Option (Grid 11) := box17503_15_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1389_run0_eq : (box17503_15_gram1388_left.bind (run row17503Orientation.signs 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980a250431050a850a240a1a381a0818031)) = box17503_15_gram1389_run0 := by decide +kernel

private def box17503_15_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1389_run0.bind (run row17503Orientation.signs 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980))).map Grid.toRows)
private def box17503_15_gram1389_run8 : Option (Grid 11) := box17503_15_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1389_run8_eq : (box17503_15_gram1389_run0.bind (run row17503Orientation.signs 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980)) = box17503_15_gram1389_run8 := by decide +kernel

private def box17503_15_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1389_run8.bind (run row17503Orientation.signs 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384))).map Grid.toRows)
private def box17503_15_gram1389_run16 : Option (Grid 11) := box17503_15_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1389_run16_eq : (box17503_15_gram1389_run8.bind (run row17503Orientation.signs 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384)) = box17503_15_gram1389_run16 := by decide +kernel

private def box17503_15_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1389_run16.bind (run row17503Orientation.signs 8 0x90a2a940a28590849062603292314031))).map Grid.toRows)
private def box17503_15_gram1389_run24 : Option (Grid 11) := box17503_15_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1389_run24_eq : (box17503_15_gram1389_run16.bind (run row17503Orientation.signs 8 0x90a2a940a28590849062603292314031)) = box17503_15_gram1389_run24 := by decide +kernel

private theorem box17503_15_gram1389_run : box17503_15_gram1388_left.bind (run row17503Orientation.signs 32 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980a250431050a850a240a1a381a0818031) = box17503_15_gram1389_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980a250431050a850a240a1a381a0818031 box17503_15_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980 box17503_15_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384 box17503_15_gram1389_run16_eq (box17503_15_gram1389_run24_eq)))

def box17503_15_gram1389 : Tree 11 := .close 32 0x90a2a940a2859084906260329231403184a082a032a0213043103210a2859384918443814081904184a082a021a0a980a250431050a850a240a1a381a0818031
private theorem box17503_15_gram1389_checked : box17503_15_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1388_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1389_run (by decide +kernel)

private def box17503_15_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1388_right.bind (run row17503Orientation.signs 8 0x519895809081918484a04081904184a09184408184a050a8a08140818031))).map Grid.toRows)
private def box17503_15_gram1390_run0 : Option (Grid 11) := box17503_15_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1390_run0_eq : (box17503_15_gram1388_right.bind (run row17503Orientation.signs 8 0x519895809081918484a04081904184a09184408184a050a8a08140818031)) = box17503_15_gram1390_run0 := by decide +kernel

private def box17503_15_gram1390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1390_run0.bind (run row17503Orientation.signs 7 0x519895809081918484a040819041))).map Grid.toRows)
private def box17503_15_gram1390_run8 : Option (Grid 11) := box17503_15_gram1390_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1390_run8_eq : (box17503_15_gram1390_run0.bind (run row17503Orientation.signs 7 0x519895809081918484a040819041)) = box17503_15_gram1390_run8 := by decide +kernel

private theorem box17503_15_gram1390_run : box17503_15_gram1388_right.bind (run row17503Orientation.signs 15 0x519895809081918484a04081904184a09184408184a050a8a08140818031) = box17503_15_gram1390_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x519895809081918484a04081904184a09184408184a050a8a08140818031 box17503_15_gram1390_run0_eq (box17503_15_gram1390_run8_eq)

private def box17503_15_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1390_run8 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1390_left : Option (Grid 11) := box17503_15_gram1390_leftRows.map Grid.ofRows
private theorem box17503_15_gram1390_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1390_run8 0 0 1 10 (139702372770378) false = box17503_15_gram1390_left := by decide +kernel

private def box17503_15_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1390_run8 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1390_right : Option (Grid 11) := box17503_15_gram1390_rightRows.map Grid.ofRows
private theorem box17503_15_gram1390_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1390_run8 0 0 1 10 (139702372770378) true = box17503_15_gram1390_right := by decide +kernel

private def box17503_15_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1390_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a09580a285918482a0a28584a082a090844081a25184a021a051a850a8a081))).map Grid.toRows)
private def box17503_15_gram1391_run0 : Option (Grid 11) := box17503_15_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1391_run0_eq : (box17503_15_gram1390_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a09580a285918482a0a28584a082a090844081a25184a021a051a850a8a081)) = box17503_15_gram1391_run0 := by decide +kernel

private def box17503_15_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1391_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a09580a285918482a0a28584a082a0))).map Grid.toRows)
private def box17503_15_gram1391_run8 : Option (Grid 11) := box17503_15_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1391_run8_eq : (box17503_15_gram1391_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a09580a285918482a0a28584a082a0)) = box17503_15_gram1391_run8 := by decide +kernel

private def box17503_15_gram1391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1391_run8.bind (run row17503Orientation.signs 6 0x40988094905292a1a9814081))).map Grid.toRows)
private def box17503_15_gram1391_run16 : Option (Grid 11) := box17503_15_gram1391_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1391_run16_eq : (box17503_15_gram1391_run8.bind (run row17503Orientation.signs 6 0x40988094905292a1a9814081)) = box17503_15_gram1391_run16 := by decide +kernel

private theorem box17503_15_gram1391_run : box17503_15_gram1390_left.bind (run row17503Orientation.signs 22 0x40988094905292a1a981408121a09580a285918482a0a28584a082a090844081a25184a021a051a850a8a081) = box17503_15_gram1391_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40988094905292a1a981408121a09580a285918482a0a28584a082a090844081a25184a021a051a850a8a081 box17503_15_gram1391_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905292a1a981408121a09580a285918482a0a28584a082a0 box17503_15_gram1391_run8_eq (box17503_15_gram1391_run16_eq))

def box17503_15_gram1391 : Tree 11 := .close 22 0x40988094905292a1a981408121a09580a285918482a0a28584a082a090844081a25184a021a051a850a8a081
private theorem box17503_15_gram1391_checked : box17503_15_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1390_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1391_run (by decide +kernel)

private def box17503_15_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1390_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a28582a0a28582a04081a2515198918484a051a8a041))).map Grid.toRows)
private def box17503_15_gram1392_run0 : Option (Grid 11) := box17503_15_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1392_run0_eq : (box17503_15_gram1390_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a28582a0a28582a04081a2515198918484a051a8a041)) = box17503_15_gram1392_run0 := by decide +kernel

private def box17503_15_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1392_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1392_run8 : Option (Grid 11) := box17503_15_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1392_run8_eq : (box17503_15_gram1392_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a28582a0a285)) = box17503_15_gram1392_run8 := by decide +kernel

private def box17503_15_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1392_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_15_gram1392_run16 : Option (Grid 11) := box17503_15_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1392_run16_eq : (box17503_15_gram1392_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_15_gram1392_run16 := by decide +kernel

private theorem box17503_15_gram1392_run : box17503_15_gram1390_right.bind (run row17503Orientation.signs 18 0x4098809490a2905292a121a0a980a28582a0a28582a04081a2515198918484a051a8a041) = box17503_15_gram1392_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a121a0a980a28582a0a28582a04081a2515198918484a051a8a041 box17503_15_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a121a0a980a28582a0a285 box17503_15_gram1392_run8_eq (box17503_15_gram1392_run16_eq))

def box17503_15_gram1392 : Tree 11 := .close 18 0x4098809490a2905292a121a0a980a28582a0a28582a04081a2515198918484a051a8a041
private theorem box17503_15_gram1392_checked : box17503_15_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1390_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1392_run (by decide +kernel)

def box17503_15_gram1390 : Tree 11 := .split 15 0x519895809081918484a04081904184a09184408184a050a8a08140818031 1 10 (139702372770378) box17503_15_gram1391 box17503_15_gram1392
private theorem box17503_15_gram1390_checked : box17503_15_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1388_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1390_run box17503_15_gram1390_left_eq box17503_15_gram1390_right_eq box17503_15_gram1391_checked box17503_15_gram1392_checked

def box17503_15_gram1388 : Tree 11 := .split 0 0x0 1 8 (81750876334516) box17503_15_gram1389 box17503_15_gram1390
private theorem box17503_15_gram1388_checked : box17503_15_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1387_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1388_run box17503_15_gram1388_left_eq box17503_15_gram1388_right_eq box17503_15_gram1389_checked box17503_15_gram1390_checked

private def box17503_15_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1387_right.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031431040314310403143104381408184a1))).map Grid.toRows)
private def box17503_15_gram1393_run0 : Option (Grid 11) := box17503_15_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1393_run0_eq : (box17503_15_gram1387_right.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031431040314310403143104381408184a1)) = box17503_15_gram1393_run0 := by decide +kernel

private def box17503_15_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1393_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031))).map Grid.toRows)
private def box17503_15_gram1393_run8 : Option (Grid 11) := box17503_15_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1393_run8_eq : (box17503_15_gram1393_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031)) = box17503_15_gram1393_run8 := by decide +kernel

private def box17503_15_gram1393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1393_run8.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a04310))).map Grid.toRows)
private def box17503_15_gram1393_run16 : Option (Grid 11) := box17503_15_gram1393_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1393_run16_eq : (box17503_15_gram1393_run8.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a04310)) = box17503_15_gram1393_run16 := by decide +kernel

private def box17503_15_gram1393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1393_run16.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_15_gram1393_run24 : Option (Grid 11) := box17503_15_gram1393_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1393_run24_eq : (box17503_15_gram1393_run16.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104381403184a0)) = box17503_15_gram1393_run24 := by decide +kernel

private def box17503_15_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1393_run24.bind (run row17503Orientation.signs 3 0x4381403184a0))).map Grid.toRows)
private def box17503_15_gram1393_run32 : Option (Grid 11) := box17503_15_gram1393_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1393_run32_eq : (box17503_15_gram1393_run24.bind (run row17503Orientation.signs 3 0x4381403184a0)) = box17503_15_gram1393_run32 := by decide +kernel

private theorem box17503_15_gram1393_run : box17503_15_gram1387_right.bind (run row17503Orientation.signs 35 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031431040314310403143104381408184a1) = box17503_15_gram1393_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031431040314310403143104381408184a1 box17503_15_gram1393_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031 box17503_15_gram1393_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a04310 box17503_15_gram1393_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x4381403184a043104381403184a043104381403184a0 box17503_15_gram1393_run24_eq (box17503_15_gram1393_run32_eq))))

private def box17503_15_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1393_run32 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1393_left : Option (Grid 11) := box17503_15_gram1393_leftRows.map Grid.ofRows
private theorem box17503_15_gram1393_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1393_run32 0 0 1 8 (81750876334516) false = box17503_15_gram1393_left := by decide +kernel

private def box17503_15_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1393_run32 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1393_right : Option (Grid 11) := box17503_15_gram1393_rightRows.map Grid.ofRows
private theorem box17503_15_gram1393_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1393_run32 0 0 1 8 (81750876334516) true = box17503_15_gram1393_right := by decide +kernel

private def box17503_15_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1393_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818041))).map Grid.toRows)
private def box17503_15_gram1394_run0 : Option (Grid 11) := box17503_15_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1394_run0_eq : (box17503_15_gram1393_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818041)) = box17503_15_gram1394_run0 := by decide +kernel

private theorem box17503_15_gram1394_run : box17503_15_gram1393_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818041) = box17503_15_gram1394_run0 :=
  box17503_15_gram1394_run0_eq

def box17503_15_gram1394 : Tree 11 := .close 6 0x8041403184a04381a0818041
private theorem box17503_15_gram1394_checked : box17503_15_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1393_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1394_run (by decide +kernel)

private def box17503_15_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1393_right.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250431050a84381a0818031403184a04310))).map Grid.toRows)
private def box17503_15_gram1395_run0 : Option (Grid 11) := box17503_15_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run0_eq : (box17503_15_gram1393_right.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250431050a84381a0818031403184a04310)) = box17503_15_gram1395_run0 := by decide +kernel

private def box17503_15_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run0.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250))).map Grid.toRows)
private def box17503_15_gram1395_run8 : Option (Grid 11) := box17503_15_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run8_eq : (box17503_15_gram1395_run0.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250)) = box17503_15_gram1395_run8 := by decide +kernel

private def box17503_15_gram1395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run8.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a2859184))).map Grid.toRows)
private def box17503_15_gram1395_run16 : Option (Grid 11) := box17503_15_gram1395_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run16_eq : (box17503_15_gram1395_run8.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a2859184)) = box17503_15_gram1395_run16 := by decide +kernel

private def box17503_15_gram1395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run16.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031))).map Grid.toRows)
private def box17503_15_gram1395_run24 : Option (Grid 11) := box17503_15_gram1395_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run24_eq : (box17503_15_gram1395_run16.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031)) = box17503_15_gram1395_run24 := by decide +kernel

private def box17503_15_gram1395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run24.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310))).map Grid.toRows)
private def box17503_15_gram1395_run32 : Option (Grid 11) := box17503_15_gram1395_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run32_eq : (box17503_15_gram1395_run24.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310)) = box17503_15_gram1395_run32 := by decide +kernel

private def box17503_15_gram1395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run32.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231))).map Grid.toRows)
private def box17503_15_gram1395_run40 : Option (Grid 11) := box17503_15_gram1395_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run40_eq : (box17503_15_gram1395_run32.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231)) = box17503_15_gram1395_run40 := by decide +kernel

private def box17503_15_gram1395_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run40.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a9403240))).map Grid.toRows)
private def box17503_15_gram1395_run48 : Option (Grid 11) := box17503_15_gram1395_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run48_eq : (box17503_15_gram1395_run40.bind (run row17503Orientation.signs 8 0x9084409393a290a243929381a341403184a092a042a09180a9403240)) = box17503_15_gram1395_run48 := by decide +kernel

private def box17503_15_gram1395_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1395_run48.bind (run row17503Orientation.signs 6 0x9084409393a290a243929381))).map Grid.toRows)
private def box17503_15_gram1395_run56 : Option (Grid 11) := box17503_15_gram1395_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1395_run56_eq : (box17503_15_gram1395_run48.bind (run row17503Orientation.signs 6 0x9084409393a290a243929381)) = box17503_15_gram1395_run56 := by decide +kernel

private theorem box17503_15_gram1395_run : box17503_15_gram1393_right.bind (run row17503Orientation.signs 62 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250431050a84381a0818031403184a04310) = box17503_15_gram1395_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250431050a84381a0818031403184a04310 box17503_15_gram1395_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250 box17503_15_gram1395_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a2859184 box17503_15_gram1395_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031 box17503_15_gram1395_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310 box17503_15_gram1395_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231 box17503_15_gram1395_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x9084409393a290a243929381a341403184a092a042a09180a9403240 box17503_15_gram1395_run48_eq (box17503_15_gram1395_run56_eq)))))))

def box17503_15_gram1395 : Tree 11 := .close 62 0x9084409393a290a243929381a341403184a092a042a09180a940324043104298a28591849084905243819231403184a082a042a032a0958021304310a28591849084a98193814381a3419031403184a082a032a043103210a285918493814381a341403184a082a021a0a250431050a84381a0818031403184a04310
private theorem box17503_15_gram1395_checked : box17503_15_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1393_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1395_run (by decide +kernel)

def box17503_15_gram1393 : Tree 11 := .split 35 0x4381403184a043104381403184a043104381403184a043104381403184a04381403184a043104031438184a0431040a1a081a0414031431040314310403143104381408184a1 1 8 (81750876334516) box17503_15_gram1394 box17503_15_gram1395
private theorem box17503_15_gram1393_checked : box17503_15_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1387_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1393_run box17503_15_gram1393_left_eq box17503_15_gram1393_right_eq box17503_15_gram1394_checked box17503_15_gram1395_checked

def box17503_15_gram1387 : Tree 11 := .split 2 0x40a1a041 8 10 (-78309170554478) box17503_15_gram1388 box17503_15_gram1393
private theorem box17503_15_gram1387_checked : box17503_15_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1377_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1387_run box17503_15_gram1387_left_eq box17503_15_gram1387_right_eq box17503_15_gram1388_checked box17503_15_gram1393_checked

def box17503_15_gram1377 : Tree 11 := .split 1 0x8031 1 10 (127423732327198) box17503_15_gram1378 box17503_15_gram1387
private theorem box17503_15_gram1377_checked : box17503_15_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1375_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1377_run box17503_15_gram1377_left_eq box17503_15_gram1377_right_eq box17503_15_gram1378_checked box17503_15_gram1387_checked

def box17503_15_gram1375 : Tree 11 := .split 0 0x0 1 8 (57881936604164) box17503_15_gram1376 box17503_15_gram1377
private theorem box17503_15_gram1375_checked : box17503_15_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1374_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1375_run box17503_15_gram1375_left_eq box17503_15_gram1375_right_eq box17503_15_gram1376_checked box17503_15_gram1377_checked

private theorem box17503_15_gram1396_run : box17503_15_gram1374_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1374_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1374_right

private def box17503_15_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1374_right 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram1396_left : Option (Grid 11) := box17503_15_gram1396_leftRows.map Grid.ofRows
private theorem box17503_15_gram1396_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1374_right 0 0 1 8 (57881936604164) false = box17503_15_gram1396_left := by decide +kernel

private def box17503_15_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1374_right 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram1396_right : Option (Grid 11) := box17503_15_gram1396_rightRows.map Grid.ofRows
private theorem box17503_15_gram1396_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1374_right 0 0 1 8 (57881936604164) true = box17503_15_gram1396_right := by decide +kernel

private def box17503_15_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1396_left.bind (run row17503Orientation.signs 5 0xa041a18080a3a381a081))).map Grid.toRows)
private def box17503_15_gram1397_run0 : Option (Grid 11) := box17503_15_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1397_run0_eq : (box17503_15_gram1396_left.bind (run row17503Orientation.signs 5 0xa041a18080a3a381a081)) = box17503_15_gram1397_run0 := by decide +kernel

private theorem box17503_15_gram1397_run : box17503_15_gram1396_left.bind (run row17503Orientation.signs 5 0xa041a18080a3a381a081) = box17503_15_gram1397_run0 :=
  box17503_15_gram1397_run0_eq

def box17503_15_gram1397 : Tree 11 := .close 5 0xa041a18080a3a381a081
private theorem box17503_15_gram1397_checked : box17503_15_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1396_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1397_run (by decide +kernel)

private def box17503_15_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1396_right.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a04081403121a04381a081a08384a18031))).map Grid.toRows)
private def box17503_15_gram1398_run0 : Option (Grid 11) := box17503_15_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1398_run0_eq : (box17503_15_gram1396_right.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a04081403121a04381a081a08384a18031)) = box17503_15_gram1398_run0 := by decide +kernel

private def box17503_15_gram1398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_run0.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a0))).map Grid.toRows)
private def box17503_15_gram1398_run8 : Option (Grid 11) := box17503_15_gram1398_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1398_run8_eq : (box17503_15_gram1398_run0.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a0)) = box17503_15_gram1398_run8 := by decide +kernel

private def box17503_15_gram1398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_run8.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_15_gram1398_run16 : Option (Grid 11) := box17503_15_gram1398_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1398_run16_eq : (box17503_15_gram1398_run8.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a0)) = box17503_15_gram1398_run16 := by decide +kernel

private def box17503_15_gram1398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_run16.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a0))).map Grid.toRows)
private def box17503_15_gram1398_run24 : Option (Grid 11) := box17503_15_gram1398_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1398_run24_eq : (box17503_15_gram1398_run16.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a0)) = box17503_15_gram1398_run24 := by decide +kernel

private def box17503_15_gram1398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_run24.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a043103210438180414031))).map Grid.toRows)
private def box17503_15_gram1398_run32 : Option (Grid 11) := box17503_15_gram1398_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1398_run32_eq : (box17503_15_gram1398_run24.bind (run row17503Orientation.signs 8 0x43818041403184a02130431043818041403184a043103210438180414031)) = box17503_15_gram1398_run32 := by decide +kernel

private def box17503_15_gram1398_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_run32.bind (run row17503Orientation.signs 7 0x43818041403184a0213043104381))).map Grid.toRows)
private def box17503_15_gram1398_run40 : Option (Grid 11) := box17503_15_gram1398_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1398_run40_eq : (box17503_15_gram1398_run32.bind (run row17503Orientation.signs 7 0x43818041403184a0213043104381)) = box17503_15_gram1398_run40 := by decide +kernel

private theorem box17503_15_gram1398_run : box17503_15_gram1396_right.bind (run row17503Orientation.signs 47 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a04081403121a04381a081a08384a18031) = box17503_15_gram1398_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a04081403121a04381a081a08384a18031 box17503_15_gram1398_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a0 box17503_15_gram1398_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a0 box17503_15_gram1398_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a0 box17503_15_gram1398_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x43818041403184a02130431043818041403184a043103210438180414031 box17503_15_gram1398_run32_eq (box17503_15_gram1398_run40_eq)))))

private def box17503_15_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1398_run40 0 0 1 10 (127423732327198) false).map Grid.toRows)
private def box17503_15_gram1398_left : Option (Grid 11) := box17503_15_gram1398_leftRows.map Grid.ofRows
private theorem box17503_15_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1398_run40 0 0 1 10 (127423732327198) false = box17503_15_gram1398_left := by decide +kernel

private def box17503_15_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1398_run40 0 0 1 10 (127423732327198) true).map Grid.toRows)
private def box17503_15_gram1398_right : Option (Grid 11) := box17503_15_gram1398_rightRows.map Grid.ofRows
private theorem box17503_15_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1398_run40 0 0 1 10 (127423732327198) true = box17503_15_gram1398_right := by decide +kernel

private def box17503_15_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731))).map Grid.toRows)
private def box17503_15_gram1399_run0 : Option (Grid 11) := box17503_15_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1399_run0_eq : (box17503_15_gram1398_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731)) = box17503_15_gram1399_run0 := by decide +kernel

private theorem box17503_15_gram1399_run : box17503_15_gram1398_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731) = box17503_15_gram1399_run0 :=
  box17503_15_gram1399_run0_eq

def box17503_15_gram1399 : Tree 11 := .close 4 0xa87387a1a3418731
private theorem box17503_15_gram1399_checked : box17503_15_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1398_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1399_run (by decide +kernel)

private def box17503_15_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1398_right.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a3402130431032104381a04180418431403184a021a04310))).map Grid.toRows)
private def box17503_15_gram1400_run0 : Option (Grid 11) := box17503_15_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1400_run0_eq : (box17503_15_gram1398_right.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a3402130431032104381a04180418431403184a021a04310)) = box17503_15_gram1400_run0 := by decide +kernel

private def box17503_15_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1400_run0.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a340213043103210))).map Grid.toRows)
private def box17503_15_gram1400_run8 : Option (Grid 11) := box17503_15_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1400_run8_eq : (box17503_15_gram1400_run0.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a340213043103210)) = box17503_15_gram1400_run8 := by decide +kernel

private def box17503_15_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1400_run8.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a34190418041873184314031))).map Grid.toRows)
private def box17503_15_gram1400_run16 : Option (Grid 11) := box17503_15_gram1400_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1400_run16_eq : (box17503_15_gram1400_run8.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a34190418041873184314031)) = box17503_15_gram1400_run16 := by decide +kernel

private def box17503_15_gram1400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1400_run16.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a38143))).map Grid.toRows)
private def box17503_15_gram1400_run24 : Option (Grid 11) := box17503_15_gram1400_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1400_run24_eq : (box17503_15_gram1400_run16.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a38143)) = box17503_15_gram1400_run24 := by decide +kernel

private def box17503_15_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1400_run24.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a1802130))).map Grid.toRows)
private def box17503_15_gram1400_run32 : Option (Grid 11) := box17503_15_gram1400_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1400_run32_eq : (box17503_15_gram1400_run24.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781804184319231403184a021a0a1802130)) = box17503_15_gram1400_run32 := by decide +kernel

private def box17503_15_gram1400_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1400_run32.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781))).map Grid.toRows)
private def box17503_15_gram1400_run40 : Option (Grid 11) := box17503_15_gram1400_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1400_run40_eq : (box17503_15_gram1400_run32.bind (run row17503Orientation.signs 8 0x90769084607363926092906260329781)) = box17503_15_gram1400_run40 := by decide +kernel

private theorem box17503_15_gram1400_run : box17503_15_gram1398_right.bind (run row17503Orientation.signs 48 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a3402130431032104381a04180418431403184a021a04310) = box17503_15_gram1400_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a3402130431032104381a04180418431403184a021a04310 box17503_15_gram1400_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a340213043103210 box17503_15_gram1400_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a34190418041873184314031 box17503_15_gram1400_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a38143 box17503_15_gram1400_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x90769084607363926092906260329781804184319231403184a021a0a1802130 box17503_15_gram1400_run32_eq (box17503_15_gram1400_run40_eq)))))

def box17503_15_gram1400 : Tree 11 := .close 48 0x90769084607363926092906260329781804184319231403184a021a0a18021304310321070a893849184908487a381434381a081a3419041804187318431403184a081a021a0a840a3402130431032104381a04180418431403184a021a04310
private theorem box17503_15_gram1400_checked : box17503_15_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1398_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1400_run (by decide +kernel)

def box17503_15_gram1398 : Tree 11 := .split 47 0x43818041403184a02130431043818041403184a04310321043818041403184a021304310321043818041403184a043104381403184a043104381403184a04381403184a0431040314310438184a04081403121a04381a081a08384a18031 1 10 (127423732327198) box17503_15_gram1399 box17503_15_gram1400
private theorem box17503_15_gram1398_checked : box17503_15_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1396_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1398_run box17503_15_gram1398_left_eq box17503_15_gram1398_right_eq box17503_15_gram1399_checked box17503_15_gram1400_checked

def box17503_15_gram1396 : Tree 11 := .split 0 0x0 1 8 (57881936604164) box17503_15_gram1397 box17503_15_gram1398
private theorem box17503_15_gram1396_checked : box17503_15_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1374_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1396_run box17503_15_gram1396_left_eq box17503_15_gram1396_right_eq box17503_15_gram1397_checked box17503_15_gram1398_checked

def box17503_15_gram1374 : Tree 11 := .split 0 0x0 8 10 (-53751889668118) box17503_15_gram1375 box17503_15_gram1396
theorem box17503_15_gram1374_checked : box17503_15_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1373_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1374_run box17503_15_gram1374_left_eq box17503_15_gram1374_right_eq box17503_15_gram1375_checked box17503_15_gram1396_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
