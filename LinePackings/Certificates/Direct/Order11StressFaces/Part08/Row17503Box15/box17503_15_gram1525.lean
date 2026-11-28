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
private theorem box17503_15_gram1525_run : box17503_15_gram1493_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1493_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1493_right

private def box17503_15_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1493_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1525_left : Option (Grid 11) := box17503_15_gram1525_leftRows.map Grid.ofRows
private theorem box17503_15_gram1525_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1493_right 0 0 1 8 (129488755795221) false = box17503_15_gram1525_left := by decide +kernel

private def box17503_15_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1493_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1525_right : Option (Grid 11) := box17503_15_gram1525_rightRows.map Grid.ofRows
private theorem box17503_15_gram1525_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1493_right 0 0 1 8 (129488755795221) true = box17503_15_gram1525_right := by decide +kernel

private def box17503_15_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1525_left.bind (run row17503Orientation.signs 8 0x908490419184408184a040a1a0818031))).map Grid.toRows)
private def box17503_15_gram1526_run0 : Option (Grid 11) := box17503_15_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1526_run0_eq : (box17503_15_gram1525_left.bind (run row17503Orientation.signs 8 0x908490419184408184a040a1a0818031)) = box17503_15_gram1526_run0 := by decide +kernel

private theorem box17503_15_gram1526_run : box17503_15_gram1525_left.bind (run row17503Orientation.signs 8 0x908490419184408184a040a1a0818031) = box17503_15_gram1526_run0 :=
  box17503_15_gram1526_run0_eq

private def box17503_15_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1526_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1526_left : Option (Grid 11) := box17503_15_gram1526_leftRows.map Grid.ofRows
private theorem box17503_15_gram1526_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1526_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1526_left := by decide +kernel

private def box17503_15_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1526_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1526_right : Option (Grid 11) := box17503_15_gram1526_rightRows.map Grid.ofRows
private theorem box17503_15_gram1526_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1526_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1526_right := by decide +kernel

private def box17503_15_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1526_left.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0a28582a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_15_gram1527_run0 : Option (Grid 11) := box17503_15_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run0_eq : (box17503_15_gram1526_left.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0a28582a04081a25184a051a850a8a081)) = box17503_15_gram1527_run0 := by decide +kernel

private def box17503_15_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1527_run0.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0))).map Grid.toRows)
private def box17503_15_gram1527_run8 : Option (Grid 11) := box17503_15_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run8_eq : (box17503_15_gram1527_run0.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0)) = box17503_15_gram1527_run8 := by decide +kernel

private def box17503_15_gram1527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1527_run8.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a285))).map Grid.toRows)
private def box17503_15_gram1527_run16 : Option (Grid 11) := box17503_15_gram1527_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run16_eq : (box17503_15_gram1527_run8.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a285)) = box17503_15_gram1527_run16 := by decide +kernel

private def box17503_15_gram1527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1527_run16.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a28591849582))).map Grid.toRows)
private def box17503_15_gram1527_run24 : Option (Grid 11) := box17503_15_gram1527_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run24_eq : (box17503_15_gram1527_run16.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a28591849582)) = box17503_15_gram1527_run24 := by decide +kernel

private def box17503_15_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1527_run24.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285))).map Grid.toRows)
private def box17503_15_gram1527_run32 : Option (Grid 11) := box17503_15_gram1527_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run32_eq : (box17503_15_gram1527_run24.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285)) = box17503_15_gram1527_run32 := by decide +kernel

private def box17503_15_gram1527_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1527_run32.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a94043103210))).map Grid.toRows)
private def box17503_15_gram1527_run40 : Option (Grid 11) := box17503_15_gram1527_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run40_eq : (box17503_15_gram1527_run32.bind (run row17503Orientation.signs 8 0x82a5a2948294429392a19381a92142a021a09180a94043103210)) = box17503_15_gram1527_run40 := by decide +kernel

private def box17503_15_gram1527_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1527_run40.bind (run row17503Orientation.signs 5 0x82a5a2948294429392a1))).map Grid.toRows)
private def box17503_15_gram1527_run48 : Option (Grid 11) := box17503_15_gram1527_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1527_run48_eq : (box17503_15_gram1527_run40.bind (run row17503Orientation.signs 5 0x82a5a2948294429392a1)) = box17503_15_gram1527_run48 := by decide +kernel

private theorem box17503_15_gram1527_run : box17503_15_gram1526_left.bind (run row17503Orientation.signs 53 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0a28582a04081a25184a051a850a8a081) = box17503_15_gram1527_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0a28582a04081a25184a051a850a8a081 box17503_15_gram1527_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0 box17503_15_gram1527_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a285 box17503_15_gram1527_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a28591849582 box17503_15_gram1527_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285 box17503_15_gram1527_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x82a5a2948294429392a19381a92142a021a09180a94043103210 box17503_15_gram1527_run40_eq (box17503_15_gram1527_run48_eq))))))

def box17503_15_gram1527 : Tree 11 := .close 53 0x82a5a2948294429392a19381a92142a021a09180a9404310321091a421a4905292a1a981a9204298a285905292a182a021a09580a2859184958292a1a9814381908184a082a021a0a2859184408184a082a0a285408184a082a0a28582a04081a25184a051a850a8a081
private theorem box17503_15_gram1527_checked : box17503_15_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1526_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1527_run (by decide +kernel)

private def box17503_15_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1526_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a091844081a25184a051a850a851a4a041))).map Grid.toRows)
private def box17503_15_gram1528_run0 : Option (Grid 11) := box17503_15_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1528_run0_eq : (box17503_15_gram1526_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a091844081a25184a051a850a851a4a041)) = box17503_15_gram1528_run0 := by decide +kernel

private def box17503_15_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1528_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a0))).map Grid.toRows)
private def box17503_15_gram1528_run8 : Option (Grid 11) := box17503_15_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1528_run8_eq : (box17503_15_gram1528_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a0)) = box17503_15_gram1528_run8 := by decide +kernel

private def box17503_15_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1528_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1528_run16 : Option (Grid 11) := box17503_15_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1528_run16_eq : (box17503_15_gram1528_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram1528_run16 := by decide +kernel

private theorem box17503_15_gram1528_run : box17503_15_gram1526_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a091844081a25184a051a850a851a4a041) = box17503_15_gram1528_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a091844081a25184a051a850a851a4a041 box17503_15_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a0 box17503_15_gram1528_run8_eq (box17503_15_gram1528_run16_eq))

private def box17503_15_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1528_run16 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1528_left : Option (Grid 11) := box17503_15_gram1528_leftRows.map Grid.ofRows
private theorem box17503_15_gram1528_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1528_run16 0 0 8 10 (-66030530111298) false = box17503_15_gram1528_left := by decide +kernel

private def box17503_15_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1528_run16 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1528_right : Option (Grid 11) := box17503_15_gram1528_rightRows.map Grid.ofRows
private theorem box17503_15_gram1528_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1528_run16 0 0 8 10 (-66030530111298) true = box17503_15_gram1528_right := by decide +kernel

private def box17503_15_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1528_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9819580a92050a8a28591849084905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_15_gram1529_run0 : Option (Grid 11) := box17503_15_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1529_run0_eq : (box17503_15_gram1528_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9819580a92050a8a28591849084905292a1a981408184a021a0)) = box17503_15_gram1529_run0 := by decide +kernel

private def box17503_15_gram1529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1529_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9819580a92050a8a285))).map Grid.toRows)
private def box17503_15_gram1529_run8 : Option (Grid 11) := box17503_15_gram1529_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1529_run8_eq : (box17503_15_gram1529_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9819580a92050a8a285)) = box17503_15_gram1529_run8 := by decide +kernel

private def box17503_15_gram1529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1529_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_15_gram1529_run16 : Option (Grid 11) := box17503_15_gram1529_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1529_run16_eq : (box17503_15_gram1529_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_15_gram1529_run16 := by decide +kernel

private theorem box17503_15_gram1529_run : box17503_15_gram1528_left.bind (run row17503Orientation.signs 18 0x4098809490a2905292a1a9819580a92050a8a28591849084905292a1a981408184a021a0) = box17503_15_gram1529_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a1a9819580a92050a8a28591849084905292a1a981408184a021a0 box17503_15_gram1529_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a1a9819580a92050a8a285 box17503_15_gram1529_run8_eq (box17503_15_gram1529_run16_eq))

def box17503_15_gram1529 : Tree 11 := .close 18 0x4098809490a2905292a1a9819580a92050a8a28591849084905292a1a981408184a021a0
private theorem box17503_15_gram1529_checked : box17503_15_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1528_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1529_run (by decide +kernel)

private def box17503_15_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1528_right.bind (run row17503Orientation.signs 8 0x814084104098905292a1a981408184a021a0958050a8a28591849084958292a1a081408184a082a021a0))).map Grid.toRows)
private def box17503_15_gram1530_run0 : Option (Grid 11) := box17503_15_gram1530_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1530_run0_eq : (box17503_15_gram1528_right.bind (run row17503Orientation.signs 8 0x814084104098905292a1a981408184a021a0958050a8a28591849084958292a1a081408184a082a021a0)) = box17503_15_gram1530_run0 := by decide +kernel

private def box17503_15_gram1530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1530_run0.bind (run row17503Orientation.signs 8 0x814084104098905292a1a981408184a021a0958050a8a2859184))).map Grid.toRows)
private def box17503_15_gram1530_run8 : Option (Grid 11) := box17503_15_gram1530_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1530_run8_eq : (box17503_15_gram1530_run0.bind (run row17503Orientation.signs 8 0x814084104098905292a1a981408184a021a0958050a8a2859184)) = box17503_15_gram1530_run8 := by decide +kernel

private def box17503_15_gram1530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1530_run8.bind (run row17503Orientation.signs 5 0x814084104098905292a1))).map Grid.toRows)
private def box17503_15_gram1530_run16 : Option (Grid 11) := box17503_15_gram1530_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1530_run16_eq : (box17503_15_gram1530_run8.bind (run row17503Orientation.signs 5 0x814084104098905292a1)) = box17503_15_gram1530_run16 := by decide +kernel

private theorem box17503_15_gram1530_run : box17503_15_gram1528_right.bind (run row17503Orientation.signs 21 0x814084104098905292a1a981408184a021a0958050a8a28591849084958292a1a081408184a082a021a0) = box17503_15_gram1530_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x814084104098905292a1a981408184a021a0958050a8a28591849084958292a1a081408184a082a021a0 box17503_15_gram1530_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x814084104098905292a1a981408184a021a0958050a8a2859184 box17503_15_gram1530_run8_eq (box17503_15_gram1530_run16_eq))

def box17503_15_gram1530 : Tree 11 := .close 21 0x814084104098905292a1a981408184a021a0958050a8a28591849084958292a1a081408184a082a021a0
private theorem box17503_15_gram1530_checked : box17503_15_gram1530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1528_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1530_run (by decide +kernel)

def box17503_15_gram1528 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a9809580a28591849081408184a082a091844081a25184a051a850a851a4a041 8 10 (-66030530111298) box17503_15_gram1529 box17503_15_gram1530
private theorem box17503_15_gram1528_checked : box17503_15_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1526_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1528_run box17503_15_gram1528_left_eq box17503_15_gram1528_right_eq box17503_15_gram1529_checked box17503_15_gram1530_checked

def box17503_15_gram1526 : Tree 11 := .split 8 0x908490419184408184a040a1a0818031 1 10 (139702372770378) box17503_15_gram1527 box17503_15_gram1528
private theorem box17503_15_gram1526_checked : box17503_15_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1525_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1526_run box17503_15_gram1526_left_eq box17503_15_gram1526_right_eq box17503_15_gram1527_checked box17503_15_gram1528_checked

private def box17503_15_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1525_right.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_15_gram1531_run0 : Option (Grid 11) := box17503_15_gram1531_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1531_run0_eq : (box17503_15_gram1525_right.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_15_gram1531_run0 := by decide +kernel

private theorem box17503_15_gram1531_run : box17503_15_gram1525_right.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_15_gram1531_run0 :=
  box17503_15_gram1531_run0_eq

private def box17503_15_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1531_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1531_left : Option (Grid 11) := box17503_15_gram1531_leftRows.map Grid.ofRows
private theorem box17503_15_gram1531_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1531_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1531_left := by decide +kernel

private def box17503_15_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1531_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1531_right : Option (Grid 11) := box17503_15_gram1531_rightRows.map Grid.ofRows
private theorem box17503_15_gram1531_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1531_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1531_right := by decide +kernel

private def box17503_15_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1531_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram1532_run0 : Option (Grid 11) := box17503_15_gram1532_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1532_run0_eq : (box17503_15_gram1531_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram1532_run0 := by decide +kernel

private theorem box17503_15_gram1532_run : box17503_15_gram1531_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram1532_run0 :=
  box17503_15_gram1532_run0_eq

private def box17503_15_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1532_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1532_left : Option (Grid 11) := box17503_15_gram1532_leftRows.map Grid.ofRows
private theorem box17503_15_gram1532_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1532_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1532_left := by decide +kernel

private def box17503_15_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1532_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1532_right : Option (Grid 11) := box17503_15_gram1532_rightRows.map Grid.ofRows
private theorem box17503_15_gram1532_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1532_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1532_right := by decide +kernel

private def box17503_15_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1532_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_15_gram1533_run0 : Option (Grid 11) := box17503_15_gram1533_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1533_run0_eq : (box17503_15_gram1532_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_15_gram1533_run0 := by decide +kernel

private def box17503_15_gram1533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1533_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_15_gram1533_run8 : Option (Grid 11) := box17503_15_gram1533_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1533_run8_eq : (box17503_15_gram1533_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_15_gram1533_run8 := by decide +kernel

private theorem box17503_15_gram1533_run : box17503_15_gram1532_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_15_gram1533_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a25151a8 box17503_15_gram1533_run0_eq (box17503_15_gram1533_run8_eq)

private def box17503_15_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1533_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1533_left : Option (Grid 11) := box17503_15_gram1533_leftRows.map Grid.ofRows
private theorem box17503_15_gram1533_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1533_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1533_left := by decide +kernel

private def box17503_15_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1533_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1533_right : Option (Grid 11) := box17503_15_gram1533_rightRows.map Grid.ofRows
private theorem box17503_15_gram1533_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1533_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1533_right := by decide +kernel

private def box17503_15_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1533_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1534_run0 : Option (Grid 11) := box17503_15_gram1534_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1534_run0_eq : (box17503_15_gram1533_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_15_gram1534_run0 := by decide +kernel

private def box17503_15_gram1534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1534_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_15_gram1534_run8 : Option (Grid 11) := box17503_15_gram1534_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1534_run8_eq : (box17503_15_gram1534_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_15_gram1534_run8 := by decide +kernel

private def box17503_15_gram1534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1534_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1534_run16 : Option (Grid 11) := box17503_15_gram1534_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1534_run16_eq : (box17503_15_gram1534_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1534_run16 := by decide +kernel

private theorem box17503_15_gram1534_run : box17503_15_gram1533_left.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_15_gram1534_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_15_gram1534_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_15_gram1534_run8_eq (box17503_15_gram1534_run16_eq))

def box17503_15_gram1534 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_15_gram1534_checked : box17503_15_gram1534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1533_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1534_run (by decide +kernel)

private def box17503_15_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1533_right.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a891a851a850a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram1535_run0 : Option (Grid 11) := box17503_15_gram1535_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1535_run0_eq : (box17503_15_gram1533_right.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a891a851a850a8a285918484a1a381a081803182a0)) = box17503_15_gram1535_run0 := by decide +kernel

private def box17503_15_gram1535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1535_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram1535_run8 : Option (Grid 11) := box17503_15_gram1535_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1535_run8_eq : (box17503_15_gram1535_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a891a851a8)) = box17503_15_gram1535_run8 := by decide +kernel

private def box17503_15_gram1535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1535_run8.bind (run row17503Orientation.signs 6 0xa84084104098905292859543))).map Grid.toRows)
private def box17503_15_gram1535_run16 : Option (Grid 11) := box17503_15_gram1535_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1535_run16_eq : (box17503_15_gram1535_run8.bind (run row17503Orientation.signs 6 0xa84084104098905292859543)) = box17503_15_gram1535_run16 := by decide +kernel

private theorem box17503_15_gram1535_run : box17503_15_gram1533_right.bind (run row17503Orientation.signs 22 0xa8408410409890529285954354a193814381408182a053a891a851a850a8a285918484a1a381a081803182a0) = box17503_15_gram1535_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa8408410409890529285954354a193814381408182a053a891a851a850a8a285918484a1a381a081803182a0 box17503_15_gram1535_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa8408410409890529285954354a193814381408182a053a891a851a8 box17503_15_gram1535_run8_eq (box17503_15_gram1535_run16_eq))

def box17503_15_gram1535 : Tree 11 := .close 22 0xa8408410409890529285954354a193814381408182a053a891a851a850a8a285918484a1a381a081803182a0
private theorem box17503_15_gram1535_checked : box17503_15_gram1535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1533_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1535_run (by decide +kernel)

def box17503_15_gram1533 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (141423225660397) box17503_15_gram1534 box17503_15_gram1535
private theorem box17503_15_gram1533_checked : box17503_15_gram1533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1532_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1533_run box17503_15_gram1533_left_eq box17503_15_gram1533_right_eq box17503_15_gram1534_checked box17503_15_gram1535_checked

private def box17503_15_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1532_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081))).map Grid.toRows)
private def box17503_15_gram1536_run0 : Option (Grid 11) := box17503_15_gram1536_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1536_run0_eq : (box17503_15_gram1532_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081)) = box17503_15_gram1536_run0 := by decide +kernel

private def box17503_15_gram1536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1536_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1536_run8 : Option (Grid 11) := box17503_15_gram1536_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1536_run8_eq : (box17503_15_gram1536_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram1536_run8 := by decide +kernel

private theorem box17503_15_gram1536_run : box17503_15_gram1532_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081) = box17503_15_gram1536_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081 box17503_15_gram1536_run0_eq (box17503_15_gram1536_run8_eq)

private def box17503_15_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1536_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1536_left : Option (Grid 11) := box17503_15_gram1536_leftRows.map Grid.ofRows
private theorem box17503_15_gram1536_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1536_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1536_left := by decide +kernel

private def box17503_15_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1536_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1536_right : Option (Grid 11) := box17503_15_gram1536_rightRows.map Grid.ofRows
private theorem box17503_15_gram1536_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1536_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1536_right := by decide +kernel

private def box17503_15_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1536_left.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a053a851a850a8918484a1a381a0814081803121a0))).map Grid.toRows)
private def box17503_15_gram1537_run0 : Option (Grid 11) := box17503_15_gram1537_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1537_run0_eq : (box17503_15_gram1536_left.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a053a851a850a8918484a1a381a0814081803121a0)) = box17503_15_gram1537_run0 := by decide +kernel

private def box17503_15_gram1537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1537_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a053a851a8))).map Grid.toRows)
private def box17503_15_gram1537_run8 : Option (Grid 11) := box17503_15_gram1537_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1537_run8_eq : (box17503_15_gram1537_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a192a1a98193814381408184a082a053a851a8)) = box17503_15_gram1537_run8 := by decide +kernel

private def box17503_15_gram1537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1537_run8.bind (run row17503Orientation.signs 7 0x8094905292859543958254a192a1))).map Grid.toRows)
private def box17503_15_gram1537_run16 : Option (Grid 11) := box17503_15_gram1537_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1537_run16_eq : (box17503_15_gram1537_run8.bind (run row17503Orientation.signs 7 0x8094905292859543958254a192a1)) = box17503_15_gram1537_run16 := by decide +kernel

private theorem box17503_15_gram1537_run : box17503_15_gram1536_left.bind (run row17503Orientation.signs 23 0x8094905292859543958254a192a1a98193814381408184a082a053a851a850a8918484a1a381a0814081803121a0) = box17503_15_gram1537_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292859543958254a192a1a98193814381408184a082a053a851a850a8918484a1a381a0814081803121a0 box17503_15_gram1537_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292859543958254a192a1a98193814381408184a082a053a851a8 box17503_15_gram1537_run8_eq (box17503_15_gram1537_run16_eq))

def box17503_15_gram1537 : Tree 11 := .close 23 0x8094905292859543958254a192a1a98193814381408184a082a053a851a850a8918484a1a381a0814081803121a0
private theorem box17503_15_gram1537_checked : box17503_15_gram1537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1536_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1537_run (by decide +kernel)

private def box17503_15_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1536_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a981a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1538_run0 : Option (Grid 11) := box17503_15_gram1538_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1538_run0_eq : (box17503_15_gram1536_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a981a381a0814081803182a0)) = box17503_15_gram1538_run0 := by decide +kernel

private def box17503_15_gram1538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1538_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285))).map Grid.toRows)
private def box17503_15_gram1538_run8 : Option (Grid 11) := box17503_15_gram1538_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1538_run8_eq : (box17503_15_gram1538_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285)) = box17503_15_gram1538_run8 := by decide +kernel

private def box17503_15_gram1538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1538_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a19381))).map Grid.toRows)
private def box17503_15_gram1538_run16 : Option (Grid 11) := box17503_15_gram1538_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1538_run16_eq : (box17503_15_gram1538_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a19381)) = box17503_15_gram1538_run16 := by decide +kernel

private def box17503_15_gram1538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1538_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a0))).map Grid.toRows)
private def box17503_15_gram1538_run24 : Option (Grid 11) := box17503_15_gram1538_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1538_run24_eq : (box17503_15_gram1538_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a0)) = box17503_15_gram1538_run24 := by decide +kernel

private def box17503_15_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1538_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a940))).map Grid.toRows)
private def box17503_15_gram1538_run32 : Option (Grid 11) := box17503_15_gram1538_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1538_run32_eq : (box17503_15_gram1538_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a0a980a940)) = box17503_15_gram1538_run32 := by decide +kernel

private theorem box17503_15_gram1538_run : box17503_15_gram1536_right.bind (run row17503Orientation.signs 40 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a981a381a0814081803182a0) = box17503_15_gram1538_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a981a381a0814081803182a0 box17503_15_gram1538_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285 box17503_15_gram1538_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a19381 box17503_15_gram1538_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a0 box17503_15_gram1538_run24_eq (box17503_15_gram1538_run32_eq))))

def box17503_15_gram1538 : Tree 11 := .close 40 0x905292a190a150a1a04191a0a980a94095402140429840989582905284a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a981a381a0814081803182a0
private theorem box17503_15_gram1538_checked : box17503_15_gram1538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1536_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1538_run (by decide +kernel)

def box17503_15_gram1536 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a28582a0a251904151a884a140a1a081 1 8 (141423225660397) box17503_15_gram1537 box17503_15_gram1538
private theorem box17503_15_gram1536_checked : box17503_15_gram1536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1532_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1536_run box17503_15_gram1536_left_eq box17503_15_gram1536_right_eq box17503_15_gram1537_checked box17503_15_gram1538_checked

def box17503_15_gram1532 : Tree 11 := .split 1 0xa081 8 10 (-66030530111298) box17503_15_gram1533 box17503_15_gram1536
private theorem box17503_15_gram1532_checked : box17503_15_gram1532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1531_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1532_run box17503_15_gram1532_left_eq box17503_15_gram1532_right_eq box17503_15_gram1533_checked box17503_15_gram1536_checked

private def box17503_15_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1531_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram1539_run0 : Option (Grid 11) := box17503_15_gram1539_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1539_run0_eq : (box17503_15_gram1531_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram1539_run0 := by decide +kernel

private theorem box17503_15_gram1539_run : box17503_15_gram1531_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram1539_run0 :=
  box17503_15_gram1539_run0_eq

private def box17503_15_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1539_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1539_left : Option (Grid 11) := box17503_15_gram1539_leftRows.map Grid.ofRows
private theorem box17503_15_gram1539_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1539_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1539_left := by decide +kernel

private def box17503_15_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1539_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1539_right : Option (Grid 11) := box17503_15_gram1539_rightRows.map Grid.ofRows
private theorem box17503_15_gram1539_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1539_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1539_right := by decide +kernel

private def box17503_15_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1539_left.bind (run row17503Orientation.signs 5 0x90414081a25151a884a1))).map Grid.toRows)
private def box17503_15_gram1540_run0 : Option (Grid 11) := box17503_15_gram1540_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1540_run0_eq : (box17503_15_gram1539_left.bind (run row17503Orientation.signs 5 0x90414081a25151a884a1)) = box17503_15_gram1540_run0 := by decide +kernel

private theorem box17503_15_gram1540_run : box17503_15_gram1539_left.bind (run row17503Orientation.signs 5 0x90414081a25151a884a1) = box17503_15_gram1540_run0 :=
  box17503_15_gram1540_run0_eq

private def box17503_15_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1540_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1540_left : Option (Grid 11) := box17503_15_gram1540_leftRows.map Grid.ofRows
private theorem box17503_15_gram1540_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1540_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1540_left := by decide +kernel

private def box17503_15_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1540_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1540_right : Option (Grid 11) := box17503_15_gram1540_rightRows.map Grid.ofRows
private theorem box17503_15_gram1540_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1540_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1540_right := by decide +kernel

private def box17503_15_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1540_left.bind (run row17503Orientation.signs 8 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram1541_run0 : Option (Grid 11) := box17503_15_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1541_run0_eq : (box17503_15_gram1540_left.bind (run row17503Orientation.signs 8 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a850a89184908484a1a381a08140818031)) = box17503_15_gram1541_run0 := by decide +kernel

private def box17503_15_gram1541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1541_run0.bind (run row17503Orientation.signs 8 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a8))).map Grid.toRows)
private def box17503_15_gram1541_run8 : Option (Grid 11) := box17503_15_gram1541_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1541_run8_eq : (box17503_15_gram1541_run0.bind (run row17503Orientation.signs 8 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a8)) = box17503_15_gram1541_run8 := by decide +kernel

private def box17503_15_gram1541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1541_run8.bind (run row17503Orientation.signs 8 0xa09290529081a94192a0a9809180a940a2859052928582a0a2859543))).map Grid.toRows)
private def box17503_15_gram1541_run16 : Option (Grid 11) := box17503_15_gram1541_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1541_run16_eq : (box17503_15_gram1541_run8.bind (run row17503Orientation.signs 8 0xa09290529081a94192a0a9809180a940a2859052928582a0a2859543)) = box17503_15_gram1541_run16 := by decide +kernel

private def box17503_15_gram1541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1541_run16.bind (run row17503Orientation.signs 6 0xa09290529081a94192a0a980))).map Grid.toRows)
private def box17503_15_gram1541_run24 : Option (Grid 11) := box17503_15_gram1541_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1541_run24_eq : (box17503_15_gram1541_run16.bind (run row17503Orientation.signs 6 0xa09290529081a94192a0a980)) = box17503_15_gram1541_run24 := by decide +kernel

private theorem box17503_15_gram1541_run : box17503_15_gram1540_left.bind (run row17503Orientation.signs 30 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a850a89184908484a1a381a08140818031) = box17503_15_gram1541_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a850a89184908484a1a381a08140818031 box17503_15_gram1541_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a8 box17503_15_gram1541_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa09290529081a94192a0a9809180a940a2859052928582a0a2859543 box17503_15_gram1541_run16_eq (box17503_15_gram1541_run24_eq)))

def box17503_15_gram1541 : Tree 11 := .close 30 0xa09290529081a94192a0a9809180a940a2859052928582a0a285954354a1a98193814381908182a053a851a850a89184908484a1a381a08140818031
private theorem box17503_15_gram1541_checked : box17503_15_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1540_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1541_run (by decide +kernel)

private def box17503_15_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1540_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram1542_run0 : Option (Grid 11) := box17503_15_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1542_run0_eq : (box17503_15_gram1540_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a891a851a850a8918484a1a381a0818031)) = box17503_15_gram1542_run0 := by decide +kernel

private def box17503_15_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1542_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a8))).map Grid.toRows)
private def box17503_15_gram1542_run8 : Option (Grid 11) := box17503_15_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1542_run8_eq : (box17503_15_gram1542_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a8)) = box17503_15_gram1542_run8 := by decide +kernel

private def box17503_15_gram1542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1542_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a943))).map Grid.toRows)
private def box17503_15_gram1542_run16 : Option (Grid 11) := box17503_15_gram1542_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1542_run16_eq : (box17503_15_gram1542_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a943)) = box17503_15_gram1542_run16 := by decide +kernel

private def box17503_15_gram1542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1542_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285))).map Grid.toRows)
private def box17503_15_gram1542_run24 : Option (Grid 11) := box17503_15_gram1542_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1542_run24_eq : (box17503_15_gram1542_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285)) = box17503_15_gram1542_run24 := by decide +kernel

private def box17503_15_gram1542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1542_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a940))).map Grid.toRows)
private def box17503_15_gram1542_run32 : Option (Grid 11) := box17503_15_gram1542_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1542_run32_eq : (box17503_15_gram1542_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a29081a940)) = box17503_15_gram1542_run32 := by decide +kernel

private def box17503_15_gram1542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1542_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1542_run40 : Option (Grid 11) := box17503_15_gram1542_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1542_run40_eq : (box17503_15_gram1542_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1542_run40 := by decide +kernel

private theorem box17503_15_gram1542_run : box17503_15_gram1540_right.bind (run row17503Orientation.signs 41 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a891a851a850a8918484a1a381a0818031) = box17503_15_gram1542_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a891a851a850a8918484a1a381a0818031 box17503_15_gram1542_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a8 box17503_15_gram1542_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a943 box17503_15_gram1542_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285 box17503_15_gram1542_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a941918091a29081a940 box17503_15_gram1542_run32_eq (box17503_15_gram1542_run40_eq)))))

def box17503_15_gram1542 : Tree 11 := .close 41 0x809490a2905292a1a941918091a29081a9409184908440818490905221a0a2859285954382a093a8a285a94382a093a8a94354a1a981938143814081a251215053a891a851a850a8918484a1a381a0818031
private theorem box17503_15_gram1542_checked : box17503_15_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1540_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1542_run (by decide +kernel)

def box17503_15_gram1540 : Tree 11 := .split 5 0x90414081a25151a884a1 1 8 (141423225660397) box17503_15_gram1541 box17503_15_gram1542
private theorem box17503_15_gram1540_checked : box17503_15_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1539_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1540_run box17503_15_gram1540_left_eq box17503_15_gram1540_right_eq box17503_15_gram1541_checked box17503_15_gram1542_checked

private def box17503_15_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1539_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_15_gram1543_run0 : Option (Grid 11) := box17503_15_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1543_run0_eq : (box17503_15_gram1539_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081)) = box17503_15_gram1543_run0 := by decide +kernel

private def box17503_15_gram1543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1543_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1543_run8 : Option (Grid 11) := box17503_15_gram1543_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1543_run8_eq : (box17503_15_gram1543_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram1543_run8 := by decide +kernel

private theorem box17503_15_gram1543_run : box17503_15_gram1539_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081) = box17503_15_gram1543_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081 box17503_15_gram1543_run0_eq (box17503_15_gram1543_run8_eq)

private def box17503_15_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1543_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1543_left : Option (Grid 11) := box17503_15_gram1543_leftRows.map Grid.ofRows
private theorem box17503_15_gram1543_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1543_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1543_left := by decide +kernel

private def box17503_15_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1543_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1543_right : Option (Grid 11) := box17503_15_gram1543_rightRows.map Grid.ofRows
private theorem box17503_15_gram1543_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1543_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1543_right := by decide +kernel

private def box17503_15_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1543_left.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1544_run0 : Option (Grid 11) := box17503_15_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1544_run0_eq : (box17503_15_gram1543_left.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_15_gram1544_run0 := by decide +kernel

private def box17503_15_gram1544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1544_run0.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a193814381408184a082a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram1544_run8 : Option (Grid 11) := box17503_15_gram1544_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1544_run8_eq : (box17503_15_gram1544_run0.bind (run row17503Orientation.signs 8 0x80949052408184a09285954354a193814381408184a082a053a851a850a8)) = box17503_15_gram1544_run8 := by decide +kernel

private def box17503_15_gram1544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1544_run8.bind (run row17503Orientation.signs 7 0x80949052408184a09285954354a1))).map Grid.toRows)
private def box17503_15_gram1544_run16 : Option (Grid 11) := box17503_15_gram1544_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1544_run16_eq : (box17503_15_gram1544_run8.bind (run row17503Orientation.signs 7 0x80949052408184a09285954354a1)) = box17503_15_gram1544_run16 := by decide +kernel

private theorem box17503_15_gram1544_run : box17503_15_gram1543_left.bind (run row17503Orientation.signs 23 0x80949052408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_15_gram1544_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80949052408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0 box17503_15_gram1544_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80949052408184a09285954354a193814381408184a082a053a851a850a8 box17503_15_gram1544_run8_eq (box17503_15_gram1544_run16_eq))

def box17503_15_gram1544 : Tree 11 := .close 23 0x80949052408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_15_gram1544_checked : box17503_15_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1543_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1544_run (by decide +kernel)

private def box17503_15_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1543_right.bind (run row17503Orientation.signs 8 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a850a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram1545_run0 : Option (Grid 11) := box17503_15_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1545_run0_eq : (box17503_15_gram1543_right.bind (run row17503Orientation.signs 8 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a850a8a285918484a1a381a081803182a0)) = box17503_15_gram1545_run0 := by decide +kernel

private def box17503_15_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1545_run0.bind (run row17503Orientation.signs 8 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram1545_run8 : Option (Grid 11) := box17503_15_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1545_run8_eq : (box17503_15_gram1545_run0.bind (run row17503Orientation.signs 8 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a8)) = box17503_15_gram1545_run8 := by decide +kernel

private def box17503_15_gram1545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1545_run8.bind (run row17503Orientation.signs 8 0x908490a240818490a9409052a28592859084954354a1))).map Grid.toRows)
private def box17503_15_gram1545_run16 : Option (Grid 11) := box17503_15_gram1545_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1545_run16_eq : (box17503_15_gram1545_run8.bind (run row17503Orientation.signs 8 0x908490a240818490a9409052a28592859084954354a1)) = box17503_15_gram1545_run16 := by decide +kernel

private def box17503_15_gram1545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1545_run16.bind (run row17503Orientation.signs 3 0x908490a24081))).map Grid.toRows)
private def box17503_15_gram1545_run24 : Option (Grid 11) := box17503_15_gram1545_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1545_run24_eq : (box17503_15_gram1545_run16.bind (run row17503Orientation.signs 3 0x908490a24081)) = box17503_15_gram1545_run24 := by decide +kernel

private theorem box17503_15_gram1545_run : box17503_15_gram1543_right.bind (run row17503Orientation.signs 27 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a850a8a285918484a1a381a081803182a0) = box17503_15_gram1545_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a850a8a285918484a1a381a081803182a0 box17503_15_gram1545_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a8 box17503_15_gram1545_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a240818490a9409052a28592859084954354a1 box17503_15_gram1545_run16_eq (box17503_15_gram1545_run24_eq)))

def box17503_15_gram1545 : Tree 11 := .close 27 0x908490a240818490a9409052a28592859084954354a1a98193814381408182a053a891a851a850a8a285918484a1a381a081803182a0
private theorem box17503_15_gram1545_checked : box17503_15_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1543_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1545_run (by decide +kernel)

def box17503_15_gram1543 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a285904182a04081a25151a884a1a081 1 8 (141423225660397) box17503_15_gram1544 box17503_15_gram1545
private theorem box17503_15_gram1543_checked : box17503_15_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1539_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1543_run box17503_15_gram1543_left_eq box17503_15_gram1543_right_eq box17503_15_gram1544_checked box17503_15_gram1545_checked

def box17503_15_gram1539 : Tree 11 := .split 1 0xa041 8 10 (-66030530111298) box17503_15_gram1540 box17503_15_gram1543
private theorem box17503_15_gram1539_checked : box17503_15_gram1539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1531_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1539_run box17503_15_gram1539_left_eq box17503_15_gram1539_right_eq box17503_15_gram1540_checked box17503_15_gram1543_checked

def box17503_15_gram1531 : Tree 11 := .split 2 0xa0838031 1 10 (139702372770378) box17503_15_gram1532 box17503_15_gram1539
private theorem box17503_15_gram1531_checked : box17503_15_gram1531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1525_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1531_run box17503_15_gram1531_left_eq box17503_15_gram1531_right_eq box17503_15_gram1532_checked box17503_15_gram1539_checked

def box17503_15_gram1525 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1526 box17503_15_gram1531
theorem box17503_15_gram1525_checked : box17503_15_gram1525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1493_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1525_run box17503_15_gram1525_left_eq box17503_15_gram1525_right_eq box17503_15_gram1526_checked box17503_15_gram1531_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
