module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1265_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
private def box17503_6_gram1297_run0 : Option (Grid 11) := box17503_6_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1297_run0_eq : (box17503_6_gram1265_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_6_gram1297_run0 := by decide +kernel

private theorem box17503_6_gram1297_run : box17503_6_gram1265_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_6_gram1297_run0 :=
  box17503_6_gram1297_run0_eq

private def box17503_6_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1297_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1297_left : Option (Grid 11) := box17503_6_gram1297_leftRows.map Grid.ofRows
private theorem box17503_6_gram1297_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1297_run0 0 0 1 8 (172583114980650) false = box17503_6_gram1297_left := by decide +kernel

private def box17503_6_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1297_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1297_right : Option (Grid 11) := box17503_6_gram1297_rightRows.map Grid.ofRows
private theorem box17503_6_gram1297_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1297_run0 0 0 1 8 (172583114980650) true = box17503_6_gram1297_right := by decide +kernel

private def box17503_6_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1297_left.bind (run row17503Orientation.signs 4 0x9381918484a18031))).map Grid.toRows)
private def box17503_6_gram1298_run0 : Option (Grid 11) := box17503_6_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1298_run0_eq : (box17503_6_gram1297_left.bind (run row17503Orientation.signs 4 0x9381918484a18031)) = box17503_6_gram1298_run0 := by decide +kernel

private theorem box17503_6_gram1298_run : box17503_6_gram1297_left.bind (run row17503Orientation.signs 4 0x9381918484a18031) = box17503_6_gram1298_run0 :=
  box17503_6_gram1298_run0_eq

private def box17503_6_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1298_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1298_left : Option (Grid 11) := box17503_6_gram1298_leftRows.map Grid.ofRows
private theorem box17503_6_gram1298_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1298_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1298_left := by decide +kernel

private def box17503_6_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1298_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1298_right : Option (Grid 11) := box17503_6_gram1298_rightRows.map Grid.ofRows
private theorem box17503_6_gram1298_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1298_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1298_right := by decide +kernel

private def box17503_6_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1298_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_6_gram1299_run0 : Option (Grid 11) := box17503_6_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1299_run0_eq : (box17503_6_gram1298_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_6_gram1299_run0 := by decide +kernel

private theorem box17503_6_gram1299_run : box17503_6_gram1298_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_6_gram1299_run0 :=
  box17503_6_gram1299_run0_eq

private def box17503_6_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1299_run0 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1299_left : Option (Grid 11) := box17503_6_gram1299_leftRows.map Grid.ofRows
private theorem box17503_6_gram1299_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1299_run0 0 0 8 10 (-6431044800243) false = box17503_6_gram1299_left := by decide +kernel

private def box17503_6_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1299_run0 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1299_right : Option (Grid 11) := box17503_6_gram1299_rightRows.map Grid.ofRows
private theorem box17503_6_gram1299_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1299_run0 0 0 8 10 (-6431044800243) true = box17503_6_gram1299_right := by decide +kernel

private def box17503_6_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1299_left.bind (run row17503Orientation.signs 8 0x903193a8a9419183a25193a851a454a1a94151a8a2859183a381))).map Grid.toRows)
private def box17503_6_gram1300_run0 : Option (Grid 11) := box17503_6_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1300_run0_eq : (box17503_6_gram1299_left.bind (run row17503Orientation.signs 8 0x903193a8a9419183a25193a851a454a1a94151a8a2859183a381)) = box17503_6_gram1300_run0 := by decide +kernel

private def box17503_6_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1300_run0.bind (run row17503Orientation.signs 5 0x903193a8a9419183a251))).map Grid.toRows)
private def box17503_6_gram1300_run8 : Option (Grid 11) := box17503_6_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1300_run8_eq : (box17503_6_gram1300_run0.bind (run row17503Orientation.signs 5 0x903193a8a9419183a251)) = box17503_6_gram1300_run8 := by decide +kernel

private theorem box17503_6_gram1300_run : box17503_6_gram1299_left.bind (run row17503Orientation.signs 13 0x903193a8a9419183a25193a851a454a1a94151a8a2859183a381) = box17503_6_gram1300_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x903193a8a9419183a25193a851a454a1a94151a8a2859183a381 box17503_6_gram1300_run0_eq (box17503_6_gram1300_run8_eq)

private def box17503_6_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1300_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1300_left : Option (Grid 11) := box17503_6_gram1300_leftRows.map Grid.ofRows
private theorem box17503_6_gram1300_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1300_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1300_left := by decide +kernel

private def box17503_6_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1300_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1300_right : Option (Grid 11) := box17503_6_gram1300_rightRows.map Grid.ofRows
private theorem box17503_6_gram1300_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1300_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1300_right := by decide +kernel

private def box17503_6_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1300_left.bind (run row17503Orientation.signs 8 0x4310409890529231403132a0a2859184954354a1438184a082a0a250215093a853a851a850a8a381a08140818031))).map Grid.toRows)
private def box17503_6_gram1301_run0 : Option (Grid 11) := box17503_6_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1301_run0_eq : (box17503_6_gram1300_left.bind (run row17503Orientation.signs 8 0x4310409890529231403132a0a2859184954354a1438184a082a0a250215093a853a851a850a8a381a08140818031)) = box17503_6_gram1301_run0 := by decide +kernel

private def box17503_6_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1301_run0.bind (run row17503Orientation.signs 8 0x4310409890529231403132a0a2859184954354a1438184a082a0a2502150))).map Grid.toRows)
private def box17503_6_gram1301_run8 : Option (Grid 11) := box17503_6_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1301_run8_eq : (box17503_6_gram1301_run0.bind (run row17503Orientation.signs 8 0x4310409890529231403132a0a2859184954354a1438184a082a0a2502150)) = box17503_6_gram1301_run8 := by decide +kernel

private def box17503_6_gram1301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1301_run8.bind (run row17503Orientation.signs 7 0x4310409890529231403132a0a285))).map Grid.toRows)
private def box17503_6_gram1301_run16 : Option (Grid 11) := box17503_6_gram1301_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1301_run16_eq : (box17503_6_gram1301_run8.bind (run row17503Orientation.signs 7 0x4310409890529231403132a0a285)) = box17503_6_gram1301_run16 := by decide +kernel

private theorem box17503_6_gram1301_run : box17503_6_gram1300_left.bind (run row17503Orientation.signs 23 0x4310409890529231403132a0a2859184954354a1438184a082a0a250215093a853a851a850a8a381a08140818031) = box17503_6_gram1301_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4310409890529231403132a0a2859184954354a1438184a082a0a250215093a853a851a850a8a381a08140818031 box17503_6_gram1301_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4310409890529231403132a0a2859184954354a1438184a082a0a2502150 box17503_6_gram1301_run8_eq (box17503_6_gram1301_run16_eq))

def box17503_6_gram1301 : Tree 11 := .close 23 0x4310409890529231403132a0a2859184954354a1438184a082a0a250215093a853a851a850a8a381a08140818031
private theorem box17503_6_gram1301_checked : box17503_6_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1300_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1301_run (by decide +kernel)

private def box17503_6_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1300_right.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a870a8918487a3918384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1302_run0 : Option (Grid 11) := box17503_6_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1302_run0_eq : (box17503_6_gram1300_right.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a870a8918487a3918384a1a381a0818031)) = box17503_6_gram1302_run0 := by decide +kernel

private def box17503_6_gram1302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1302_run0.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_6_gram1302_run8 : Option (Grid 11) := box17503_6_gram1302_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1302_run8_eq : (box17503_6_gram1302_run0.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a8)) = box17503_6_gram1302_run8 := by decide +kernel

private def box17503_6_gram1302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1302_run8.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a285))).map Grid.toRows)
private def box17503_6_gram1302_run16 : Option (Grid 11) := box17503_6_gram1302_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1302_run16_eq : (box17503_6_gram1302_run8.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a285)) = box17503_6_gram1302_run16 := by decide +kernel

private def box17503_6_gram1302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1302_run16.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a285))).map Grid.toRows)
private def box17503_6_gram1302_run24 : Option (Grid 11) := box17503_6_gram1302_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1302_run24_eq : (box17503_6_gram1302_run16.bind (run row17503Orientation.signs 8 0x409880944093906293a892a8a2856072a94182a07296a285)) = box17503_6_gram1302_run24 := by decide +kernel

private def box17503_6_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1302_run24.bind (run row17503Orientation.signs 4 0x4098809440939062))).map Grid.toRows)
private def box17503_6_gram1302_run32 : Option (Grid 11) := box17503_6_gram1302_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1302_run32_eq : (box17503_6_gram1302_run24.bind (run row17503Orientation.signs 4 0x4098809440939062)) = box17503_6_gram1302_run32 := by decide +kernel

private theorem box17503_6_gram1302_run : box17503_6_gram1300_right.bind (run row17503Orientation.signs 36 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a870a8918487a3918384a1a381a0818031) = box17503_6_gram1302_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a870a8918487a3918384a1a381a0818031 box17503_6_gram1302_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a8 box17503_6_gram1302_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a285 box17503_6_gram1302_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x409880944093906293a892a8a2856072a94182a07296a285 box17503_6_gram1302_run24_eq (box17503_6_gram1302_run32_eq))))

def box17503_6_gram1302 : Tree 11 := .close 36 0x409880944093906293a892a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a143814081a94182a053a851a870a8918487a3918384a1a381a0818031
private theorem box17503_6_gram1302_checked : box17503_6_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1300_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1302_run (by decide +kernel)

def box17503_6_gram1300 : Tree 11 := .split 13 0x903193a8a9419183a25193a851a454a1a94151a8a2859183a381 1 8 (160261277774816) box17503_6_gram1301 box17503_6_gram1302
private theorem box17503_6_gram1300_checked : box17503_6_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1299_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1300_run box17503_6_gram1300_left_eq box17503_6_gram1300_right_eq box17503_6_gram1301_checked box17503_6_gram1302_checked

private def box17503_6_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1299_right.bind (run row17503Orientation.signs 8 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a19031a38095a853a851a884a1a381a081))).map Grid.toRows)
private def box17503_6_gram1303_run0 : Option (Grid 11) := box17503_6_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1303_run0_eq : (box17503_6_gram1299_right.bind (run row17503Orientation.signs 8 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a19031a38095a853a851a884a1a381a081)) = box17503_6_gram1303_run0 := by decide +kernel

private def box17503_6_gram1303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1303_run0.bind (run row17503Orientation.signs 8 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a1))).map Grid.toRows)
private def box17503_6_gram1303_run8 : Option (Grid 11) := box17503_6_gram1303_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1303_run8_eq : (box17503_6_gram1303_run0.bind (run row17503Orientation.signs 8 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a1)) = box17503_6_gram1303_run8 := by decide +kernel

private def box17503_6_gram1303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1303_run8.bind (run row17503Orientation.signs 7 0x918354a1213093a8328551a454a1))).map Grid.toRows)
private def box17503_6_gram1303_run16 : Option (Grid 11) := box17503_6_gram1303_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1303_run16_eq : (box17503_6_gram1303_run8.bind (run row17503Orientation.signs 7 0x918354a1213093a8328551a454a1)) = box17503_6_gram1303_run16 := by decide +kernel

private theorem box17503_6_gram1303_run : box17503_6_gram1299_right.bind (run row17503Orientation.signs 23 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a19031a38095a853a851a884a1a381a081) = box17503_6_gram1303_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a19031a38095a853a851a884a1a381a081 box17503_6_gram1303_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a1 box17503_6_gram1303_run8_eq (box17503_6_gram1303_run16_eq))

private def box17503_6_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1303_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1303_left : Option (Grid 11) := box17503_6_gram1303_leftRows.map Grid.ofRows
private theorem box17503_6_gram1303_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1303_run16 0 0 1 8 (160261277774816) false = box17503_6_gram1303_left := by decide +kernel

private def box17503_6_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1303_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1303_right : Option (Grid 11) := box17503_6_gram1303_rightRows.map Grid.ofRows
private theorem box17503_6_gram1303_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1303_run16 0 0 1 8 (160261277774816) true = box17503_6_gram1303_right := by decide +kernel

private def box17503_6_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1303_left.bind (run row17503Orientation.signs 8 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a94384a140a1a981a3814381a081a2518031))).map Grid.toRows)
private def box17503_6_gram1304_run0 : Option (Grid 11) := box17503_6_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1304_run0_eq : (box17503_6_gram1303_left.bind (run row17503Orientation.signs 8 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a94384a140a1a981a3814381a081a2518031)) = box17503_6_gram1304_run0 := by decide +kernel

private def box17503_6_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1304_run0.bind (run row17503Orientation.signs 8 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a943))).map Grid.toRows)
private def box17503_6_gram1304_run8 : Option (Grid 11) := box17503_6_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1304_run8_eq : (box17503_6_gram1304_run0.bind (run row17503Orientation.signs 8 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a943)) = box17503_6_gram1304_run8 := by decide +kernel

private def box17503_6_gram1304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1304_run8.bind (run row17503Orientation.signs 8 0x40989076605465929581923184a054a032a0a380))).map Grid.toRows)
private def box17503_6_gram1304_run16 : Option (Grid 11) := box17503_6_gram1304_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1304_run16_eq : (box17503_6_gram1304_run8.bind (run row17503Orientation.signs 8 0x40989076605465929581923184a054a032a0a380)) = box17503_6_gram1304_run16 := by decide +kernel

private def box17503_6_gram1304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1304_run16.bind (run row17503Orientation.signs 2 0x40989076))).map Grid.toRows)
private def box17503_6_gram1304_run24 : Option (Grid 11) := box17503_6_gram1304_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1304_run24_eq : (box17503_6_gram1304_run16.bind (run row17503Orientation.signs 2 0x40989076)) = box17503_6_gram1304_run24 := by decide +kernel

private theorem box17503_6_gram1304_run : box17503_6_gram1303_left.bind (run row17503Orientation.signs 26 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a94384a140a1a981a3814381a081a2518031) = box17503_6_gram1304_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a94384a140a1a981a3814381a081a2518031 box17503_6_gram1304_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a943 box17503_6_gram1304_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40989076605465929581923184a054a032a0a380 box17503_6_gram1304_run16_eq (box17503_6_gram1304_run24_eq)))

def box17503_6_gram1304 : Tree 11 := .close 26 0x40989076605465929581923184a054a032a0a38097a895a893a870a850a8918487a3a94384a140a1a981a3814381a081a2518031
private theorem box17503_6_gram1304_checked : box17503_6_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1303_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1304_run (by decide +kernel)

private def box17503_6_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1303_right.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a3814381a081508140816571a25180316120))).map Grid.toRows)
private def box17503_6_gram1305_run0 : Option (Grid 11) := box17503_6_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1305_run0_eq : (box17503_6_gram1303_right.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a3814381a081508140816571a25180316120)) = box17503_6_gram1305_run0 := by decide +kernel

private def box17503_6_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1305_run0.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a381))).map Grid.toRows)
private def box17503_6_gram1305_run8 : Option (Grid 11) := box17503_6_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1305_run8_eq : (box17503_6_gram1305_run0.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a381)) = box17503_6_gram1305_run8 := by decide +kernel

private def box17503_6_gram1305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1305_run8.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a06450))).map Grid.toRows)
private def box17503_6_gram1305_run16 : Option (Grid 11) := box17503_6_gram1305_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1305_run16_eq : (box17503_6_gram1305_run8.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a06450)) = box17503_6_gram1305_run16 := by decide +kernel

private def box17503_6_gram1305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1305_run16.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a981))).map Grid.toRows)
private def box17503_6_gram1305_run24 : Option (Grid 11) := box17503_6_gram1305_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1305_run24_eq : (box17503_6_gram1305_run16.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a981)) = box17503_6_gram1305_run24 := by decide +kernel

private def box17503_6_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1305_run24.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a8))).map Grid.toRows)
private def box17503_6_gram1305_run32 : Option (Grid 11) := box17503_6_gram1305_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1305_run32_eq : (box17503_6_gram1305_run24.bind (run row17503Orientation.signs 8 0x42104098215442939062425192313240213093a8)) = box17503_6_gram1305_run32 := by decide +kernel

private def box17503_6_gram1305_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1305_run32.bind (run row17503Orientation.signs 2 0x42104098))).map Grid.toRows)
private def box17503_6_gram1305_run40 : Option (Grid 11) := box17503_6_gram1305_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1305_run40_eq : (box17503_6_gram1305_run32.bind (run row17503Orientation.signs 2 0x42104098)) = box17503_6_gram1305_run40 := by decide +kernel

private theorem box17503_6_gram1305_run : box17503_6_gram1303_right.bind (run row17503Orientation.signs 42 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a3814381a081508140816571a25180316120) = box17503_6_gram1305_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a3814381a081508140816571a25180316120 box17503_6_gram1305_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a381 box17503_6_gram1305_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a06450 box17503_6_gram1305_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a981 box17503_6_gram1305_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x42104098215442939062425192313240213093a8 box17503_6_gram1305_run32_eq (box17503_6_gram1305_run40_eq)))))

def box17503_6_gram1305 : Tree 11 := .close 42 0x42104098215442939062425192313240213093a891a860a84296328551a4869454a1a98192514251a94195419231403182a0645053a851a850a843989184918384a1a3814381a081508140816571a25180316120
private theorem box17503_6_gram1305_checked : box17503_6_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1303_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1305_run (by decide +kernel)

def box17503_6_gram1303 : Tree 11 := .split 23 0x918354a1213093a8328551a454a182a0a251a94175a851a487a3918354a19031a38095a853a851a884a1a381a081 1 8 (160261277774816) box17503_6_gram1304 box17503_6_gram1305
private theorem box17503_6_gram1303_checked : box17503_6_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1299_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1303_run box17503_6_gram1303_left_eq box17503_6_gram1303_right_eq box17503_6_gram1304_checked box17503_6_gram1305_checked

def box17503_6_gram1299 : Tree 11 := .split 2 0x918484a1 8 10 (-6431044800243) box17503_6_gram1300 box17503_6_gram1303
private theorem box17503_6_gram1299_checked : box17503_6_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1298_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1299_run box17503_6_gram1299_left_eq box17503_6_gram1299_right_eq box17503_6_gram1300_checked box17503_6_gram1303_checked

private def box17503_6_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1298_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_6_gram1306_run0 : Option (Grid 11) := box17503_6_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1306_run0_eq : (box17503_6_gram1298_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_6_gram1306_run0 := by decide +kernel

private theorem box17503_6_gram1306_run : box17503_6_gram1298_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_6_gram1306_run0 :=
  box17503_6_gram1306_run0_eq

private def box17503_6_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1306_run0 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1306_left : Option (Grid 11) := box17503_6_gram1306_leftRows.map Grid.ofRows
private theorem box17503_6_gram1306_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1306_run0 0 0 8 10 (-6431044800243) false = box17503_6_gram1306_left := by decide +kernel

private def box17503_6_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1306_run0 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1306_right : Option (Grid 11) := box17503_6_gram1306_rightRows.map Grid.ofRows
private theorem box17503_6_gram1306_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1306_run0 0 0 8 10 (-6431044800243) true = box17503_6_gram1306_right := by decide +kernel

private def box17503_6_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1306_left.bind (run row17503Orientation.signs 8 0x903193a8a941918393a8a941a25151a454a151a4918354a151a8a285))).map Grid.toRows)
private def box17503_6_gram1307_run0 : Option (Grid 11) := box17503_6_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1307_run0_eq : (box17503_6_gram1306_left.bind (run row17503Orientation.signs 8 0x903193a8a941918393a8a941a25151a454a151a4918354a151a8a285)) = box17503_6_gram1307_run0 := by decide +kernel

private def box17503_6_gram1307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1307_run0.bind (run row17503Orientation.signs 6 0x903193a8a941918393a8a941))).map Grid.toRows)
private def box17503_6_gram1307_run8 : Option (Grid 11) := box17503_6_gram1307_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1307_run8_eq : (box17503_6_gram1307_run0.bind (run row17503Orientation.signs 6 0x903193a8a941918393a8a941)) = box17503_6_gram1307_run8 := by decide +kernel

private theorem box17503_6_gram1307_run : box17503_6_gram1306_left.bind (run row17503Orientation.signs 14 0x903193a8a941918393a8a941a25151a454a151a4918354a151a8a285) = box17503_6_gram1307_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x903193a8a941918393a8a941a25151a454a151a4918354a151a8a285 box17503_6_gram1307_run0_eq (box17503_6_gram1307_run8_eq)

private def box17503_6_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1307_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1307_left : Option (Grid 11) := box17503_6_gram1307_leftRows.map Grid.ofRows
private theorem box17503_6_gram1307_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1307_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1307_left := by decide +kernel

private def box17503_6_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1307_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1307_right : Option (Grid 11) := box17503_6_gram1307_rightRows.map Grid.ofRows
private theorem box17503_6_gram1307_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1307_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1307_right := by decide +kernel

private def box17503_6_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1307_left.bind (run row17503Orientation.signs 8 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a093a89184a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram1308_run0 : Option (Grid 11) := box17503_6_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1308_run0_eq : (box17503_6_gram1307_left.bind (run row17503Orientation.signs 8 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a093a89184a94384a1a3814381a0818031)) = box17503_6_gram1308_run0 := by decide +kernel

private def box17503_6_gram1308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1308_run0.bind (run row17503Orientation.signs 8 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a0))).map Grid.toRows)
private def box17503_6_gram1308_run8 : Option (Grid 11) := box17503_6_gram1308_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1308_run8_eq : (box17503_6_gram1308_run0.bind (run row17503Orientation.signs 8 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a0)) = box17503_6_gram1308_run8 := by decide +kernel

private def box17503_6_gram1308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1308_run8.bind (run row17503Orientation.signs 7 0xa194a93291322130321032a9a285))).map Grid.toRows)
private def box17503_6_gram1308_run16 : Option (Grid 11) := box17503_6_gram1308_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1308_run16_eq : (box17503_6_gram1308_run8.bind (run row17503Orientation.signs 7 0xa194a93291322130321032a9a285)) = box17503_6_gram1308_run16 := by decide +kernel

private theorem box17503_6_gram1308_run : box17503_6_gram1307_left.bind (run row17503Orientation.signs 23 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a093a89184a94384a1a3814381a0818031) = box17503_6_gram1308_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a093a89184a94384a1a3814381a0818031 box17503_6_gram1308_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a0 box17503_6_gram1308_run8_eq (box17503_6_gram1308_run16_eq))

def box17503_6_gram1308 : Tree 11 := .close 23 0xa194a93291322130321032a9a285219382a032a0213032a8a285918382a093a89184a94384a1a3814381a0818031
private theorem box17503_6_gram1308_checked : box17503_6_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1307_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1308_run (by decide +kernel)

private def box17503_6_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1307_right.bind (run row17503Orientation.signs 8 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1309_run0 : Option (Grid 11) := box17503_6_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1309_run0_eq : (box17503_6_gram1307_right.bind (run row17503Orientation.signs 8 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a850a8a94384a1a3814381a08150818031)) = box17503_6_gram1309_run0 := by decide +kernel

private def box17503_6_gram1309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1309_run0.bind (run row17503Orientation.signs 8 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a8))).map Grid.toRows)
private def box17503_6_gram1309_run8 : Option (Grid 11) := box17503_6_gram1309_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1309_run8_eq : (box17503_6_gram1309_run0.bind (run row17503Orientation.signs 8 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a8)) = box17503_6_gram1309_run8 := by decide +kernel

private def box17503_6_gram1309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1309_run8.bind (run row17503Orientation.signs 8 0x905250a1a04192a84098a285905282a092a8a28592859543))).map Grid.toRows)
private def box17503_6_gram1309_run16 : Option (Grid 11) := box17503_6_gram1309_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1309_run16_eq : (box17503_6_gram1309_run8.bind (run row17503Orientation.signs 8 0x905250a1a04192a84098a285905282a092a8a28592859543)) = box17503_6_gram1309_run16 := by decide +kernel

private def box17503_6_gram1309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1309_run16.bind (run row17503Orientation.signs 4 0x905250a1a04192a8))).map Grid.toRows)
private def box17503_6_gram1309_run24 : Option (Grid 11) := box17503_6_gram1309_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1309_run24_eq : (box17503_6_gram1309_run16.bind (run row17503Orientation.signs 4 0x905250a1a04192a8)) = box17503_6_gram1309_run24 := by decide +kernel

private theorem box17503_6_gram1309_run : box17503_6_gram1307_right.bind (run row17503Orientation.signs 28 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a850a8a94384a1a3814381a08150818031) = box17503_6_gram1309_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a850a8a94384a1a3814381a08150818031 box17503_6_gram1309_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a8 box17503_6_gram1309_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905250a1a04192a84098a285905282a092a8a28592859543 box17503_6_gram1309_run16_eq (box17503_6_gram1309_run24_eq)))

def box17503_6_gram1309 : Tree 11 := .close 28 0x905250a1a04192a84098a285905282a092a8a2859285954354a182a0a28582a093a853a851a890a850a8a94384a1a3814381a08150818031
private theorem box17503_6_gram1309_checked : box17503_6_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1307_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1309_run (by decide +kernel)

def box17503_6_gram1307 : Tree 11 := .split 14 0x903193a8a941918393a8a941a25151a454a151a4918354a151a8a285 1 8 (160261277774816) box17503_6_gram1308 box17503_6_gram1309
private theorem box17503_6_gram1307_checked : box17503_6_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1306_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1307_run box17503_6_gram1307_left_eq box17503_6_gram1307_right_eq box17503_6_gram1308_checked box17503_6_gram1309_checked

private def box17503_6_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1306_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94151a4918354a1903193a851a454a1a94195a851a8a2859184918384a1a081))).map Grid.toRows)
private def box17503_6_gram1310_run0 : Option (Grid 11) := box17503_6_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1310_run0_eq : (box17503_6_gram1306_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94151a4918354a1903193a851a454a1a94195a851a8a2859184918384a1a081)) = box17503_6_gram1310_run0 := by decide +kernel

private def box17503_6_gram1310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1310_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94151a4918354a1903193a851a454a1))).map Grid.toRows)
private def box17503_6_gram1310_run8 : Option (Grid 11) := box17503_6_gram1310_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1310_run8_eq : (box17503_6_gram1310_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94151a4918354a1903193a851a454a1)) = box17503_6_gram1310_run8 := by decide +kernel

private def box17503_6_gram1310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1310_run8.bind (run row17503Orientation.signs 4 0x93a851a454a1a251))).map Grid.toRows)
private def box17503_6_gram1310_run16 : Option (Grid 11) := box17503_6_gram1310_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1310_run16_eq : (box17503_6_gram1310_run8.bind (run row17503Orientation.signs 4 0x93a851a454a1a251)) = box17503_6_gram1310_run16 := by decide +kernel

private theorem box17503_6_gram1310_run : box17503_6_gram1306_right.bind (run row17503Orientation.signs 20 0x93a851a454a1a251a94151a4918354a1903193a851a454a1a94195a851a8a2859184918384a1a081) = box17503_6_gram1310_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a851a454a1a251a94151a4918354a1903193a851a454a1a94195a851a8a2859184918384a1a081 box17503_6_gram1310_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a851a454a1a251a94151a4918354a1903193a851a454a1 box17503_6_gram1310_run8_eq (box17503_6_gram1310_run16_eq))

private def box17503_6_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1310_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1310_left : Option (Grid 11) := box17503_6_gram1310_leftRows.map Grid.ofRows
private theorem box17503_6_gram1310_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1310_run16 0 0 1 8 (160261277774816) false = box17503_6_gram1310_left := by decide +kernel

private def box17503_6_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1310_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1310_right : Option (Grid 11) := box17503_6_gram1310_rightRows.map Grid.ofRows
private theorem box17503_6_gram1310_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1310_run16 0 0 1 8 (160261277774816) true = box17503_6_gram1310_right := by decide +kernel

private def box17503_6_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1310_left.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a94340a1a981a3814381a081508142518031))).map Grid.toRows)
private def box17503_6_gram1311_run0 : Option (Grid 11) := box17503_6_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1311_run0_eq : (box17503_6_gram1310_left.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a94340a1a981a3814381a081508142518031)) = box17503_6_gram1311_run0 := by decide +kernel

private def box17503_6_gram1311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1311_run0.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a943))).map Grid.toRows)
private def box17503_6_gram1311_run8 : Option (Grid 11) := box17503_6_gram1311_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1311_run8_eq : (box17503_6_gram1311_run0.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a943)) = box17503_6_gram1311_run8 := by decide +kernel

private def box17503_6_gram1311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1311_run8.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580))).map Grid.toRows)
private def box17503_6_gram1311_run16 : Option (Grid 11) := box17503_6_gram1311_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1311_run16_eq : (box17503_6_gram1311_run8.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580)) = box17503_6_gram1311_run16 := by decide +kernel

private def box17503_6_gram1311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1311_run16.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a8429872969285))).map Grid.toRows)
private def box17503_6_gram1311_run24 : Option (Grid 11) := box17503_6_gram1311_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1311_run24_eq : (box17503_6_gram1311_run16.bind (run row17503Orientation.signs 8 0x4210409890762154605442936592973295814251923140313240213093a870a8429872969285)) = box17503_6_gram1311_run24 := by decide +kernel

private def box17503_6_gram1311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1311_run24.bind (run row17503Orientation.signs 8 0x42104098907621546054429365929732958142519231))).map Grid.toRows)
private def box17503_6_gram1311_run32 : Option (Grid 11) := box17503_6_gram1311_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1311_run32_eq : (box17503_6_gram1311_run24.bind (run row17503Orientation.signs 8 0x42104098907621546054429365929732958142519231)) = box17503_6_gram1311_run32 := by decide +kernel

private def box17503_6_gram1311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1311_run32.bind (run row17503Orientation.signs 3 0x421040989076))).map Grid.toRows)
private def box17503_6_gram1311_run40 : Option (Grid 11) := box17503_6_gram1311_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1311_run40_eq : (box17503_6_gram1311_run32.bind (run row17503Orientation.signs 3 0x421040989076)) = box17503_6_gram1311_run40 := by decide +kernel

private theorem box17503_6_gram1311_run : box17503_6_gram1310_left.bind (run row17503Orientation.signs 43 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a94340a1a981a3814381a081508142518031) = box17503_6_gram1311_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a94340a1a981a3814381a081508142518031 box17503_6_gram1311_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a943 box17503_6_gram1311_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580 box17503_6_gram1311_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4210409890762154605442936592973295814251923140313240213093a870a8429872969285 box17503_6_gram1311_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x42104098907621546054429365929732958142519231 box17503_6_gram1311_run32_eq (box17503_6_gram1311_run40_eq)))))

def box17503_6_gram1311 : Tree 11 := .close 43 0x4210409890762154605442936592973295814251923140313240213093a870a84298729692853285918487a3a943438184a082a09580a38097a895a853a890a850a887a3a94340a1a981a3814381a081508142518031
private theorem box17503_6_gram1311_checked : box17503_6_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1310_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1311_run (by decide +kernel)

private def box17503_6_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1310_right.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1a38153814381a0815081a251803182a0))).map Grid.toRows)
private def box17503_6_gram1312_run0 : Option (Grid 11) := box17503_6_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1312_run0_eq : (box17503_6_gram1310_right.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1a38153814381a0815081a251803182a0)) = box17503_6_gram1312_run0 := by decide +kernel

private def box17503_6_gram1312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1312_run0.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1))).map Grid.toRows)
private def box17503_6_gram1312_run8 : Option (Grid 11) := box17503_6_gram1312_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1312_run8_eq : (box17503_6_gram1312_run0.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1)) = box17503_6_gram1312_run8 := by decide +kernel

private def box17503_6_gram1312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1312_run8.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a8))).map Grid.toRows)
private def box17503_6_gram1312_run16 : Option (Grid 11) := box17503_6_gram1312_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1312_run16_eq : (box17503_6_gram1312_run8.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a8)) = box17503_6_gram1312_run16 := by decide +kernel

private def box17503_6_gram1312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1312_run16.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251))).map Grid.toRows)
private def box17503_6_gram1312_run24 : Option (Grid 11) := box17503_6_gram1312_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1312_run24_eq : (box17503_6_gram1312_run16.bind (run row17503Orientation.signs 8 0x8094409390525081925140519541958091802130328551a4905254a19251)) = box17503_6_gram1312_run24 := by decide +kernel

private def box17503_6_gram1312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1312_run24.bind (run row17503Orientation.signs 7 0x8094409390525081925140519541))).map Grid.toRows)
private def box17503_6_gram1312_run32 : Option (Grid 11) := box17503_6_gram1312_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1312_run32_eq : (box17503_6_gram1312_run24.bind (run row17503Orientation.signs 7 0x8094409390525081925140519541)) = box17503_6_gram1312_run32 := by decide +kernel

private theorem box17503_6_gram1312_run : box17503_6_gram1310_right.bind (run row17503Orientation.signs 39 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1a38153814381a0815081a251803182a0) = box17503_6_gram1312_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1a38153814381a0815081a251803182a0 box17503_6_gram1312_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1 box17503_6_gram1312_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a8 box17503_6_gram1312_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094409390525081925140519541958091802130328551a4905254a19251 box17503_6_gram1312_run24_eq (box17503_6_gram1312_run32_eq))))

def box17503_6_gram1312 : Tree 11 := .close 39 0x8094409390525081925140519541958091802130328551a4905254a19251954182a0213093a853a832a891a851a890a850a8439892859183a943954384a1a38153814381a0815081a251803182a0
private theorem box17503_6_gram1312_checked : box17503_6_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1310_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1312_run (by decide +kernel)

def box17503_6_gram1310 : Tree 11 := .split 20 0x93a851a454a1a251a94151a4918354a1903193a851a454a1a94195a851a8a2859184918384a1a081 1 8 (160261277774816) box17503_6_gram1311 box17503_6_gram1312
private theorem box17503_6_gram1310_checked : box17503_6_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1306_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1310_run box17503_6_gram1310_left_eq box17503_6_gram1310_right_eq box17503_6_gram1311_checked box17503_6_gram1312_checked

def box17503_6_gram1306 : Tree 11 := .split 2 0xa371a041 8 10 (-6431044800243) box17503_6_gram1307 box17503_6_gram1310
private theorem box17503_6_gram1306_checked : box17503_6_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1298_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1306_run box17503_6_gram1306_left_eq box17503_6_gram1306_right_eq box17503_6_gram1307_checked box17503_6_gram1310_checked

def box17503_6_gram1298 : Tree 11 := .split 4 0x9381918484a18031 1 10 (159067640473903) box17503_6_gram1299 box17503_6_gram1306
private theorem box17503_6_gram1298_checked : box17503_6_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1297_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1298_run box17503_6_gram1298_left_eq box17503_6_gram1298_right_eq box17503_6_gram1299_checked box17503_6_gram1306_checked

private def box17503_6_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1297_right.bind (run row17503Orientation.signs 5 0x938191a49183a0838031))).map Grid.toRows)
private def box17503_6_gram1313_run0 : Option (Grid 11) := box17503_6_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1313_run0_eq : (box17503_6_gram1297_right.bind (run row17503Orientation.signs 5 0x938191a49183a0838031)) = box17503_6_gram1313_run0 := by decide +kernel

private theorem box17503_6_gram1313_run : box17503_6_gram1297_right.bind (run row17503Orientation.signs 5 0x938191a49183a0838031) = box17503_6_gram1313_run0 :=
  box17503_6_gram1313_run0_eq

private def box17503_6_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1313_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1313_left : Option (Grid 11) := box17503_6_gram1313_leftRows.map Grid.ofRows
private theorem box17503_6_gram1313_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1313_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1313_left := by decide +kernel

private def box17503_6_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1313_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1313_right : Option (Grid 11) := box17503_6_gram1313_rightRows.map Grid.ofRows
private theorem box17503_6_gram1313_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1313_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1313_right := by decide +kernel

private def box17503_6_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1313_left.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a94191a49183a94151a891a4a3719031))).map Grid.toRows)
private def box17503_6_gram1314_run0 : Option (Grid 11) := box17503_6_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1314_run0_eq : (box17503_6_gram1313_left.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a94191a49183a94151a891a4a3719031)) = box17503_6_gram1314_run0 := by decide +kernel

private def box17503_6_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1314_run0.bind (run row17503Orientation.signs 4 0x51a4918354a193a8))).map Grid.toRows)
private def box17503_6_gram1314_run8 : Option (Grid 11) := box17503_6_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1314_run8_eq : (box17503_6_gram1314_run0.bind (run row17503Orientation.signs 4 0x51a4918354a193a8)) = box17503_6_gram1314_run8 := by decide +kernel

private theorem box17503_6_gram1314_run : box17503_6_gram1313_left.bind (run row17503Orientation.signs 12 0x51a4918354a193a8a94191a49183a94151a891a4a3719031) = box17503_6_gram1314_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a4918354a193a8a94191a49183a94151a891a4a3719031 box17503_6_gram1314_run0_eq (box17503_6_gram1314_run8_eq)

private def box17503_6_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1314_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1314_left : Option (Grid 11) := box17503_6_gram1314_leftRows.map Grid.ofRows
private theorem box17503_6_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1314_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1314_left := by decide +kernel

private def box17503_6_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1314_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1314_right : Option (Grid 11) := box17503_6_gram1314_rightRows.map Grid.ofRows
private theorem box17503_6_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1314_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1314_right := by decide +kernel

private def box17503_6_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1314_left.bind (run row17503Orientation.signs 8 0x918393a8a941918354a193a851a8a28591a4a941))).map Grid.toRows)
private def box17503_6_gram1315_run0 : Option (Grid 11) := box17503_6_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1315_run0_eq : (box17503_6_gram1314_left.bind (run row17503Orientation.signs 8 0x918393a8a941918354a193a851a8a28591a4a941)) = box17503_6_gram1315_run0 := by decide +kernel

private def box17503_6_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1315_run0.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_6_gram1315_run8 : Option (Grid 11) := box17503_6_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1315_run8_eq : (box17503_6_gram1315_run0.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_6_gram1315_run8 := by decide +kernel

private theorem box17503_6_gram1315_run : box17503_6_gram1314_left.bind (run row17503Orientation.signs 10 0x918393a8a941918354a193a851a8a28591a4a941) = box17503_6_gram1315_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918354a193a851a8a28591a4a941 box17503_6_gram1315_run0_eq (box17503_6_gram1315_run8_eq)

private def box17503_6_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1315_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1315_left : Option (Grid 11) := box17503_6_gram1315_leftRows.map Grid.ofRows
private theorem box17503_6_gram1315_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1315_run8 0 0 1 8 (184904952186484) false = box17503_6_gram1315_left := by decide +kernel

private def box17503_6_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1315_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1315_right : Option (Grid 11) := box17503_6_gram1315_rightRows.map Grid.ofRows
private theorem box17503_6_gram1315_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1315_run8 0 0 1 8 (184904952186484) true = box17503_6_gram1315_right := by decide +kernel

private def box17503_6_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1315_left.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a850a8918484a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_6_gram1316_run0 : Option (Grid 11) := box17503_6_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run0_eq : (box17503_6_gram1315_left.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a850a8918484a1a381a0815081a9418031)) = box17503_6_gram1316_run0 := by decide +kernel

private def box17503_6_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a8))).map Grid.toRows)
private def box17503_6_gram1316_run8 : Option (Grid 11) := box17503_6_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run8_eq : (box17503_6_gram1316_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a8)) = box17503_6_gram1316_run8 := by decide +kernel

private def box17503_6_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a941))).map Grid.toRows)
private def box17503_6_gram1316_run16 : Option (Grid 11) := box17503_6_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run16_eq : (box17503_6_gram1316_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a941)) = box17503_6_gram1316_run16 := by decide +kernel

private def box17503_6_gram1316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run16.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a9419541))).map Grid.toRows)
private def box17503_6_gram1316_run24 : Option (Grid 11) := box17503_6_gram1316_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run24_eq : (box17503_6_gram1316_run16.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a9419541)) = box17503_6_gram1316_run24 := by decide +kernel

private def box17503_6_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run24.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a9419541))).map Grid.toRows)
private def box17503_6_gram1316_run32 : Option (Grid 11) := box17503_6_gram1316_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run32_eq : (box17503_6_gram1316_run24.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a9419541)) = box17503_6_gram1316_run32 := by decide +kernel

private def box17503_6_gram1316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run32.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a980))).map Grid.toRows)
private def box17503_6_gram1316_run40 : Option (Grid 11) := box17503_6_gram1316_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run40_eq : (box17503_6_gram1316_run32.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a980)) = box17503_6_gram1316_run40 := by decide +kernel

private def box17503_6_gram1316_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run40.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a8))).map Grid.toRows)
private def box17503_6_gram1316_run48 : Option (Grid 11) := box17503_6_gram1316_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run48_eq : (box17503_6_gram1316_run40.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a8)) = box17503_6_gram1316_run48 := by decide +kernel

private def box17503_6_gram1316_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run48.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251))).map Grid.toRows)
private def box17503_6_gram1316_run56 : Option (Grid 11) := box17503_6_gram1316_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run56_eq : (box17503_6_gram1316_run48.bind (run row17503Orientation.signs 8 0x4098809484934093905292a140a14381a251)) = box17503_6_gram1316_run56 := by decide +kernel

private def box17503_6_gram1316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1316_run56.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_6_gram1316_run64 : Option (Grid 11) := box17503_6_gram1316_run64Rows.map Grid.ofRows
private theorem box17503_6_gram1316_run64_eq : (box17503_6_gram1316_run56.bind (run row17503Orientation.signs 1 0x4098)) = box17503_6_gram1316_run64 := by decide +kernel

private theorem box17503_6_gram1316_run : box17503_6_gram1315_left.bind (run row17503Orientation.signs 65 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a850a8918484a1a381a0815081a9418031) = box17503_6_gram1316_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a850a8918484a1a381a0815081a9418031 box17503_6_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a8 box17503_6_gram1316_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a941 box17503_6_gram1316_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a9419541 box17503_6_gram1316_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a9419541 box17503_6_gram1316_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a980 box17503_6_gram1316_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a8 box17503_6_gram1316_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809484934093905292a140a14381a251 box17503_6_gram1316_run56_eq (box17503_6_gram1316_run64_eq))))))))

def box17503_6_gram1316 : Tree 11 := .close 65 0x4098809484934093905292a140a14381a251a9419541a290a9809180215095a893a891a890a850a8a0989052a9419541a98091a850a8a098928591839052a941954182a093a891a892859183a251a941954182a093a891a851a4918354a1a251a94193a891a851a4918354a1a94193a851a850a8918484a1a381a0815081a9418031
private theorem box17503_6_gram1316_checked : box17503_6_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1315_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1316_run (by decide +kernel)

private def box17503_6_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1315_right.bind (run row17503Orientation.signs 8 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a9419541503153a851a8918384a1a381a08150818031))).map Grid.toRows)
private def box17503_6_gram1317_run0 : Option (Grid 11) := box17503_6_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1317_run0_eq : (box17503_6_gram1315_right.bind (run row17503Orientation.signs 8 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a9419541503153a851a8918384a1a381a08150818031)) = box17503_6_gram1317_run0 := by decide +kernel

private def box17503_6_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1317_run0.bind (run row17503Orientation.signs 8 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a94195415031))).map Grid.toRows)
private def box17503_6_gram1317_run8 : Option (Grid 11) := box17503_6_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1317_run8_eq : (box17503_6_gram1317_run0.bind (run row17503Orientation.signs 8 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a94195415031)) = box17503_6_gram1317_run8 := by decide +kernel

private def box17503_6_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1317_run8.bind (run row17503Orientation.signs 8 0x905292a1a251954150419180215091a890a850a8a098))).map Grid.toRows)
private def box17503_6_gram1317_run16 : Option (Grid 11) := box17503_6_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1317_run16_eq : (box17503_6_gram1317_run8.bind (run row17503Orientation.signs 8 0x905292a1a251954150419180215091a890a850a8a098)) = box17503_6_gram1317_run16 := by decide +kernel

private def box17503_6_gram1317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1317_run16.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_6_gram1317_run24 : Option (Grid 11) := box17503_6_gram1317_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1317_run24_eq : (box17503_6_gram1317_run16.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_6_gram1317_run24 := by decide +kernel

private theorem box17503_6_gram1317_run : box17503_6_gram1315_right.bind (run row17503Orientation.signs 27 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a9419541503153a851a8918384a1a381a08150818031) = box17503_6_gram1317_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a9419541503153a851a8918384a1a381a08150818031 box17503_6_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a94195415031 box17503_6_gram1317_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a251954150419180215091a890a850a8a098 box17503_6_gram1317_run16_eq (box17503_6_gram1317_run24_eq)))

def box17503_6_gram1317 : Tree 11 := .close 27 0x905292a1a251954150419180215091a890a850a8a0984098905254a192a1a251a9419541503153a851a8918384a1a381a08150818031
private theorem box17503_6_gram1317_checked : box17503_6_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1315_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1317_run (by decide +kernel)

def box17503_6_gram1315 : Tree 11 := .split 10 0x918393a8a941918354a193a851a8a28591a4a941 1 8 (184904952186484) box17503_6_gram1316 box17503_6_gram1317
private theorem box17503_6_gram1315_checked : box17503_6_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1314_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1315_run box17503_6_gram1315_left_eq box17503_6_gram1315_right_eq box17503_6_gram1316_checked box17503_6_gram1317_checked

private def box17503_6_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1314_right.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a081a941))).map Grid.toRows)
private def box17503_6_gram1318_run0 : Option (Grid 11) := box17503_6_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1318_run0_eq : (box17503_6_gram1314_right.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a081a941)) = box17503_6_gram1318_run0 := by decide +kernel

private def box17503_6_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1318_run0.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a941))).map Grid.toRows)
private def box17503_6_gram1318_run8 : Option (Grid 11) := box17503_6_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1318_run8_eq : (box17503_6_gram1318_run0.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a941)) = box17503_6_gram1318_run8 := by decide +kernel

private def box17503_6_gram1318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1318_run8.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a94195415031))).map Grid.toRows)
private def box17503_6_gram1318_run16 : Option (Grid 11) := box17503_6_gram1318_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1318_run16_eq : (box17503_6_gram1318_run8.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a94195415031)) = box17503_6_gram1318_run16 := by decide +kernel

private def box17503_6_gram1318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1318_run16.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5))).map Grid.toRows)
private def box17503_6_gram1318_run24 : Option (Grid 11) := box17503_6_gram1318_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1318_run24_eq : (box17503_6_gram1318_run16.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5)) = box17503_6_gram1318_run24 := by decide +kernel

private def box17503_6_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1318_run24.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285))).map Grid.toRows)
private def box17503_6_gram1318_run32 : Option (Grid 11) := box17503_6_gram1318_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1318_run32_eq : (box17503_6_gram1318_run24.bind (run row17503Orientation.signs 8 0x905250a19541a041958091a890a840989285)) = box17503_6_gram1318_run32 := by decide +kernel

private def box17503_6_gram1318_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1318_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_6_gram1318_run40 : Option (Grid 11) := box17503_6_gram1318_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1318_run40_eq : (box17503_6_gram1318_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_6_gram1318_run40 := by decide +kernel

private theorem box17503_6_gram1318_run : box17503_6_gram1314_right.bind (run row17503Orientation.signs 41 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a081a941) = box17503_6_gram1318_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a081a941 box17503_6_gram1318_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a941 box17503_6_gram1318_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a94195415031 box17503_6_gram1318_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5 box17503_6_gram1318_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905250a19541a041958091a890a840989285 box17503_6_gram1318_run32_eq (box17503_6_gram1318_run40_eq)))))

def box17503_6_gram1318 : Tree 11 := .close 41 0x905250a19541a041958091a890a840989285509290525081a941954191a890a882a5928551a4918354a1a251a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a081a941
private theorem box17503_6_gram1318_checked : box17503_6_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1314_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1318_run (by decide +kernel)

def box17503_6_gram1314 : Tree 11 := .split 12 0x51a4918354a193a8a94191a49183a94151a891a4a3719031 8 10 (-6431044800243) box17503_6_gram1315 box17503_6_gram1318
private theorem box17503_6_gram1314_checked : box17503_6_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1313_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1314_run box17503_6_gram1314_left_eq box17503_6_gram1314_right_eq box17503_6_gram1315_checked box17503_6_gram1318_checked

private def box17503_6_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1313_right.bind (run row17503Orientation.signs 8 0x93a882a554a15081a251a94191a451a4918354a1903193a851a454a1a94151a891a451a49183a371a941))).map Grid.toRows)
private def box17503_6_gram1319_run0 : Option (Grid 11) := box17503_6_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1319_run0_eq : (box17503_6_gram1313_right.bind (run row17503Orientation.signs 8 0x93a882a554a15081a251a94191a451a4918354a1903193a851a454a1a94151a891a451a49183a371a941)) = box17503_6_gram1319_run0 := by decide +kernel

private def box17503_6_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1319_run0.bind (run row17503Orientation.signs 8 0x93a882a554a15081a251a94191a451a4918354a1903193a851a4))).map Grid.toRows)
private def box17503_6_gram1319_run8 : Option (Grid 11) := box17503_6_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1319_run8_eq : (box17503_6_gram1319_run0.bind (run row17503Orientation.signs 8 0x93a882a554a15081a251a94191a451a4918354a1903193a851a4)) = box17503_6_gram1319_run8 := by decide +kernel

private def box17503_6_gram1319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1319_run8.bind (run row17503Orientation.signs 5 0x93a882a554a15081a251))).map Grid.toRows)
private def box17503_6_gram1319_run16 : Option (Grid 11) := box17503_6_gram1319_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1319_run16_eq : (box17503_6_gram1319_run8.bind (run row17503Orientation.signs 5 0x93a882a554a15081a251)) = box17503_6_gram1319_run16 := by decide +kernel

private theorem box17503_6_gram1319_run : box17503_6_gram1313_right.bind (run row17503Orientation.signs 21 0x93a882a554a15081a251a94191a451a4918354a1903193a851a454a1a94151a891a451a49183a371a941) = box17503_6_gram1319_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a882a554a15081a251a94191a451a4918354a1903193a851a454a1a94151a891a451a49183a371a941 box17503_6_gram1319_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a882a554a15081a251a94191a451a4918354a1903193a851a4 box17503_6_gram1319_run8_eq (box17503_6_gram1319_run16_eq))

private def box17503_6_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1319_run16 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1319_left : Option (Grid 11) := box17503_6_gram1319_leftRows.map Grid.ofRows
private theorem box17503_6_gram1319_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1319_run16 0 0 8 10 (-6431044800243) false = box17503_6_gram1319_left := by decide +kernel

private def box17503_6_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1319_run16 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1319_right : Option (Grid 11) := box17503_6_gram1319_rightRows.map Grid.ofRows
private theorem box17503_6_gram1319_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1319_run16 0 0 8 10 (-6431044800243) true = box17503_6_gram1319_right := by decide +kernel

private def box17503_6_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1319_left.bind (run row17503Orientation.signs 8 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4918354a1a94193a853a851a891a49183))).map Grid.toRows)
private def box17503_6_gram1320_run0 : Option (Grid 11) := box17503_6_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1320_run0_eq : (box17503_6_gram1319_left.bind (run row17503Orientation.signs 8 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4918354a1a94193a853a851a891a49183)) = box17503_6_gram1320_run0 := by decide +kernel

private def box17503_6_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1320_run0.bind (run row17503Orientation.signs 8 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4))).map Grid.toRows)
private def box17503_6_gram1320_run8 : Option (Grid 11) := box17503_6_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1320_run8_eq : (box17503_6_gram1320_run0.bind (run row17503Orientation.signs 8 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4)) = box17503_6_gram1320_run8 := by decide +kernel

private def box17503_6_gram1320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1320_run8.bind (run row17503Orientation.signs 6 0x84a5928551a4918395415031))).map Grid.toRows)
private def box17503_6_gram1320_run16 : Option (Grid 11) := box17503_6_gram1320_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1320_run16_eq : (box17503_6_gram1320_run8.bind (run row17503Orientation.signs 6 0x84a5928551a4918395415031)) = box17503_6_gram1320_run16 := by decide +kernel

private theorem box17503_6_gram1320_run : box17503_6_gram1319_left.bind (run row17503Orientation.signs 22 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4918354a1a94193a853a851a891a49183) = box17503_6_gram1320_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4918354a1a94193a853a851a891a49183 box17503_6_gram1320_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4 box17503_6_gram1320_run8_eq (box17503_6_gram1320_run16_eq))

private def box17503_6_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1320_run16 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1320_left : Option (Grid 11) := box17503_6_gram1320_leftRows.map Grid.ofRows
private theorem box17503_6_gram1320_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1320_run16 0 0 1 8 (184904952186484) false = box17503_6_gram1320_left := by decide +kernel

private def box17503_6_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1320_run16 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1320_right : Option (Grid 11) := box17503_6_gram1320_rightRows.map Grid.ofRows
private theorem box17503_6_gram1320_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1320_run16 0 0 1 8 (184904952186484) true = box17503_6_gram1320_right := by decide +kernel

private def box17503_6_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1320_left.bind (run row17503Orientation.signs 8 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943905284a1a3814381a081508195418031))).map Grid.toRows)
private def box17503_6_gram1321_run0 : Option (Grid 11) := box17503_6_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1321_run0_eq : (box17503_6_gram1320_left.bind (run row17503Orientation.signs 8 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943905284a1a3814381a081508195418031)) = box17503_6_gram1321_run0 := by decide +kernel

private def box17503_6_gram1321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1321_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943))).map Grid.toRows)
private def box17503_6_gram1321_run8 : Option (Grid 11) := box17503_6_gram1321_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1321_run8_eq : (box17503_6_gram1321_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943)) = box17503_6_gram1321_run8 := by decide +kernel

private def box17503_6_gram1321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1321_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905240a143819541a0419180913093a8))).map Grid.toRows)
private def box17503_6_gram1321_run16 : Option (Grid 11) := box17503_6_gram1321_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1321_run16_eq : (box17503_6_gram1321_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905240a143819541a0419180913093a8)) = box17503_6_gram1321_run16 := by decide +kernel

private def box17503_6_gram1321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1321_run16.bind (run row17503Orientation.signs 4 0x4098809484934093))).map Grid.toRows)
private def box17503_6_gram1321_run24 : Option (Grid 11) := box17503_6_gram1321_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1321_run24_eq : (box17503_6_gram1321_run16.bind (run row17503Orientation.signs 4 0x4098809484934093)) = box17503_6_gram1321_run24 := by decide +kernel

private theorem box17503_6_gram1321_run : box17503_6_gram1320_left.bind (run row17503Orientation.signs 28 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943905284a1a3814381a081508195418031) = box17503_6_gram1321_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943905284a1a3814381a081508195418031 box17503_6_gram1321_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943 box17503_6_gram1321_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809484934093905240a143819541a0419180913093a8 box17503_6_gram1321_run16_eq (box17503_6_gram1321_run24_eq)))

def box17503_6_gram1321 : Tree 11 := .close 28 0x4098809484934093905240a143819541a0419180913093a891a851a890a850a8a09840989285a943905284a1a3814381a081508195418031
private theorem box17503_6_gram1321_checked : box17503_6_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1320_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1321_run (by decide +kernel)

private def box17503_6_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1320_right.bind (run row17503Orientation.signs 8 0x9052952090a89285a943954390529581a3815381438150818451))).map Grid.toRows)
private def box17503_6_gram1322_run0 : Option (Grid 11) := box17503_6_gram1322_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1322_run0_eq : (box17503_6_gram1320_right.bind (run row17503Orientation.signs 8 0x9052952090a89285a943954390529581a3815381438150818451)) = box17503_6_gram1322_run0 := by decide +kernel

private def box17503_6_gram1322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1322_run0.bind (run row17503Orientation.signs 5 0x9052952090a89285a943))).map Grid.toRows)
private def box17503_6_gram1322_run8 : Option (Grid 11) := box17503_6_gram1322_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1322_run8_eq : (box17503_6_gram1322_run0.bind (run row17503Orientation.signs 5 0x9052952090a89285a943)) = box17503_6_gram1322_run8 := by decide +kernel

private theorem box17503_6_gram1322_run : box17503_6_gram1320_right.bind (run row17503Orientation.signs 13 0x9052952090a89285a943954390529581a3815381438150818451) = box17503_6_gram1322_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9052952090a89285a943954390529581a3815381438150818451 box17503_6_gram1322_run0_eq (box17503_6_gram1322_run8_eq)

def box17503_6_gram1322 : Tree 11 := .close 13 0x9052952090a89285a943954390529581a3815381438150818451
private theorem box17503_6_gram1322_checked : box17503_6_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1320_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1322_run (by decide +kernel)

def box17503_6_gram1320 : Tree 11 := .split 22 0x84a5928551a491839541503193a882a591a454a1a251a94191a451a4918354a1a94193a853a851a891a49183 1 8 (184904952186484) box17503_6_gram1321 box17503_6_gram1322
private theorem box17503_6_gram1320_checked : box17503_6_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1319_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1320_run box17503_6_gram1320_left_eq box17503_6_gram1320_right_eq box17503_6_gram1321_checked box17503_6_gram1322_checked

private def box17503_6_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1319_right.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a853a851a890a8928591a491839541))).map Grid.toRows)
private def box17503_6_gram1323_run0 : Option (Grid 11) := box17503_6_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1323_run0_eq : (box17503_6_gram1319_right.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a853a851a890a8928591a491839541)) = box17503_6_gram1323_run0 := by decide +kernel

private def box17503_6_gram1323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1323_run0.bind (run row17503Orientation.signs 8 0x8490409884a5905254a1405195415031))).map Grid.toRows)
private def box17503_6_gram1323_run8 : Option (Grid 11) := box17503_6_gram1323_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1323_run8_eq : (box17503_6_gram1323_run0.bind (run row17503Orientation.signs 8 0x8490409884a5905254a1405195415031)) = box17503_6_gram1323_run8 := by decide +kernel

private theorem box17503_6_gram1323_run : box17503_6_gram1319_right.bind (run row17503Orientation.signs 16 0x8490409884a5905254a140519541503195a853a851a890a8928591a491839541) = box17503_6_gram1323_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8490409884a5905254a140519541503195a853a851a890a8928591a491839541 box17503_6_gram1323_run0_eq (box17503_6_gram1323_run8_eq)

def box17503_6_gram1323 : Tree 11 := .close 16 0x8490409884a5905254a140519541503195a853a851a890a8928591a491839541
private theorem box17503_6_gram1323_checked : box17503_6_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1319_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1323_run (by decide +kernel)

def box17503_6_gram1319 : Tree 11 := .split 21 0x93a882a554a15081a251a94191a451a4918354a1903193a851a454a1a94151a891a451a49183a371a941 8 10 (-6431044800243) box17503_6_gram1320 box17503_6_gram1323
private theorem box17503_6_gram1319_checked : box17503_6_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1313_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1319_run box17503_6_gram1319_left_eq box17503_6_gram1319_right_eq box17503_6_gram1320_checked box17503_6_gram1323_checked

def box17503_6_gram1313 : Tree 11 := .split 5 0x938191a49183a0838031 1 10 (159067640473903) box17503_6_gram1314 box17503_6_gram1319
private theorem box17503_6_gram1313_checked : box17503_6_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1297_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1313_run box17503_6_gram1313_left_eq box17503_6_gram1313_right_eq box17503_6_gram1314_checked box17503_6_gram1319_checked

def box17503_6_gram1297 : Tree 11 := .split 4 0x84a554a151a451a8 1 8 (172583114980650) box17503_6_gram1298 box17503_6_gram1313
theorem box17503_6_gram1297_checked : box17503_6_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1265_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1297_run box17503_6_gram1297_left_eq box17503_6_gram1297_right_eq box17503_6_gram1298_checked box17503_6_gram1313_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
