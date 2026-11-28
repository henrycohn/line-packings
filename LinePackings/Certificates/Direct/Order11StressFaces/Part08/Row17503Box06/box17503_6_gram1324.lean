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
private def box17503_6_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1264_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_6_gram1324_run0 : Option (Grid 11) := box17503_6_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1324_run0_eq : (box17503_6_gram1264_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram1324_run0 := by decide +kernel

private theorem box17503_6_gram1324_run : box17503_6_gram1264_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram1324_run0 :=
  box17503_6_gram1324_run0_eq

private def box17503_6_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1324_run0 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram1324_left : Option (Grid 11) := box17503_6_gram1324_leftRows.map Grid.ofRows
private theorem box17503_6_gram1324_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1324_run0 0 0 8 10 (-19150761106381) false = box17503_6_gram1324_left := by decide +kernel

private def box17503_6_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1324_run0 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram1324_right : Option (Grid 11) := box17503_6_gram1324_rightRows.map Grid.ofRows
private theorem box17503_6_gram1324_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1324_run0 0 0 8 10 (-19150761106381) true = box17503_6_gram1324_right := by decide +kernel

private theorem box17503_6_gram1325_run : box17503_6_gram1324_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1324_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1324_left

private def box17503_6_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1324_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1325_left : Option (Grid 11) := box17503_6_gram1325_leftRows.map Grid.ofRows
private theorem box17503_6_gram1325_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1324_left 0 0 1 8 (172583114980650) false = box17503_6_gram1325_left := by decide +kernel

private def box17503_6_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1324_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1325_right : Option (Grid 11) := box17503_6_gram1325_rightRows.map Grid.ofRows
private theorem box17503_6_gram1325_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1324_left 0 0 1 8 (172583114980650) true = box17503_6_gram1325_right := by decide +kernel

private def box17503_6_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1325_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a891838031))).map Grid.toRows)
private def box17503_6_gram1326_run0 : Option (Grid 11) := box17503_6_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1326_run0_eq : (box17503_6_gram1325_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a891838031)) = box17503_6_gram1326_run0 := by decide +kernel

private theorem box17503_6_gram1326_run : box17503_6_gram1325_left.bind (run row17503Orientation.signs 6 0x51a454a151a451a891838031) = box17503_6_gram1326_run0 :=
  box17503_6_gram1326_run0_eq

private def box17503_6_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1326_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1326_left : Option (Grid 11) := box17503_6_gram1326_leftRows.map Grid.ofRows
private theorem box17503_6_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1326_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1326_left := by decide +kernel

private def box17503_6_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1326_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1326_right : Option (Grid 11) := box17503_6_gram1326_rightRows.map Grid.ofRows
private theorem box17503_6_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1326_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1326_right := by decide +kernel

private def box17503_6_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1326_left.bind (run row17503Orientation.signs 5 0x938184a591a454a1a371))).map Grid.toRows)
private def box17503_6_gram1327_run0 : Option (Grid 11) := box17503_6_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1327_run0_eq : (box17503_6_gram1326_left.bind (run row17503Orientation.signs 5 0x938184a591a454a1a371)) = box17503_6_gram1327_run0 := by decide +kernel

private theorem box17503_6_gram1327_run : box17503_6_gram1326_left.bind (run row17503Orientation.signs 5 0x938184a591a454a1a371) = box17503_6_gram1327_run0 :=
  box17503_6_gram1327_run0_eq

private def box17503_6_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1327_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1327_left : Option (Grid 11) := box17503_6_gram1327_leftRows.map Grid.ofRows
private theorem box17503_6_gram1327_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1327_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1327_left := by decide +kernel

private def box17503_6_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1327_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1327_right : Option (Grid 11) := box17503_6_gram1327_rightRows.map Grid.ofRows
private theorem box17503_6_gram1327_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1327_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1327_right := by decide +kernel

private def box17503_6_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1327_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a251903151a454a1a94191a851a8))).map Grid.toRows)
private def box17503_6_gram1328_run0 : Option (Grid 11) := box17503_6_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1328_run0_eq : (box17503_6_gram1327_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a251903151a454a1a94191a851a8)) = box17503_6_gram1328_run0 := by decide +kernel

private def box17503_6_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1328_run0.bind (run row17503Orientation.signs 2 0x93a851a4))).map Grid.toRows)
private def box17503_6_gram1328_run8 : Option (Grid 11) := box17503_6_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1328_run8_eq : (box17503_6_gram1328_run0.bind (run row17503Orientation.signs 2 0x93a851a4)) = box17503_6_gram1328_run8 := by decide +kernel

private theorem box17503_6_gram1328_run : box17503_6_gram1327_left.bind (run row17503Orientation.signs 10 0x93a851a454a1a251903151a454a1a94191a851a8) = box17503_6_gram1328_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a851a454a1a251903151a454a1a94191a851a8 box17503_6_gram1328_run0_eq (box17503_6_gram1328_run8_eq)

private def box17503_6_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1328_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1328_left : Option (Grid 11) := box17503_6_gram1328_leftRows.map Grid.ofRows
private theorem box17503_6_gram1328_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1328_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1328_left := by decide +kernel

private def box17503_6_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1328_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1328_right : Option (Grid 11) := box17503_6_gram1328_rightRows.map Grid.ofRows
private theorem box17503_6_gram1328_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1328_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1328_right := by decide +kernel

private def box17503_6_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1328_left.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8a94384a1a3814381a081508140818031))).map Grid.toRows)
private def box17503_6_gram1329_run0 : Option (Grid 11) := box17503_6_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1329_run0_eq : (box17503_6_gram1328_left.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8a94384a1a3814381a081508140818031)) = box17503_6_gram1329_run0 := by decide +kernel

private def box17503_6_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1329_run0.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8))).map Grid.toRows)
private def box17503_6_gram1329_run8 : Option (Grid 11) := box17503_6_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1329_run8_eq : (box17503_6_gram1329_run0.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8)) = box17503_6_gram1329_run8 := by decide +kernel

private def box17503_6_gram1329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1329_run8.bind (run row17503Orientation.signs 6 0x84104098905295a892a8a285))).map Grid.toRows)
private def box17503_6_gram1329_run16 : Option (Grid 11) := box17503_6_gram1329_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1329_run16_eq : (box17503_6_gram1329_run8.bind (run row17503Orientation.signs 6 0x84104098905295a892a8a285)) = box17503_6_gram1329_run16 := by decide +kernel

private theorem box17503_6_gram1329_run : box17503_6_gram1328_left.bind (run row17503Orientation.signs 22 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8a94384a1a3814381a081508140818031) = box17503_6_gram1329_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8a94384a1a3814381a081508140818031 box17503_6_gram1329_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8 box17503_6_gram1329_run8_eq (box17503_6_gram1329_run16_eq))

def box17503_6_gram1329 : Tree 11 := .close 22 0x84104098905295a892a8a285928595a3a943438182a093a853a850a8a94384a1a3814381a081508140818031
private theorem box17503_6_gram1329_checked : box17503_6_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1328_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1329_run (by decide +kernel)

private def box17503_6_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1328_right.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8a083a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram1330_run0 : Option (Grid 11) := box17503_6_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1330_run0_eq : (box17503_6_gram1328_right.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8a083a94384a150a1a3814381a0818031)) = box17503_6_gram1330_run0 := by decide +kernel

private def box17503_6_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1330_run0.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8))).map Grid.toRows)
private def box17503_6_gram1330_run8 : Option (Grid 11) := box17503_6_gram1330_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1330_run8_eq : (box17503_6_gram1330_run0.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8)) = box17503_6_gram1330_run8 := by decide +kernel

private def box17503_6_gram1330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1330_run8.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a25142512130321032a9))).map Grid.toRows)
private def box17503_6_gram1330_run16 : Option (Grid 11) := box17503_6_gram1330_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1330_run16_eq : (box17503_6_gram1330_run8.bind (run row17503Orientation.signs 8 0x321021a5329492a3a293a25142512130321032a9)) = box17503_6_gram1330_run16 := by decide +kernel

private def box17503_6_gram1330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1330_run16.bind (run row17503Orientation.signs 2 0x321021a5))).map Grid.toRows)
private def box17503_6_gram1330_run24 : Option (Grid 11) := box17503_6_gram1330_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1330_run24_eq : (box17503_6_gram1330_run16.bind (run row17503Orientation.signs 2 0x321021a5)) = box17503_6_gram1330_run24 := by decide +kernel

private theorem box17503_6_gram1330_run : box17503_6_gram1328_right.bind (run row17503Orientation.signs 26 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8a083a94384a150a1a3814381a0818031) = box17503_6_gram1330_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8a083a94384a150a1a3814381a0818031 box17503_6_gram1330_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8 box17503_6_gram1330_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a5329492a3a293a25142512130321032a9 box17503_6_gram1330_run16_eq (box17503_6_gram1330_run24_eq)))

def box17503_6_gram1330 : Tree 11 := .close 26 0x321021a5329492a3a293a25142512130321032a993a8a9434381a251215093a851a850a8a083a94384a150a1a3814381a0818031
private theorem box17503_6_gram1330_checked : box17503_6_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1328_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1330_run (by decide +kernel)

def box17503_6_gram1328 : Tree 11 := .split 10 0x93a851a454a1a251903151a454a1a94191a851a8 1 8 (160261277774816) box17503_6_gram1329 box17503_6_gram1330
private theorem box17503_6_gram1328_checked : box17503_6_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1327_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1328_run box17503_6_gram1328_left_eq box17503_6_gram1328_right_eq box17503_6_gram1329_checked box17503_6_gram1330_checked

private def box17503_6_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1327_right.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94191a451a454a1a94151a891a49183a941))).map Grid.toRows)
private def box17503_6_gram1331_run0 : Option (Grid 11) := box17503_6_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1331_run0_eq : (box17503_6_gram1327_right.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94191a451a454a1a94151a891a49183a941)) = box17503_6_gram1331_run0 := by decide +kernel

private def box17503_6_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1331_run0.bind (run row17503Orientation.signs 5 0xa25193a851a454a1a941))).map Grid.toRows)
private def box17503_6_gram1331_run8 : Option (Grid 11) := box17503_6_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1331_run8_eq : (box17503_6_gram1331_run0.bind (run row17503Orientation.signs 5 0xa25193a851a454a1a941)) = box17503_6_gram1331_run8 := by decide +kernel

private theorem box17503_6_gram1331_run : box17503_6_gram1327_right.bind (run row17503Orientation.signs 13 0xa25193a851a454a1a94191a451a454a1a94151a891a49183a941) = box17503_6_gram1331_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25193a851a454a1a94191a451a454a1a94151a891a49183a941 box17503_6_gram1331_run0_eq (box17503_6_gram1331_run8_eq)

private def box17503_6_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1331_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1331_left : Option (Grid 11) := box17503_6_gram1331_leftRows.map Grid.ofRows
private theorem box17503_6_gram1331_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1331_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1331_left := by decide +kernel

private def box17503_6_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1331_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1331_right : Option (Grid 11) := box17503_6_gram1331_rightRows.map Grid.ofRows
private theorem box17503_6_gram1331_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1331_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1331_right := by decide +kernel

private def box17503_6_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1331_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a853a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_6_gram1332_run0 : Option (Grid 11) := box17503_6_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1332_run0_eq : (box17503_6_gram1331_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a853a850a8a94384a140a1a3814381a081508190318031)) = box17503_6_gram1332_run0 := by decide +kernel

private def box17503_6_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1332_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a853a850a8a943))).map Grid.toRows)
private def box17503_6_gram1332_run8 : Option (Grid 11) := box17503_6_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1332_run8_eq : (box17503_6_gram1332_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a853a850a8a943)) = box17503_6_gram1332_run8 := by decide +kernel

private def box17503_6_gram1332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1332_run8.bind (run row17503Orientation.signs 6 0xa84084104098905292a8a285))).map Grid.toRows)
private def box17503_6_gram1332_run16 : Option (Grid 11) := box17503_6_gram1332_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1332_run16_eq : (box17503_6_gram1332_run8.bind (run row17503Orientation.signs 6 0xa84084104098905292a8a285)) = box17503_6_gram1332_run16 := by decide +kernel

private theorem box17503_6_gram1332_run : box17503_6_gram1331_left.bind (run row17503Orientation.signs 22 0xa84084104098905292a8a2859285a943954382a093a853a850a8a94384a140a1a3814381a081508190318031) = box17503_6_gram1332_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa84084104098905292a8a2859285a943954382a093a853a850a8a94384a140a1a3814381a081508190318031 box17503_6_gram1332_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084104098905292a8a2859285a943954382a093a853a850a8a943 box17503_6_gram1332_run8_eq (box17503_6_gram1332_run16_eq))

def box17503_6_gram1332 : Tree 11 := .close 22 0xa84084104098905292a8a2859285a943954382a093a853a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_6_gram1332_checked : box17503_6_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1331_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1332_run (by decide +kernel)

private def box17503_6_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1331_right.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_6_gram1333_run0 : Option (Grid 11) := box17503_6_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1333_run0_eq : (box17503_6_gram1331_right.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8a94384a1a3814381a081508190318031)) = box17503_6_gram1333_run0 := by decide +kernel

private def box17503_6_gram1333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1333_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8))).map Grid.toRows)
private def box17503_6_gram1333_run8 : Option (Grid 11) := box17503_6_gram1333_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1333_run8_eq : (box17503_6_gram1333_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8)) = box17503_6_gram1333_run8 := by decide +kernel

private def box17503_6_gram1333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1333_run8.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a1))).map Grid.toRows)
private def box17503_6_gram1333_run16 : Option (Grid 11) := box17503_6_gram1333_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1333_run16_eq : (box17503_6_gram1333_run8.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a1)) = box17503_6_gram1333_run16 := by decide +kernel

private def box17503_6_gram1333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1333_run16.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a0))).map Grid.toRows)
private def box17503_6_gram1333_run24 : Option (Grid 11) := box17503_6_gram1333_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1333_run24_eq : (box17503_6_gram1333_run16.bind (run row17503Orientation.signs 8 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a0)) = box17503_6_gram1333_run24 := by decide +kernel

private def box17503_6_gram1333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1333_run24.bind (run row17503Orientation.signs 6 0xa941a92121a0a980a2809130))).map Grid.toRows)
private def box17503_6_gram1333_run32 : Option (Grid 11) := box17503_6_gram1333_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1333_run32_eq : (box17503_6_gram1333_run24.bind (run row17503Orientation.signs 6 0xa941a92121a0a980a2809130)) = box17503_6_gram1333_run32 := by decide +kernel

private theorem box17503_6_gram1333_run : box17503_6_gram1331_right.bind (run row17503Orientation.signs 38 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8a94384a1a3814381a081508190318031) = box17503_6_gram1333_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8a94384a1a3814381a081508190318031 box17503_6_gram1333_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8 box17503_6_gram1333_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a1 box17503_6_gram1333_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a0 box17503_6_gram1333_run24_eq (box17503_6_gram1333_run32_eq))))

def box17503_6_gram1333 : Tree 11 := .close 38 0xa941a92121a0a980a2809130a298a0988295a28592859052503182a095a8928591a451a4a293a943954354a14381a25182a093a853a851a890a850a8a94384a1a3814381a081508190318031
private theorem box17503_6_gram1333_checked : box17503_6_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1331_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1333_run (by decide +kernel)

def box17503_6_gram1331 : Tree 11 := .split 13 0xa25193a851a454a1a94191a451a454a1a94151a891a49183a941 1 8 (160261277774816) box17503_6_gram1332 box17503_6_gram1333
private theorem box17503_6_gram1331_checked : box17503_6_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1327_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1331_run box17503_6_gram1331_left_eq box17503_6_gram1331_right_eq box17503_6_gram1332_checked box17503_6_gram1333_checked

def box17503_6_gram1327 : Tree 11 := .split 5 0x938184a591a454a1a371 8 10 (-31870477412520) box17503_6_gram1328 box17503_6_gram1331
private theorem box17503_6_gram1327_checked : box17503_6_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1326_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1327_run box17503_6_gram1327_left_eq box17503_6_gram1327_right_eq box17503_6_gram1328_checked box17503_6_gram1331_checked

private def box17503_6_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1326_right.bind (run row17503Orientation.signs 8 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a487a387a154a140a19381a941a341a031))).map Grid.toRows)
private def box17503_6_gram1334_run0 : Option (Grid 11) := box17503_6_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1334_run0_eq : (box17503_6_gram1326_right.bind (run row17503Orientation.signs 8 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a487a387a154a140a19381a941a341a031)) = box17503_6_gram1334_run0 := by decide +kernel

private def box17503_6_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1334_run0.bind (run row17503Orientation.signs 8 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a4))).map Grid.toRows)
private def box17503_6_gram1334_run8 : Option (Grid 11) := box17503_6_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1334_run8_eq : (box17503_6_gram1334_run0.bind (run row17503Orientation.signs 8 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a4)) = box17503_6_gram1334_run8 := by decide +kernel

private def box17503_6_gram1334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1334_run8.bind (run row17503Orientation.signs 6 0xa943508193a851a4a3717183))).map Grid.toRows)
private def box17503_6_gram1334_run16 : Option (Grid 11) := box17503_6_gram1334_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1334_run16_eq : (box17503_6_gram1334_run8.bind (run row17503Orientation.signs 6 0xa943508193a851a4a3717183)) = box17503_6_gram1334_run16 := by decide +kernel

private theorem box17503_6_gram1334_run : box17503_6_gram1326_right.bind (run row17503Orientation.signs 22 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a487a387a154a140a19381a941a341a031) = box17503_6_gram1334_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a487a387a154a140a19381a941a341a031 box17503_6_gram1334_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a4 box17503_6_gram1334_run8_eq (box17503_6_gram1334_run16_eq))

private def box17503_6_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1334_run16 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1334_left : Option (Grid 11) := box17503_6_gram1334_leftRows.map Grid.ofRows
private theorem box17503_6_gram1334_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1334_run16 0 0 8 10 (-31870477412520) false = box17503_6_gram1334_left := by decide +kernel

private def box17503_6_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1334_run16 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1334_right : Option (Grid 11) := box17503_6_gram1334_rightRows.map Grid.ofRows
private theorem box17503_6_gram1334_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1334_run16 0 0 8 10 (-31870477412520) true = box17503_6_gram1334_right := by decide +kernel

private def box17503_6_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1334_left.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a853a851a850a8718387a184a140a1a081))).map Grid.toRows)
private def box17503_6_gram1335_run0 : Option (Grid 11) := box17503_6_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1335_run0_eq : (box17503_6_gram1334_left.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a853a851a850a8718387a184a140a1a081)) = box17503_6_gram1335_run0 := by decide +kernel

private def box17503_6_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1335_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a8))).map Grid.toRows)
private def box17503_6_gram1335_run8 : Option (Grid 11) := box17503_6_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1335_run8_eq : (box17503_6_gram1335_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a8)) = box17503_6_gram1335_run8 := by decide +kernel

private def box17503_6_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1335_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a3))).map Grid.toRows)
private def box17503_6_gram1335_run16 : Option (Grid 11) := box17503_6_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1335_run16_eq : (box17503_6_gram1335_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a3)) = box17503_6_gram1335_run16 := by decide +kernel

private def box17503_6_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1335_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052))).map Grid.toRows)
private def box17503_6_gram1335_run24 : Option (Grid 11) := box17503_6_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1335_run24_eq : (box17503_6_gram1335_run16.bind (run row17503Orientation.signs 8 0x321032a993a821a5a285a293a943438182a084903210a2939052)) = box17503_6_gram1335_run24 := by decide +kernel

private def box17503_6_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1335_run24.bind (run row17503Orientation.signs 5 0x321032a993a821a5a285))).map Grid.toRows)
private def box17503_6_gram1335_run32 : Option (Grid 11) := box17503_6_gram1335_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1335_run32_eq : (box17503_6_gram1335_run24.bind (run row17503Orientation.signs 5 0x321032a993a821a5a285)) = box17503_6_gram1335_run32 := by decide +kernel

private theorem box17503_6_gram1335_run : box17503_6_gram1334_left.bind (run row17503Orientation.signs 37 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a853a851a850a8718387a184a140a1a081) = box17503_6_gram1335_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a853a851a850a8718387a184a140a1a081 box17503_6_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a8 box17503_6_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a3 box17503_6_gram1335_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a993a821a5a285a293a943438182a084903210a2939052 box17503_6_gram1335_run24_eq (box17503_6_gram1335_run32_eq))))

def box17503_6_gram1335 : Tree 11 := .close 37 0x321032a993a821a5a285a293a943438182a084903210a2939052a251903195a893a884a591a451a495a392a3a94354a14381a371a251215093a853a851a850a8718387a184a140a1a081
private theorem box17503_6_gram1335_checked : box17503_6_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1334_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1335_run (by decide +kernel)

private def box17503_6_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1334_right.bind (run row17503Orientation.signs 8 0x93a853a851a4a94354a1a371a25184a551a4718354a1903193a851a887a3))).map Grid.toRows)
private def box17503_6_gram1336_run0 : Option (Grid 11) := box17503_6_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1336_run0_eq : (box17503_6_gram1334_right.bind (run row17503Orientation.signs 8 0x93a853a851a4a94354a1a371a25184a551a4718354a1903193a851a887a3)) = box17503_6_gram1336_run0 := by decide +kernel

private def box17503_6_gram1336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1336_run0.bind (run row17503Orientation.signs 7 0x93a853a851a4a94354a1a371a251))).map Grid.toRows)
private def box17503_6_gram1336_run8 : Option (Grid 11) := box17503_6_gram1336_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1336_run8_eq : (box17503_6_gram1336_run0.bind (run row17503Orientation.signs 7 0x93a853a851a4a94354a1a371a251)) = box17503_6_gram1336_run8 := by decide +kernel

private theorem box17503_6_gram1336_run : box17503_6_gram1334_right.bind (run row17503Orientation.signs 15 0x93a853a851a4a94354a1a371a25184a551a4718354a1903193a851a887a3) = box17503_6_gram1336_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a853a851a4a94354a1a371a25184a551a4718354a1903193a851a887a3 box17503_6_gram1336_run0_eq (box17503_6_gram1336_run8_eq)

private def box17503_6_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1336_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1336_left : Option (Grid 11) := box17503_6_gram1336_leftRows.map Grid.ofRows
private theorem box17503_6_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1336_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1336_left := by decide +kernel

private def box17503_6_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1336_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1336_right : Option (Grid 11) := box17503_6_gram1336_rightRows.map Grid.ofRows
private theorem box17503_6_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1336_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1336_right := by decide +kernel

private def box17503_6_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1336_left.bind (run row17503Orientation.signs 8 0x841040989052503195a850a895a392a3a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1337_run0 : Option (Grid 11) := box17503_6_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1337_run0_eq : (box17503_6_gram1336_left.bind (run row17503Orientation.signs 8 0x841040989052503195a850a895a392a3a94384a1a3814381a08150818031)) = box17503_6_gram1337_run0 := by decide +kernel

private def box17503_6_gram1337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1337_run0.bind (run row17503Orientation.signs 7 0x841040989052503195a850a895a3))).map Grid.toRows)
private def box17503_6_gram1337_run8 : Option (Grid 11) := box17503_6_gram1337_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1337_run8_eq : (box17503_6_gram1337_run0.bind (run row17503Orientation.signs 7 0x841040989052503195a850a895a3)) = box17503_6_gram1337_run8 := by decide +kernel

private theorem box17503_6_gram1337_run : box17503_6_gram1336_left.bind (run row17503Orientation.signs 15 0x841040989052503195a850a895a392a3a94384a1a3814381a08150818031) = box17503_6_gram1337_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x841040989052503195a850a895a392a3a94384a1a3814381a08150818031 box17503_6_gram1337_run0_eq (box17503_6_gram1337_run8_eq)

def box17503_6_gram1337 : Tree 11 := .close 15 0x841040989052503195a850a895a392a3a94384a1a3814381a08150818031
private theorem box17503_6_gram1337_checked : box17503_6_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1336_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1337_run (by decide +kernel)

private def box17503_6_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1336_right.bind (run row17503Orientation.signs 8 0x9052504254a1425192312150321095a851a890a842a521a591a495a3a293a94340a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1338_run0 : Option (Grid 11) := box17503_6_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1338_run0_eq : (box17503_6_gram1336_right.bind (run row17503Orientation.signs 8 0x9052504254a1425192312150321095a851a890a842a521a591a495a3a293a94340a1a3814381a08150818031)) = box17503_6_gram1338_run0 := by decide +kernel

private def box17503_6_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1338_run0.bind (run row17503Orientation.signs 8 0x9052504254a1425192312150321095a851a890a842a521a591a495a3))).map Grid.toRows)
private def box17503_6_gram1338_run8 : Option (Grid 11) := box17503_6_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1338_run8_eq : (box17503_6_gram1338_run0.bind (run row17503Orientation.signs 8 0x9052504254a1425192312150321095a851a890a842a521a591a495a3)) = box17503_6_gram1338_run8 := by decide +kernel

private def box17503_6_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1338_run8.bind (run row17503Orientation.signs 6 0x9052504254a1425192312150))).map Grid.toRows)
private def box17503_6_gram1338_run16 : Option (Grid 11) := box17503_6_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1338_run16_eq : (box17503_6_gram1338_run8.bind (run row17503Orientation.signs 6 0x9052504254a1425192312150)) = box17503_6_gram1338_run16 := by decide +kernel

private theorem box17503_6_gram1338_run : box17503_6_gram1336_right.bind (run row17503Orientation.signs 22 0x9052504254a1425192312150321095a851a890a842a521a591a495a3a293a94340a1a3814381a08150818031) = box17503_6_gram1338_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504254a1425192312150321095a851a890a842a521a591a495a3a293a94340a1a3814381a08150818031 box17503_6_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504254a1425192312150321095a851a890a842a521a591a495a3 box17503_6_gram1338_run8_eq (box17503_6_gram1338_run16_eq))

def box17503_6_gram1338 : Tree 11 := .close 22 0x9052504254a1425192312150321095a851a890a842a521a591a495a3a293a94340a1a3814381a08150818031
private theorem box17503_6_gram1338_checked : box17503_6_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1336_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1338_run (by decide +kernel)

def box17503_6_gram1336 : Tree 11 := .split 15 0x93a853a851a4a94354a1a371a25184a551a4718354a1903193a851a887a3 1 8 (160261277774816) box17503_6_gram1337 box17503_6_gram1338
private theorem box17503_6_gram1336_checked : box17503_6_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1334_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1336_run box17503_6_gram1336_left_eq box17503_6_gram1336_right_eq box17503_6_gram1337_checked box17503_6_gram1338_checked

def box17503_6_gram1334 : Tree 11 := .split 22 0xa943508193a851a4a371718354a14381a94184a091a851a891a451a487a387a154a140a19381a941a341a031 8 10 (-31870477412520) box17503_6_gram1335 box17503_6_gram1336
private theorem box17503_6_gram1334_checked : box17503_6_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1326_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1334_run box17503_6_gram1334_left_eq box17503_6_gram1334_right_eq box17503_6_gram1335_checked box17503_6_gram1336_checked

def box17503_6_gram1326 : Tree 11 := .split 6 0x51a454a151a451a891838031 1 10 (184507073086180) box17503_6_gram1327 box17503_6_gram1334
private theorem box17503_6_gram1326_checked : box17503_6_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1325_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1326_run box17503_6_gram1326_left_eq box17503_6_gram1326_right_eq box17503_6_gram1327_checked box17503_6_gram1334_checked

private def box17503_6_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1325_right.bind (run row17503Orientation.signs 7 0x51a454a151a491a851a8a0818031))).map Grid.toRows)
private def box17503_6_gram1339_run0 : Option (Grid 11) := box17503_6_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1339_run0_eq : (box17503_6_gram1325_right.bind (run row17503Orientation.signs 7 0x51a454a151a491a851a8a0818031)) = box17503_6_gram1339_run0 := by decide +kernel

private theorem box17503_6_gram1339_run : box17503_6_gram1325_right.bind (run row17503Orientation.signs 7 0x51a454a151a491a851a8a0818031) = box17503_6_gram1339_run0 :=
  box17503_6_gram1339_run0_eq

private def box17503_6_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1339_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1339_left : Option (Grid 11) := box17503_6_gram1339_leftRows.map Grid.ofRows
private theorem box17503_6_gram1339_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1339_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1339_left := by decide +kernel

private def box17503_6_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1339_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1339_right : Option (Grid 11) := box17503_6_gram1339_rightRows.map Grid.ofRows
private theorem box17503_6_gram1339_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1339_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1339_right := by decide +kernel

private def box17503_6_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1339_left.bind (run row17503Orientation.signs 8 0x321091a451a49183215093a854a15081a94191a451a454a14381a941a31051a884a591a451a454a1a941a031))).map Grid.toRows)
private def box17503_6_gram1340_run0 : Option (Grid 11) := box17503_6_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1340_run0_eq : (box17503_6_gram1339_left.bind (run row17503Orientation.signs 8 0x321091a451a49183215093a854a15081a94191a451a454a14381a941a31051a884a591a451a454a1a941a031)) = box17503_6_gram1340_run0 := by decide +kernel

private def box17503_6_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1340_run0.bind (run row17503Orientation.signs 8 0x321091a451a49183215093a854a15081a94191a451a454a14381a941))).map Grid.toRows)
private def box17503_6_gram1340_run8 : Option (Grid 11) := box17503_6_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1340_run8_eq : (box17503_6_gram1340_run0.bind (run row17503Orientation.signs 8 0x321091a451a49183215093a854a15081a94191a451a454a14381a941)) = box17503_6_gram1340_run8 := by decide +kernel

private def box17503_6_gram1340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1340_run8.bind (run row17503Orientation.signs 6 0x321091a451a49183215093a8))).map Grid.toRows)
private def box17503_6_gram1340_run16 : Option (Grid 11) := box17503_6_gram1340_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1340_run16_eq : (box17503_6_gram1340_run8.bind (run row17503Orientation.signs 6 0x321091a451a49183215093a8)) = box17503_6_gram1340_run16 := by decide +kernel

private theorem box17503_6_gram1340_run : box17503_6_gram1339_left.bind (run row17503Orientation.signs 22 0x321091a451a49183215093a854a15081a94191a451a454a14381a941a31051a884a591a451a454a1a941a031) = box17503_6_gram1340_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321091a451a49183215093a854a15081a94191a451a454a14381a941a31051a884a591a451a454a1a941a031 box17503_6_gram1340_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321091a451a49183215093a854a15081a94191a451a454a14381a941 box17503_6_gram1340_run8_eq (box17503_6_gram1340_run16_eq))

private def box17503_6_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1340_run16 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1340_left : Option (Grid 11) := box17503_6_gram1340_leftRows.map Grid.ofRows
private theorem box17503_6_gram1340_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1340_run16 0 0 8 10 (-31870477412520) false = box17503_6_gram1340_left := by decide +kernel

private def box17503_6_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1340_run16 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1340_right : Option (Grid 11) := box17503_6_gram1340_rightRows.map Grid.ofRows
private theorem box17503_6_gram1340_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1340_run16 0 0 8 10 (-31870477412520) true = box17503_6_gram1340_right := by decide +kernel

private def box17503_6_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1340_left.bind (run row17503Orientation.signs 8 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451a2512150a31093a891a851a884a1a081))).map Grid.toRows)
private def box17503_6_gram1341_run0 : Option (Grid 11) := box17503_6_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1341_run0_eq : (box17503_6_gram1340_left.bind (run row17503Orientation.signs 8 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451a2512150a31093a891a851a884a1a081)) = box17503_6_gram1341_run0 := by decide +kernel

private def box17503_6_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1341_run0.bind (run row17503Orientation.signs 8 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451))).map Grid.toRows)
private def box17503_6_gram1341_run8 : Option (Grid 11) := box17503_6_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1341_run8_eq : (box17503_6_gram1341_run0.bind (run row17503Orientation.signs 8 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451)) = box17503_6_gram1341_run8 := by decide +kernel

private def box17503_6_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1341_run8.bind (run row17503Orientation.signs 8 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a8))).map Grid.toRows)
private def box17503_6_gram1341_run16 : Option (Grid 11) := box17503_6_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1341_run16_eq : (box17503_6_gram1341_run8.bind (run row17503Orientation.signs 8 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a8)) = box17503_6_gram1341_run16 := by decide +kernel

private def box17503_6_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1341_run16.bind (run row17503Orientation.signs 7 0xa254a2934293a94354a192a14381))).map Grid.toRows)
private def box17503_6_gram1341_run24 : Option (Grid 11) := box17503_6_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1341_run24_eq : (box17503_6_gram1341_run16.bind (run row17503Orientation.signs 7 0xa254a2934293a94354a192a14381)) = box17503_6_gram1341_run24 := by decide +kernel

private theorem box17503_6_gram1341_run : box17503_6_gram1340_left.bind (run row17503Orientation.signs 31 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451a2512150a31093a891a851a884a1a081) = box17503_6_gram1341_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451a2512150a31093a891a851a884a1a081 box17503_6_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451 box17503_6_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a8 box17503_6_gram1341_run16_eq (box17503_6_gram1341_run24_eq)))

def box17503_6_gram1341 : Tree 11 := .close 31 0xa254a2934293a94354a192a143818451a2514251a3212130321032a993a842a591a451a4a293a94354a143818451a2512150a31093a891a851a884a1a081
private theorem box17503_6_gram1341_checked : box17503_6_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1340_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1341_run (by decide +kernel)

private def box17503_6_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1340_right.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a9415031215093a853a891a851a891a4a941))).map Grid.toRows)
private def box17503_6_gram1342_run0 : Option (Grid 11) := box17503_6_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1342_run0_eq : (box17503_6_gram1340_right.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a9415031215093a853a891a851a891a4a941)) = box17503_6_gram1342_run0 := by decide +kernel

private def box17503_6_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1342_run0.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a941))).map Grid.toRows)
private def box17503_6_gram1342_run8 : Option (Grid 11) := box17503_6_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1342_run8_eq : (box17503_6_gram1342_run0.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a941)) = box17503_6_gram1342_run8 := by decide +kernel

private def box17503_6_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1342_run8.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a941903150312150))).map Grid.toRows)
private def box17503_6_gram1342_run16 : Option (Grid 11) := box17503_6_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1342_run16_eq : (box17503_6_gram1342_run8.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a941903150312150)) = box17503_6_gram1342_run16 := by decide +kernel

private def box17503_6_gram1342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1342_run16.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a59052))).map Grid.toRows)
private def box17503_6_gram1342_run24 : Option (Grid 11) := box17503_6_gram1342_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1342_run24_eq : (box17503_6_gram1342_run16.bind (run row17503Orientation.signs 8 0x20544293924342515041215043104210321093a8409884a59052)) = box17503_6_gram1342_run24 := by decide +kernel

private def box17503_6_gram1342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1342_run24.bind (run row17503Orientation.signs 5 0x20544293924342515041))).map Grid.toRows)
private def box17503_6_gram1342_run32 : Option (Grid 11) := box17503_6_gram1342_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1342_run32_eq : (box17503_6_gram1342_run24.bind (run row17503Orientation.signs 5 0x20544293924342515041)) = box17503_6_gram1342_run32 := by decide +kernel

private theorem box17503_6_gram1342_run : box17503_6_gram1340_right.bind (run row17503Orientation.signs 37 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a9415031215093a853a891a851a891a4a941) = box17503_6_gram1342_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a9415031215093a853a891a851a891a4a941 box17503_6_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a941 box17503_6_gram1342_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a941903150312150 box17503_6_gram1342_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x20544293924342515041215043104210321093a8409884a59052 box17503_6_gram1342_run24_eq (box17503_6_gram1342_run32_eq))))

def box17503_6_gram1342 : Tree 11 := .close 37 0x20544293924342515041215043104210321093a8409884a5905254a1508143514051a94190315031215095a851a492a39183954354a1a251a9415031215093a853a891a851a891a4a941
private theorem box17503_6_gram1342_checked : box17503_6_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1340_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1342_run (by decide +kernel)

def box17503_6_gram1340 : Tree 11 := .split 22 0x321091a451a49183215093a854a15081a94191a451a454a14381a941a31051a884a591a451a454a1a941a031 8 10 (-31870477412520) box17503_6_gram1341 box17503_6_gram1342
private theorem box17503_6_gram1340_checked : box17503_6_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1339_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1340_run box17503_6_gram1340_left_eq box17503_6_gram1340_right_eq box17503_6_gram1341_checked box17503_6_gram1342_checked

private def box17503_6_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1339_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_6_gram1343_run0 : Option (Grid 11) := box17503_6_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1343_run0_eq : (box17503_6_gram1339_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_6_gram1343_run0 := by decide +kernel

private theorem box17503_6_gram1343_run : box17503_6_gram1339_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_6_gram1343_run0 :=
  box17503_6_gram1343_run0_eq

def box17503_6_gram1343 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_6_gram1343_checked : box17503_6_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1339_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1343_run (by decide +kernel)

def box17503_6_gram1339 : Tree 11 := .split 7 0x51a454a151a491a851a8a0818031 1 10 (184507073086180) box17503_6_gram1340 box17503_6_gram1343
private theorem box17503_6_gram1339_checked : box17503_6_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1325_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1339_run box17503_6_gram1339_left_eq box17503_6_gram1339_right_eq box17503_6_gram1340_checked box17503_6_gram1343_checked

def box17503_6_gram1325 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram1326 box17503_6_gram1339
private theorem box17503_6_gram1325_checked : box17503_6_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1324_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1325_run box17503_6_gram1325_left_eq box17503_6_gram1325_right_eq box17503_6_gram1326_checked box17503_6_gram1339_checked

private def box17503_6_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1324_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8))).map Grid.toRows)
private def box17503_6_gram1344_run0 : Option (Grid 11) := box17503_6_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1344_run0_eq : (box17503_6_gram1324_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8)) = box17503_6_gram1344_run0 := by decide +kernel

private theorem box17503_6_gram1344_run : box17503_6_gram1324_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8) = box17503_6_gram1344_run0 :=
  box17503_6_gram1344_run0_eq

private def box17503_6_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1344_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1344_left : Option (Grid 11) := box17503_6_gram1344_leftRows.map Grid.ofRows
private theorem box17503_6_gram1344_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1344_run0 0 0 1 8 (172583114980650) false = box17503_6_gram1344_left := by decide +kernel

private def box17503_6_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1344_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1344_right : Option (Grid 11) := box17503_6_gram1344_rightRows.map Grid.ofRows
private theorem box17503_6_gram1344_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1344_run0 0 0 1 8 (172583114980650) true = box17503_6_gram1344_right := by decide +kernel

private def box17503_6_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1344_left.bind (run row17503Orientation.signs 4 0x9183938143818031))).map Grid.toRows)
private def box17503_6_gram1345_run0 : Option (Grid 11) := box17503_6_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1345_run0_eq : (box17503_6_gram1344_left.bind (run row17503Orientation.signs 4 0x9183938143818031)) = box17503_6_gram1345_run0 := by decide +kernel

private theorem box17503_6_gram1345_run : box17503_6_gram1344_left.bind (run row17503Orientation.signs 4 0x9183938143818031) = box17503_6_gram1345_run0 :=
  box17503_6_gram1345_run0_eq

private def box17503_6_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1345_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1345_left : Option (Grid 11) := box17503_6_gram1345_leftRows.map Grid.ofRows
private theorem box17503_6_gram1345_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1345_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1345_left := by decide +kernel

private def box17503_6_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1345_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1345_right : Option (Grid 11) := box17503_6_gram1345_rightRows.map Grid.ofRows
private theorem box17503_6_gram1345_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1345_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1345_right := by decide +kernel

private def box17503_6_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1345_left.bind (run row17503Orientation.signs 8 0xa9419031a3109184918384a19381a081))).map Grid.toRows)
private def box17503_6_gram1346_run0 : Option (Grid 11) := box17503_6_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1346_run0_eq : (box17503_6_gram1345_left.bind (run row17503Orientation.signs 8 0xa9419031a3109184918384a19381a081)) = box17503_6_gram1346_run0 := by decide +kernel

private theorem box17503_6_gram1346_run : box17503_6_gram1345_left.bind (run row17503Orientation.signs 8 0xa9419031a3109184918384a19381a081) = box17503_6_gram1346_run0 :=
  box17503_6_gram1346_run0_eq

private def box17503_6_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1346_run0 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1346_left : Option (Grid 11) := box17503_6_gram1346_leftRows.map Grid.ofRows
private theorem box17503_6_gram1346_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1346_run0 0 0 8 10 (-6431044800243) false = box17503_6_gram1346_left := by decide +kernel

private def box17503_6_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1346_run0 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1346_right : Option (Grid 11) := box17503_6_gram1346_rightRows.map Grid.ofRows
private theorem box17503_6_gram1346_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1346_run0 0 0 8 10 (-6431044800243) true = box17503_6_gram1346_right := by decide +kernel

private def box17503_6_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1346_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a151a454a151a493a851a8a285))).map Grid.toRows)
private def box17503_6_gram1347_run0 : Option (Grid 11) := box17503_6_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1347_run0_eq : (box17503_6_gram1346_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a151a454a151a493a851a8a285)) = box17503_6_gram1347_run0 := by decide +kernel

private def box17503_6_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1347_run0.bind (run row17503Orientation.signs 5 0xa25151a454a151a454a1))).map Grid.toRows)
private def box17503_6_gram1347_run8 : Option (Grid 11) := box17503_6_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1347_run8_eq : (box17503_6_gram1347_run0.bind (run row17503Orientation.signs 5 0xa25151a454a151a454a1)) = box17503_6_gram1347_run8 := by decide +kernel

private theorem box17503_6_gram1347_run : box17503_6_gram1346_left.bind (run row17503Orientation.signs 13 0xa25151a454a151a454a151a454a151a454a151a493a851a8a285) = box17503_6_gram1347_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25151a454a151a454a151a454a151a454a151a493a851a8a285 box17503_6_gram1347_run0_eq (box17503_6_gram1347_run8_eq)

private def box17503_6_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1347_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1347_left : Option (Grid 11) := box17503_6_gram1347_leftRows.map Grid.ofRows
private theorem box17503_6_gram1347_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1347_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1347_left := by decide +kernel

private def box17503_6_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1347_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1347_right : Option (Grid 11) := box17503_6_gram1347_rightRows.map Grid.ofRows
private theorem box17503_6_gram1347_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1347_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1347_right := by decide +kernel

private def box17503_6_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1347_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954382a053a850a8a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1348_run0 : Option (Grid 11) := box17503_6_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1348_run0_eq : (box17503_6_gram1347_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954382a053a850a8a94384a140a1a3814381a08150818031)) = box17503_6_gram1348_run0 := by decide +kernel

private def box17503_6_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1348_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954382a053a850a8))).map Grid.toRows)
private def box17503_6_gram1348_run8 : Option (Grid 11) := box17503_6_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1348_run8_eq : (box17503_6_gram1348_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285954382a053a850a8)) = box17503_6_gram1348_run8 := by decide +kernel

private def box17503_6_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1348_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1348_run16 : Option (Grid 11) := box17503_6_gram1348_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1348_run16_eq : (box17503_6_gram1348_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1348_run16 := by decide +kernel

private theorem box17503_6_gram1348_run : box17503_6_gram1347_left.bind (run row17503Orientation.signs 17 0x8094905292a8a2859285954382a053a850a8a94384a140a1a3814381a08150818031) = box17503_6_gram1348_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a8a2859285954382a053a850a8a94384a140a1a3814381a08150818031 box17503_6_gram1348_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a8a2859285954382a053a850a8 box17503_6_gram1348_run8_eq (box17503_6_gram1348_run16_eq))

def box17503_6_gram1348 : Tree 11 := .close 17 0x8094905292a8a2859285954382a053a850a8a94384a140a1a3814381a08150818031
private theorem box17503_6_gram1348_checked : box17503_6_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1347_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1348_run (by decide +kernel)

private def box17503_6_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1347_right.bind (run row17503Orientation.signs 8 0xa8408410a098409890525081928551a4954354a14381408182a093a853a851a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram1349_run0 : Option (Grid 11) := box17503_6_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1349_run0_eq : (box17503_6_gram1347_right.bind (run row17503Orientation.signs 8 0xa8408410a098409890525081928551a4954354a14381408182a093a853a851a850a8a94384a1a3814381a0818031)) = box17503_6_gram1349_run0 := by decide +kernel

private def box17503_6_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1349_run0.bind (run row17503Orientation.signs 8 0xa8408410a098409890525081928551a4954354a14381408182a093a853a8))).map Grid.toRows)
private def box17503_6_gram1349_run8 : Option (Grid 11) := box17503_6_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1349_run8_eq : (box17503_6_gram1349_run0.bind (run row17503Orientation.signs 8 0xa8408410a098409890525081928551a4954354a14381408182a093a853a8)) = box17503_6_gram1349_run8 := by decide +kernel

private def box17503_6_gram1349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1349_run8.bind (run row17503Orientation.signs 7 0xa8408410a0984098905250819285))).map Grid.toRows)
private def box17503_6_gram1349_run16 : Option (Grid 11) := box17503_6_gram1349_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1349_run16_eq : (box17503_6_gram1349_run8.bind (run row17503Orientation.signs 7 0xa8408410a0984098905250819285)) = box17503_6_gram1349_run16 := by decide +kernel

private theorem box17503_6_gram1349_run : box17503_6_gram1347_right.bind (run row17503Orientation.signs 23 0xa8408410a098409890525081928551a4954354a14381408182a093a853a851a850a8a94384a1a3814381a0818031) = box17503_6_gram1349_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa8408410a098409890525081928551a4954354a14381408182a093a853a851a850a8a94384a1a3814381a0818031 box17503_6_gram1349_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa8408410a098409890525081928551a4954354a14381408182a093a853a8 box17503_6_gram1349_run8_eq (box17503_6_gram1349_run16_eq))

def box17503_6_gram1349 : Tree 11 := .close 23 0xa8408410a098409890525081928551a4954354a14381408182a093a853a851a850a8a94384a1a3814381a0818031
private theorem box17503_6_gram1349_checked : box17503_6_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1347_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1349_run (by decide +kernel)

def box17503_6_gram1347 : Tree 11 := .split 13 0xa25151a454a151a454a151a454a151a454a151a493a851a8a285 1 8 (160261277774816) box17503_6_gram1348 box17503_6_gram1349
private theorem box17503_6_gram1347_checked : box17503_6_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1346_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1347_run box17503_6_gram1347_left_eq box17503_6_gram1347_right_eq box17503_6_gram1348_checked box17503_6_gram1349_checked

private def box17503_6_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1346_right.bind (run row17503Orientation.signs 8 0xa251213051a4325454a14351425151a454a151a454a195a893a853a851a8a285))).map Grid.toRows)
private def box17503_6_gram1350_run0 : Option (Grid 11) := box17503_6_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1350_run0_eq : (box17503_6_gram1346_right.bind (run row17503Orientation.signs 8 0xa251213051a4325454a14351425151a454a151a454a195a893a853a851a8a285)) = box17503_6_gram1350_run0 := by decide +kernel

private def box17503_6_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1350_run0.bind (run row17503Orientation.signs 8 0xa251213051a4325454a14351425151a4))).map Grid.toRows)
private def box17503_6_gram1350_run8 : Option (Grid 11) := box17503_6_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1350_run8_eq : (box17503_6_gram1350_run0.bind (run row17503Orientation.signs 8 0xa251213051a4325454a14351425151a4)) = box17503_6_gram1350_run8 := by decide +kernel

private theorem box17503_6_gram1350_run : box17503_6_gram1346_right.bind (run row17503Orientation.signs 16 0xa251213051a4325454a14351425151a454a151a454a195a893a853a851a8a285) = box17503_6_gram1350_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251213051a4325454a14351425151a454a151a454a195a893a853a851a8a285 box17503_6_gram1350_run0_eq (box17503_6_gram1350_run8_eq)

private def box17503_6_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1350_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1350_left : Option (Grid 11) := box17503_6_gram1350_leftRows.map Grid.ofRows
private theorem box17503_6_gram1350_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1350_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1350_left := by decide +kernel

private def box17503_6_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1350_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1350_right : Option (Grid 11) := box17503_6_gram1350_rightRows.map Grid.ofRows
private theorem box17503_6_gram1350_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1350_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1350_right := by decide +kernel

private def box17503_6_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1350_left.bind (run row17503Orientation.signs 8 0x84104098905295814051923132a0215093a891a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1351_run0 : Option (Grid 11) := box17503_6_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1351_run0_eq : (box17503_6_gram1350_left.bind (run row17503Orientation.signs 8 0x84104098905295814051923132a0215093a891a850a8a94384a1a3814381a08150818031)) = box17503_6_gram1351_run0 := by decide +kernel

private def box17503_6_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1351_run0.bind (run row17503Orientation.signs 8 0x84104098905295814051923132a0215093a891a8))).map Grid.toRows)
private def box17503_6_gram1351_run8 : Option (Grid 11) := box17503_6_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1351_run8_eq : (box17503_6_gram1351_run0.bind (run row17503Orientation.signs 8 0x84104098905295814051923132a0215093a891a8)) = box17503_6_gram1351_run8 := by decide +kernel

private def box17503_6_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1351_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_6_gram1351_run16 : Option (Grid 11) := box17503_6_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1351_run16_eq : (box17503_6_gram1351_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_6_gram1351_run16 := by decide +kernel

private theorem box17503_6_gram1351_run : box17503_6_gram1350_left.bind (run row17503Orientation.signs 18 0x84104098905295814051923132a0215093a891a850a8a94384a1a3814381a08150818031) = box17503_6_gram1351_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84104098905295814051923132a0215093a891a850a8a94384a1a3814381a08150818031 box17503_6_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098905295814051923132a0215093a891a8 box17503_6_gram1351_run8_eq (box17503_6_gram1351_run16_eq))

def box17503_6_gram1351 : Tree 11 := .close 18 0x84104098905295814051923132a0215093a891a850a8a94384a1a3814381a08150818031
private theorem box17503_6_gram1351_checked : box17503_6_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1350_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1351_run (by decide +kernel)

private def box17503_6_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1350_right.bind (run row17503Orientation.signs 8 0x905292519231215091a890a850a8a9439543a38153814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1352_run0 : Option (Grid 11) := box17503_6_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1352_run0_eq : (box17503_6_gram1350_right.bind (run row17503Orientation.signs 8 0x905292519231215091a890a850a8a9439543a38153814381a08150818031)) = box17503_6_gram1352_run0 := by decide +kernel

private def box17503_6_gram1352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1352_run0.bind (run row17503Orientation.signs 7 0x905292519231215091a890a850a8))).map Grid.toRows)
private def box17503_6_gram1352_run8 : Option (Grid 11) := box17503_6_gram1352_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1352_run8_eq : (box17503_6_gram1352_run0.bind (run row17503Orientation.signs 7 0x905292519231215091a890a850a8)) = box17503_6_gram1352_run8 := by decide +kernel

private theorem box17503_6_gram1352_run : box17503_6_gram1350_right.bind (run row17503Orientation.signs 15 0x905292519231215091a890a850a8a9439543a38153814381a08150818031) = box17503_6_gram1352_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292519231215091a890a850a8a9439543a38153814381a08150818031 box17503_6_gram1352_run0_eq (box17503_6_gram1352_run8_eq)

def box17503_6_gram1352 : Tree 11 := .close 15 0x905292519231215091a890a850a8a9439543a38153814381a08150818031
private theorem box17503_6_gram1352_checked : box17503_6_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1350_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1352_run (by decide +kernel)

def box17503_6_gram1350 : Tree 11 := .split 16 0xa251213051a4325454a14351425151a454a151a454a195a893a853a851a8a285 1 8 (160261277774816) box17503_6_gram1351 box17503_6_gram1352
private theorem box17503_6_gram1350_checked : box17503_6_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1346_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1350_run box17503_6_gram1350_left_eq box17503_6_gram1350_right_eq box17503_6_gram1351_checked box17503_6_gram1352_checked

def box17503_6_gram1346 : Tree 11 := .split 8 0xa9419031a3109184918384a19381a081 8 10 (-6431044800243) box17503_6_gram1347 box17503_6_gram1350
private theorem box17503_6_gram1346_checked : box17503_6_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1345_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1346_run box17503_6_gram1346_left_eq box17503_6_gram1346_right_eq box17503_6_gram1347_checked box17503_6_gram1350_checked

private def box17503_6_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1345_right.bind (run row17503Orientation.signs 8 0x508151a454a151a454a151a454a151a454a1a94151a891a451a491839381a941a341a041))).map Grid.toRows)
private def box17503_6_gram1353_run0 : Option (Grid 11) := box17503_6_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1353_run0_eq : (box17503_6_gram1345_right.bind (run row17503Orientation.signs 8 0x508151a454a151a454a151a454a151a454a1a94151a891a451a491839381a941a341a041)) = box17503_6_gram1353_run0 := by decide +kernel

private def box17503_6_gram1353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1353_run0.bind (run row17503Orientation.signs 8 0x508151a454a151a454a151a454a151a454a1a941))).map Grid.toRows)
private def box17503_6_gram1353_run8 : Option (Grid 11) := box17503_6_gram1353_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1353_run8_eq : (box17503_6_gram1353_run0.bind (run row17503Orientation.signs 8 0x508151a454a151a454a151a454a151a454a1a941)) = box17503_6_gram1353_run8 := by decide +kernel

private def box17503_6_gram1353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1353_run8.bind (run row17503Orientation.signs 2 0x508151a4))).map Grid.toRows)
private def box17503_6_gram1353_run16 : Option (Grid 11) := box17503_6_gram1353_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1353_run16_eq : (box17503_6_gram1353_run8.bind (run row17503Orientation.signs 2 0x508151a4)) = box17503_6_gram1353_run16 := by decide +kernel

private theorem box17503_6_gram1353_run : box17503_6_gram1345_right.bind (run row17503Orientation.signs 18 0x508151a454a151a454a151a454a151a454a1a94151a891a451a491839381a941a341a041) = box17503_6_gram1353_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x508151a454a151a454a151a454a151a454a1a94151a891a451a491839381a941a341a041 box17503_6_gram1353_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x508151a454a151a454a151a454a151a454a1a941 box17503_6_gram1353_run8_eq (box17503_6_gram1353_run16_eq))

private def box17503_6_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1353_run16 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1353_left : Option (Grid 11) := box17503_6_gram1353_leftRows.map Grid.ofRows
private theorem box17503_6_gram1353_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1353_run16 0 0 8 10 (-6431044800243) false = box17503_6_gram1353_left := by decide +kernel

private def box17503_6_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1353_run16 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1353_right : Option (Grid 11) := box17503_6_gram1353_rightRows.map Grid.ofRows
private theorem box17503_6_gram1353_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1353_run16 0 0 8 10 (-6431044800243) true = box17503_6_gram1353_right := by decide +kernel

private def box17503_6_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1353_left.bind (run row17503Orientation.signs 8 0x5031214093a853a8a943425193a851a4a94354a1435151a454a140a1a31093a851a8a083))).map Grid.toRows)
private def box17503_6_gram1354_run0 : Option (Grid 11) := box17503_6_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1354_run0_eq : (box17503_6_gram1353_left.bind (run row17503Orientation.signs 8 0x5031214093a853a8a943425193a851a4a94354a1435151a454a140a1a31093a851a8a083)) = box17503_6_gram1354_run0 := by decide +kernel

private def box17503_6_gram1354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1354_run0.bind (run row17503Orientation.signs 8 0x5031214093a853a8a943425193a851a4a94354a1))).map Grid.toRows)
private def box17503_6_gram1354_run8 : Option (Grid 11) := box17503_6_gram1354_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1354_run8_eq : (box17503_6_gram1354_run0.bind (run row17503Orientation.signs 8 0x5031214093a853a8a943425193a851a4a94354a1)) = box17503_6_gram1354_run8 := by decide +kernel

private def box17503_6_gram1354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1354_run8.bind (run row17503Orientation.signs 2 0x50312140))).map Grid.toRows)
private def box17503_6_gram1354_run16 : Option (Grid 11) := box17503_6_gram1354_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1354_run16_eq : (box17503_6_gram1354_run8.bind (run row17503Orientation.signs 2 0x50312140)) = box17503_6_gram1354_run16 := by decide +kernel

private theorem box17503_6_gram1354_run : box17503_6_gram1353_left.bind (run row17503Orientation.signs 18 0x5031214093a853a8a943425193a851a4a94354a1435151a454a140a1a31093a851a8a083) = box17503_6_gram1354_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x5031214093a853a8a943425193a851a4a94354a1435151a454a140a1a31093a851a8a083 box17503_6_gram1354_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x5031214093a853a8a943425193a851a4a94354a1 box17503_6_gram1354_run8_eq (box17503_6_gram1354_run16_eq))

private def box17503_6_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1354_run16 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1354_left : Option (Grid 11) := box17503_6_gram1354_leftRows.map Grid.ofRows
private theorem box17503_6_gram1354_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1354_run16 0 0 1 8 (160261277774816) false = box17503_6_gram1354_left := by decide +kernel

private def box17503_6_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1354_run16 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1354_right : Option (Grid 11) := box17503_6_gram1354_rightRows.map Grid.ofRows
private theorem box17503_6_gram1354_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1354_run16 0 0 1 8 (160261277774816) true = box17503_6_gram1354_right := by decide +kernel

private def box17503_6_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1354_left.bind (run row17503Orientation.signs 8 0x312032a921a5a285a29382a093a8a943a3814381a081a2518031))).map Grid.toRows)
private def box17503_6_gram1355_run0 : Option (Grid 11) := box17503_6_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1355_run0_eq : (box17503_6_gram1354_left.bind (run row17503Orientation.signs 8 0x312032a921a5a285a29382a093a8a943a3814381a081a2518031)) = box17503_6_gram1355_run0 := by decide +kernel

private def box17503_6_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1355_run0.bind (run row17503Orientation.signs 5 0x312032a921a5a285a293))).map Grid.toRows)
private def box17503_6_gram1355_run8 : Option (Grid 11) := box17503_6_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1355_run8_eq : (box17503_6_gram1355_run0.bind (run row17503Orientation.signs 5 0x312032a921a5a285a293)) = box17503_6_gram1355_run8 := by decide +kernel

private theorem box17503_6_gram1355_run : box17503_6_gram1354_left.bind (run row17503Orientation.signs 13 0x312032a921a5a285a29382a093a8a943a3814381a081a2518031) = box17503_6_gram1355_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a5a285a29382a093a8a943a3814381a081a2518031 box17503_6_gram1355_run0_eq (box17503_6_gram1355_run8_eq)

def box17503_6_gram1355 : Tree 11 := .close 13 0x312032a921a5a285a29382a093a8a943a3814381a081a2518031
private theorem box17503_6_gram1355_checked : box17503_6_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1354_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1355_run (by decide +kernel)

private def box17503_6_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1354_right.bind (run row17503Orientation.signs 8 0xa932a2512150321093a851a821a5a293a943a3814381508180313210))).map Grid.toRows)
private def box17503_6_gram1356_run0 : Option (Grid 11) := box17503_6_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1356_run0_eq : (box17503_6_gram1354_right.bind (run row17503Orientation.signs 8 0xa932a2512150321093a851a821a5a293a943a3814381508180313210)) = box17503_6_gram1356_run0 := by decide +kernel

private def box17503_6_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1356_run0.bind (run row17503Orientation.signs 6 0xa932a2512150321093a851a8))).map Grid.toRows)
private def box17503_6_gram1356_run8 : Option (Grid 11) := box17503_6_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1356_run8_eq : (box17503_6_gram1356_run0.bind (run row17503Orientation.signs 6 0xa932a2512150321093a851a8)) = box17503_6_gram1356_run8 := by decide +kernel

private theorem box17503_6_gram1356_run : box17503_6_gram1354_right.bind (run row17503Orientation.signs 14 0xa932a2512150321093a851a821a5a293a943a3814381508180313210) = box17503_6_gram1356_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa932a2512150321093a851a821a5a293a943a3814381508180313210 box17503_6_gram1356_run0_eq (box17503_6_gram1356_run8_eq)

def box17503_6_gram1356 : Tree 11 := .close 14 0xa932a2512150321093a851a821a5a293a943a3814381508180313210
private theorem box17503_6_gram1356_checked : box17503_6_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1354_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1356_run (by decide +kernel)

def box17503_6_gram1354 : Tree 11 := .split 18 0x5031214093a853a8a943425193a851a4a94354a1435151a454a140a1a31093a851a8a083 1 8 (160261277774816) box17503_6_gram1355 box17503_6_gram1356
private theorem box17503_6_gram1354_checked : box17503_6_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1353_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1354_run box17503_6_gram1354_left_eq box17503_6_gram1354_right_eq box17503_6_gram1355_checked box17503_6_gram1356_checked

private def box17503_6_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1353_right.bind (run row17503Orientation.signs 8 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a083))).map Grid.toRows)
private def box17503_6_gram1357_run0 : Option (Grid 11) := box17503_6_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1357_run0_eq : (box17503_6_gram1353_right.bind (run row17503Orientation.signs 8 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a083)) = box17503_6_gram1357_run0 := by decide +kernel

private def box17503_6_gram1357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1357_run0.bind (run row17503Orientation.signs 8 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a051))).map Grid.toRows)
private def box17503_6_gram1357_run8 : Option (Grid 11) := box17503_6_gram1357_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1357_run8_eq : (box17503_6_gram1357_run0.bind (run row17503Orientation.signs 8 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a051)) = box17503_6_gram1357_run8 := by decide +kernel

private def box17503_6_gram1357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1357_run8.bind (run row17503Orientation.signs 8 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150))).map Grid.toRows)
private def box17503_6_gram1357_run16 : Option (Grid 11) := box17503_6_gram1357_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1357_run16_eq : (box17503_6_gram1357_run8.bind (run row17503Orientation.signs 8 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150)) = box17503_6_gram1357_run16 := by decide +kernel

private def box17503_6_gram1357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1357_run16.bind (run row17503Orientation.signs 7 0xa94393a2a932a2513251a3212130))).map Grid.toRows)
private def box17503_6_gram1357_run24 : Option (Grid 11) := box17503_6_gram1357_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1357_run24_eq : (box17503_6_gram1357_run16.bind (run row17503Orientation.signs 7 0xa94393a2a932a2513251a3212130)) = box17503_6_gram1357_run24 := by decide +kernel

private theorem box17503_6_gram1357_run : box17503_6_gram1353_right.bind (run row17503Orientation.signs 31 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a083) = box17503_6_gram1357_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a083 box17503_6_gram1357_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a051 box17503_6_gram1357_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150 box17503_6_gram1357_run16_eq (box17503_6_gram1357_run24_eq)))

def box17503_6_gram1357 : Tree 11 := .close 31 0xa94393a2a932a2513251a3212130329492a3a9434351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a083
private theorem box17503_6_gram1357_checked : box17503_6_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1353_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1357_run (by decide +kernel)

def box17503_6_gram1353 : Tree 11 := .split 18 0x508151a454a151a454a151a454a151a454a1a94151a891a451a491839381a941a341a041 8 10 (-6431044800243) box17503_6_gram1354 box17503_6_gram1357
private theorem box17503_6_gram1353_checked : box17503_6_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1345_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1353_run box17503_6_gram1353_left_eq box17503_6_gram1353_right_eq box17503_6_gram1354_checked box17503_6_gram1357_checked

def box17503_6_gram1345 : Tree 11 := .split 4 0x9183938143818031 1 10 (184507073086180) box17503_6_gram1346 box17503_6_gram1353
private theorem box17503_6_gram1345_checked : box17503_6_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1344_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1345_run box17503_6_gram1345_left_eq box17503_6_gram1345_right_eq box17503_6_gram1346_checked box17503_6_gram1353_checked

private def box17503_6_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1344_right.bind (run row17503Orientation.signs 8 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a451a4918354a19381a941a34151a89183))).map Grid.toRows)
private def box17503_6_gram1358_run0 : Option (Grid 11) := box17503_6_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1358_run0_eq : (box17503_6_gram1344_right.bind (run row17503Orientation.signs 8 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a451a4918354a19381a941a34151a89183)) = box17503_6_gram1358_run0 := by decide +kernel

private def box17503_6_gram1358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1358_run0.bind (run row17503Orientation.signs 8 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a4))).map Grid.toRows)
private def box17503_6_gram1358_run8 : Option (Grid 11) := box17503_6_gram1358_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1358_run8_eq : (box17503_6_gram1358_run0.bind (run row17503Orientation.signs 8 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a4)) = box17503_6_gram1358_run8 := by decide +kernel

private def box17503_6_gram1358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1358_run8.bind (run row17503Orientation.signs 8 0x93a891a451a49183a94193a891a4918354a1a941a34193a8))).map Grid.toRows)
private def box17503_6_gram1358_run16 : Option (Grid 11) := box17503_6_gram1358_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1358_run16_eq : (box17503_6_gram1358_run8.bind (run row17503Orientation.signs 8 0x93a891a451a49183a94193a891a4918354a1a941a34193a8)) = box17503_6_gram1358_run16 := by decide +kernel

private def box17503_6_gram1358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1358_run16.bind (run row17503Orientation.signs 4 0x93a891a451a49183))).map Grid.toRows)
private def box17503_6_gram1358_run24 : Option (Grid 11) := box17503_6_gram1358_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1358_run24_eq : (box17503_6_gram1358_run16.bind (run row17503Orientation.signs 4 0x93a891a451a49183)) = box17503_6_gram1358_run24 := by decide +kernel

private theorem box17503_6_gram1358_run : box17503_6_gram1344_right.bind (run row17503Orientation.signs 28 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a451a4918354a19381a941a34151a89183) = box17503_6_gram1358_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a451a4918354a19381a941a34151a89183 box17503_6_gram1358_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a4 box17503_6_gram1358_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a451a49183a94193a891a4918354a1a941a34193a8 box17503_6_gram1358_run16_eq (box17503_6_gram1358_run24_eq)))

private def box17503_6_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1358_run24 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1358_left : Option (Grid 11) := box17503_6_gram1358_leftRows.map Grid.ofRows
private theorem box17503_6_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1358_run24 0 0 1 10 (184507073086180) false = box17503_6_gram1358_left := by decide +kernel

private def box17503_6_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1358_run24 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1358_right : Option (Grid 11) := box17503_6_gram1358_rightRows.map Grid.ofRows
private theorem box17503_6_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1358_run24 0 0 1 10 (184507073086180) true = box17503_6_gram1358_right := by decide +kernel

private def box17503_6_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1358_left.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541503193a851a891a451a4918354a1a941))).map Grid.toRows)
private def box17503_6_gram1359_run0 : Option (Grid 11) := box17503_6_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1359_run0_eq : (box17503_6_gram1358_left.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541503193a851a891a451a4918354a1a941)) = box17503_6_gram1359_run0 := by decide +kernel

private def box17503_6_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1359_run0.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541))).map Grid.toRows)
private def box17503_6_gram1359_run8 : Option (Grid 11) := box17503_6_gram1359_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1359_run8_eq : (box17503_6_gram1359_run0.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541)) = box17503_6_gram1359_run8 := by decide +kernel

private def box17503_6_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1359_run8.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941))).map Grid.toRows)
private def box17503_6_gram1359_run16 : Option (Grid 11) := box17503_6_gram1359_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1359_run16_eq : (box17503_6_gram1359_run8.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941)) = box17503_6_gram1359_run16 := by decide +kernel

private def box17503_6_gram1359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1359_run16.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a5))).map Grid.toRows)
private def box17503_6_gram1359_run24 : Option (Grid 11) := box17503_6_gram1359_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1359_run24_eq : (box17503_6_gram1359_run16.bind (run row17503Orientation.signs 8 0x8094409390525081435140519031503193a892a851a884a5)) = box17503_6_gram1359_run24 := by decide +kernel

private def box17503_6_gram1359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1359_run24.bind (run row17503Orientation.signs 4 0x8094409390525081))).map Grid.toRows)
private def box17503_6_gram1359_run32 : Option (Grid 11) := box17503_6_gram1359_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1359_run32_eq : (box17503_6_gram1359_run24.bind (run row17503Orientation.signs 4 0x8094409390525081)) = box17503_6_gram1359_run32 := by decide +kernel

private theorem box17503_6_gram1359_run : box17503_6_gram1358_left.bind (run row17503Orientation.signs 36 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541503193a851a891a451a4918354a1a941) = box17503_6_gram1359_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541503193a851a891a451a4918354a1a941 box17503_6_gram1359_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541 box17503_6_gram1359_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941 box17503_6_gram1359_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390525081435140519031503193a892a851a884a5 box17503_6_gram1359_run24_eq (box17503_6_gram1359_run32_eq))))

def box17503_6_gram1359 : Tree 11 := .close 36 0x8094409390525081435140519031503193a892a851a884a582a5a18551a492a354a15381a251a941215091a451a4918354a15081a9419541503193a851a891a451a4918354a1a941
private theorem box17503_6_gram1359_checked : box17503_6_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1358_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1359_run (by decide +kernel)

private def box17503_6_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1358_right.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_6_gram1360_run0 : Option (Grid 11) := box17503_6_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1360_run0_eq : (box17503_6_gram1358_right.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_6_gram1360_run0 := by decide +kernel

private theorem box17503_6_gram1360_run : box17503_6_gram1358_right.bind (run row17503Orientation.signs 2 0x108551a4) = box17503_6_gram1360_run0 :=
  box17503_6_gram1360_run0_eq

def box17503_6_gram1360 : Tree 11 := .close 2 0x108551a4
private theorem box17503_6_gram1360_checked : box17503_6_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1358_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1360_run (by decide +kernel)

def box17503_6_gram1358 : Tree 11 := .split 28 0x93a891a451a49183a94193a891a4918354a1a941a34193a851a4918354a193814381a94184a591a451a4918354a19381a941a34151a89183 1 10 (184507073086180) box17503_6_gram1359 box17503_6_gram1360
private theorem box17503_6_gram1358_checked : box17503_6_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1344_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1358_run box17503_6_gram1358_left_eq box17503_6_gram1358_right_eq box17503_6_gram1359_checked box17503_6_gram1360_checked

def box17503_6_gram1344 : Tree 11 := .split 7 0x84a554a151a454a151a453a851a8 1 8 (172583114980650) box17503_6_gram1345 box17503_6_gram1358
private theorem box17503_6_gram1344_checked : box17503_6_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1324_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1344_run box17503_6_gram1344_left_eq box17503_6_gram1344_right_eq box17503_6_gram1345_checked box17503_6_gram1358_checked

def box17503_6_gram1324 : Tree 11 := .split 1 0xa041 8 10 (-19150761106381) box17503_6_gram1325 box17503_6_gram1344
theorem box17503_6_gram1324_checked : box17503_6_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1264_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1324_run box17503_6_gram1324_left_eq box17503_6_gram1324_right_eq box17503_6_gram1325_checked box17503_6_gram1344_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
