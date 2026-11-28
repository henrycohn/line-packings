module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1487_run : box17503_9_gram1486_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1486_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1486_left

private def box17503_9_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1486_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1487_left : Option (Grid 11) := box17503_9_gram1487_leftRows.map Grid.ofRows
private theorem box17503_9_gram1487_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1486_left 0 0 1 8 (125347651575098) false = box17503_9_gram1487_left := by decide +kernel

private def box17503_9_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1486_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1487_right : Option (Grid 11) := box17503_9_gram1487_rightRows.map Grid.ofRows
private theorem box17503_9_gram1487_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1486_left 0 0 1 8 (125347651575098) true = box17503_9_gram1487_right := by decide +kernel

private def box17503_9_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1487_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram1488_run0 : Option (Grid 11) := box17503_9_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1488_run0_eq : (box17503_9_gram1487_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1488_run0 := by decide +kernel

private theorem box17503_9_gram1488_run : box17503_9_gram1487_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1488_run0 :=
  box17503_9_gram1488_run0_eq

private def box17503_9_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1488_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1488_left : Option (Grid 11) := box17503_9_gram1488_leftRows.map Grid.ofRows
private theorem box17503_9_gram1488_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1488_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1488_left := by decide +kernel

private def box17503_9_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1488_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1488_right : Option (Grid 11) := box17503_9_gram1488_rightRows.map Grid.ofRows
private theorem box17503_9_gram1488_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1488_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1488_right := by decide +kernel

private def box17503_9_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1488_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081))).map Grid.toRows)
private def box17503_9_gram1489_run0 : Option (Grid 11) := box17503_9_gram1489_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1489_run0_eq : (box17503_9_gram1488_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081)) = box17503_9_gram1489_run0 := by decide +kernel

private theorem box17503_9_gram1489_run : box17503_9_gram1488_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081) = box17503_9_gram1489_run0 :=
  box17503_9_gram1489_run0_eq

private def box17503_9_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1489_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1489_left : Option (Grid 11) := box17503_9_gram1489_leftRows.map Grid.ofRows
private theorem box17503_9_gram1489_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1489_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1489_left := by decide +kernel

private def box17503_9_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1489_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1489_right : Option (Grid 11) := box17503_9_gram1489_rightRows.map Grid.ofRows
private theorem box17503_9_gram1489_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1489_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1489_right := by decide +kernel

private def box17503_9_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1489_left.bind (run row17503Orientation.signs 8 0x91a4605253a891a850a884a1a981a381))).map Grid.toRows)
private def box17503_9_gram1490_run0 : Option (Grid 11) := box17503_9_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1490_run0_eq : (box17503_9_gram1489_left.bind (run row17503Orientation.signs 8 0x91a4605253a891a850a884a1a981a381)) = box17503_9_gram1490_run0 := by decide +kernel

private theorem box17503_9_gram1490_run : box17503_9_gram1489_left.bind (run row17503Orientation.signs 8 0x91a4605253a891a850a884a1a981a381) = box17503_9_gram1490_run0 :=
  box17503_9_gram1490_run0_eq

private def box17503_9_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1490_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1490_left : Option (Grid 11) := box17503_9_gram1490_leftRows.map Grid.ofRows
private theorem box17503_9_gram1490_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1490_run0 0 0 1 8 (113152862739230) false = box17503_9_gram1490_left := by decide +kernel

private def box17503_9_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1490_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1490_right : Option (Grid 11) := box17503_9_gram1490_rightRows.map Grid.ofRows
private theorem box17503_9_gram1490_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1490_run0 0 0 1 8 (113152862739230) true = box17503_9_gram1490_right := by decide +kernel

private def box17503_9_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1490_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a791a487a184a1a981a381a08140818031))).map Grid.toRows)
private def box17503_9_gram1491_run0 : Option (Grid 11) := box17503_9_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1491_run0_eq : (box17503_9_gram1490_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a791a487a184a1a981a381a08140818031)) = box17503_9_gram1491_run0 := by decide +kernel

private def box17503_9_gram1491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1491_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a7))).map Grid.toRows)
private def box17503_9_gram1491_run8 : Option (Grid 11) := box17503_9_gram1491_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1491_run8_eq : (box17503_9_gram1491_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a7)) = box17503_9_gram1491_run8 := by decide +kernel

private def box17503_9_gram1491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1491_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943954354a1938143814081))).map Grid.toRows)
private def box17503_9_gram1491_run16 : Option (Grid 11) := box17503_9_gram1491_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1491_run16_eq : (box17503_9_gram1491_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943954354a1938143814081)) = box17503_9_gram1491_run16 := by decide +kernel

private def box17503_9_gram1491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1491_run16.bind (run row17503Orientation.signs 6 0x54323240432032a94296a285))).map Grid.toRows)
private def box17503_9_gram1491_run24 : Option (Grid 11) := box17503_9_gram1491_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1491_run24_eq : (box17503_9_gram1491_run16.bind (run row17503Orientation.signs 6 0x54323240432032a94296a285)) = box17503_9_gram1491_run24 := by decide +kernel

private theorem box17503_9_gram1491_run : box17503_9_gram1490_left.bind (run row17503Orientation.signs 30 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a791a487a184a1a981a381a08140818031) = box17503_9_gram1491_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a791a487a184a1a981a381a08140818031 box17503_9_gram1491_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a7 box17503_9_gram1491_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x54323240432032a94296a285928554a3a943954354a1938143814081 box17503_9_gram1491_run16_eq (box17503_9_gram1491_run24_eq)))

def box17503_9_gram1491 : Tree 11 := .close 30 0x54323240432032a94296a285928554a3a943954354a193814381408182a042a06480a25093a851a850a886a791a487a184a1a981a381a08140818031
private theorem box17503_9_gram1491_checked : box17503_9_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1490_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1491_run (by decide +kernel)

private def box17503_9_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1490_right.bind (run row17503Orientation.signs 8 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_9_gram1492_run0 : Option (Grid 11) := box17503_9_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1492_run0_eq : (box17503_9_gram1490_right.bind (run row17503Orientation.signs 8 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a94387a184a1a38193814381a08140818031)) = box17503_9_gram1492_run0 := by decide +kernel

private def box17503_9_gram1492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1492_run0.bind (run row17503Orientation.signs 8 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a943))).map Grid.toRows)
private def box17503_9_gram1492_run8 : Option (Grid 11) := box17503_9_gram1492_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1492_run8_eq : (box17503_9_gram1492_run0.bind (run row17503Orientation.signs 8 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a943)) = box17503_9_gram1492_run8 := by decide +kernel

private def box17503_9_gram1492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1492_run8.bind (run row17503Orientation.signs 8 0x50424296928554a343814081425182a06480a250))).map Grid.toRows)
private def box17503_9_gram1492_run16 : Option (Grid 11) := box17503_9_gram1492_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1492_run16_eq : (box17503_9_gram1492_run8.bind (run row17503Orientation.signs 8 0x50424296928554a343814081425182a06480a250)) = box17503_9_gram1492_run16 := by decide +kernel

private def box17503_9_gram1492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1492_run16.bind (run row17503Orientation.signs 2 0x50424296))).map Grid.toRows)
private def box17503_9_gram1492_run24 : Option (Grid 11) := box17503_9_gram1492_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1492_run24_eq : (box17503_9_gram1492_run16.bind (run row17503Orientation.signs 2 0x50424296)) = box17503_9_gram1492_run24 := by decide +kernel

private theorem box17503_9_gram1492_run : box17503_9_gram1490_right.bind (run row17503Orientation.signs 26 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a94387a184a1a38193814381a08140818031) = box17503_9_gram1492_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a94387a184a1a38193814381a08140818031 box17503_9_gram1492_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a943 box17503_9_gram1492_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x50424296928554a343814081425182a06480a250 box17503_9_gram1492_run16_eq (box17503_9_gram1492_run24_eq)))

def box17503_9_gram1492 : Tree 11 := .close 26 0x50424296928554a343814081425182a06480a25095a853a850a8519886a795a354a3a94387a184a1a38193814381a08140818031
private theorem box17503_9_gram1492_checked : box17503_9_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1490_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1492_run (by decide +kernel)

def box17503_9_gram1490 : Tree 11 := .split 8 0x91a4605253a891a850a884a1a981a381 1 8 (113152862739230) box17503_9_gram1491 box17503_9_gram1492
private theorem box17503_9_gram1490_checked : box17503_9_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1489_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1490_run box17503_9_gram1490_left_eq box17503_9_gram1490_right_eq box17503_9_gram1491_checked box17503_9_gram1492_checked

private def box17503_9_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1489_right.bind (run row17503Orientation.signs 8 0xa28582a0a25151a891a484a1a981a081))).map Grid.toRows)
private def box17503_9_gram1493_run0 : Option (Grid 11) := box17503_9_gram1493_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1493_run0_eq : (box17503_9_gram1489_right.bind (run row17503Orientation.signs 8 0xa28582a0a25151a891a484a1a981a081)) = box17503_9_gram1493_run0 := by decide +kernel

private theorem box17503_9_gram1493_run : box17503_9_gram1489_right.bind (run row17503Orientation.signs 8 0xa28582a0a25151a891a484a1a981a081) = box17503_9_gram1493_run0 :=
  box17503_9_gram1493_run0_eq

private def box17503_9_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1493_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram1493_left : Option (Grid 11) := box17503_9_gram1493_leftRows.map Grid.ofRows
private theorem box17503_9_gram1493_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1493_run0 0 0 1 8 (113152862739230) false = box17503_9_gram1493_left := by decide +kernel

private def box17503_9_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1493_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram1493_right : Option (Grid 11) := box17503_9_gram1493_rightRows.map Grid.ofRows
private theorem box17503_9_gram1493_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1493_run0 0 0 1 8 (113152862739230) true = box17503_9_gram1493_right := by decide +kernel

private def box17503_9_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1493_left.bind (run row17503Orientation.signs 8 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084908384a1a981a3819381a08140818031))).map Grid.toRows)
private def box17503_9_gram1494_run0 : Option (Grid 11) := box17503_9_gram1494_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1494_run0_eq : (box17503_9_gram1493_left.bind (run row17503Orientation.signs 8 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084908384a1a981a3819381a08140818031)) = box17503_9_gram1494_run0 := by decide +kernel

private def box17503_9_gram1494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1494_run0.bind (run row17503Orientation.signs 8 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084))).map Grid.toRows)
private def box17503_9_gram1494_run8 : Option (Grid 11) := box17503_9_gram1494_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1494_run8_eq : (box17503_9_gram1494_run0.bind (run row17503Orientation.signs 8 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084)) = box17503_9_gram1494_run8 := by decide +kernel

private def box17503_9_gram1494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1494_run8.bind (run row17503Orientation.signs 8 0x90a29052a92092a8a2859285a94395439062605254a1))).map Grid.toRows)
private def box17503_9_gram1494_run16 : Option (Grid 11) := box17503_9_gram1494_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1494_run16_eq : (box17503_9_gram1494_run8.bind (run row17503Orientation.signs 8 0x90a29052a92092a8a2859285a94395439062605254a1)) = box17503_9_gram1494_run16 := by decide +kernel

private def box17503_9_gram1494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1494_run16.bind (run row17503Orientation.signs 3 0x90a29052a920))).map Grid.toRows)
private def box17503_9_gram1494_run24 : Option (Grid 11) := box17503_9_gram1494_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1494_run24_eq : (box17503_9_gram1494_run16.bind (run row17503Orientation.signs 3 0x90a29052a920)) = box17503_9_gram1494_run24 := by decide +kernel

private theorem box17503_9_gram1494_run : box17503_9_gram1493_left.bind (run row17503Orientation.signs 27 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084908384a1a981a3819381a08140818031) = box17503_9_gram1494_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084908384a1a981a3819381a08140818031 box17503_9_gram1494_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084 box17503_9_gram1494_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90a29052a92092a8a2859285a94395439062605254a1 box17503_9_gram1494_run16_eq (box17503_9_gram1494_run24_eq)))

def box17503_9_gram1494 : Tree 11 := .close 27 0x90a29052a92092a8a2859285a94395439062605254a193814381908182a053a850a891849084908384a1a981a3819381a08140818031
private theorem box17503_9_gram1494_checked : box17503_9_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1493_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1494_run (by decide +kernel)

private def box17503_9_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1493_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a891a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1495_run0 : Option (Grid 11) := box17503_9_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1495_run0_eq : (box17503_9_gram1493_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a891a850a891a484a1a981a381a0818031)) = box17503_9_gram1495_run0 := by decide +kernel

private def box17503_9_gram1495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1495_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_9_gram1495_run8 : Option (Grid 11) := box17503_9_gram1495_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1495_run8_eq : (box17503_9_gram1495_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a8)) = box17503_9_gram1495_run8 := by decide +kernel

private def box17503_9_gram1495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1495_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a995a893a8a28591a4))).map Grid.toRows)
private def box17503_9_gram1495_run16 : Option (Grid 11) := box17503_9_gram1495_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1495_run16_eq : (box17503_9_gram1495_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a995a893a8a28591a4)) = box17503_9_gram1495_run16 := by decide +kernel

private def box17503_9_gram1495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1495_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_9_gram1495_run24 : Option (Grid 11) := box17503_9_gram1495_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1495_run24_eq : (box17503_9_gram1495_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_9_gram1495_run24 := by decide +kernel

private theorem box17503_9_gram1495_run : box17503_9_gram1493_right.bind (run row17503Orientation.signs 26 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a891a850a891a484a1a981a381a0818031) = box17503_9_gram1495_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a891a850a891a484a1a981a381a0818031 box17503_9_gram1495_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a8 box17503_9_gram1495_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1213032a995a893a8a28591a4 box17503_9_gram1495_run16_eq (box17503_9_gram1495_run24_eq)))

def box17503_9_gram1495 : Tree 11 := .close 26 0x809490a2905292a1213032a995a893a8a28591a4a943954354a193814381408182a053a891a850a891a484a1a981a381a0818031
private theorem box17503_9_gram1495_checked : box17503_9_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1493_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1495_run (by decide +kernel)

def box17503_9_gram1493 : Tree 11 := .split 8 0xa28582a0a25151a891a484a1a981a081 1 8 (113152862739230) box17503_9_gram1494 box17503_9_gram1495
private theorem box17503_9_gram1493_checked : box17503_9_gram1493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1489_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1493_run box17503_9_gram1493_left_eq box17503_9_gram1493_right_eq box17503_9_gram1494_checked box17503_9_gram1495_checked

def box17503_9_gram1489 : Tree 11 := .split 4 0x51a454a151a4a081 8 10 (-85348871611687) box17503_9_gram1490 box17503_9_gram1493
private theorem box17503_9_gram1489_checked : box17503_9_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1488_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1489_run box17503_9_gram1489_left_eq box17503_9_gram1489_right_eq box17503_9_gram1490_checked box17503_9_gram1493_checked

private def box17503_9_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1488_right.bind (run row17503Orientation.signs 8 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4718387a184a140a1a981a371a041a031))).map Grid.toRows)
private def box17503_9_gram1496_run0 : Option (Grid 11) := box17503_9_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1496_run0_eq : (box17503_9_gram1488_right.bind (run row17503Orientation.signs 8 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4718387a184a140a1a981a371a041a031)) = box17503_9_gram1496_run0 := by decide +kernel

private def box17503_9_gram1496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1496_run0.bind (run row17503Orientation.signs 8 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4))).map Grid.toRows)
private def box17503_9_gram1496_run8 : Option (Grid 11) := box17503_9_gram1496_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1496_run8_eq : (box17503_9_gram1496_run0.bind (run row17503Orientation.signs 8 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4)) = box17503_9_gram1496_run8 := by decide +kernel

private def box17503_9_gram1496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1496_run8.bind (run row17503Orientation.signs 6 0x91a451a490a454a354a1a981))).map Grid.toRows)
private def box17503_9_gram1496_run16 : Option (Grid 11) := box17503_9_gram1496_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1496_run16_eq : (box17503_9_gram1496_run8.bind (run row17503Orientation.signs 6 0x91a451a490a454a354a1a981)) = box17503_9_gram1496_run16 := by decide +kernel

private theorem box17503_9_gram1496_run : box17503_9_gram1488_right.bind (run row17503Orientation.signs 22 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4718387a184a140a1a981a371a041a031) = box17503_9_gram1496_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4718387a184a140a1a981a371a041a031 box17503_9_gram1496_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4 box17503_9_gram1496_run8_eq (box17503_9_gram1496_run16_eq))

private def box17503_9_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1496_run16 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1496_left : Option (Grid 11) := box17503_9_gram1496_leftRows.map Grid.ofRows
private theorem box17503_9_gram1496_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1496_run16 0 0 8 10 (-85348871611687) false = box17503_9_gram1496_left := by decide +kernel

private def box17503_9_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1496_run16 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1496_right : Option (Grid 11) := box17503_9_gram1496_rightRows.map Grid.ofRows
private theorem box17503_9_gram1496_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1496_run16 0 0 8 10 (-85348871611687) true = box17503_9_gram1496_right := by decide +kernel

private def box17503_9_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1496_left.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_9_gram1497_run0 : Option (Grid 11) := box17503_9_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1497_run0_eq : (box17503_9_gram1496_left.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a886a791a4718387a184a140a1a981a081)) = box17503_9_gram1497_run0 := by decide +kernel

private def box17503_9_gram1497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1497_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a8))).map Grid.toRows)
private def box17503_9_gram1497_run8 : Option (Grid 11) := box17503_9_gram1497_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1497_run8_eq : (box17503_9_gram1497_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a8)) = box17503_9_gram1497_run8 := by decide +kernel

private def box17503_9_gram1497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1497_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381))).map Grid.toRows)
private def box17503_9_gram1497_run16 : Option (Grid 11) := box17503_9_gram1497_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1497_run16_eq : (box17503_9_gram1497_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381)) = box17503_9_gram1497_run16 := by decide +kernel

private def box17503_9_gram1497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1497_run16.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520))).map Grid.toRows)
private def box17503_9_gram1497_run24 : Option (Grid 11) := box17503_9_gram1497_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1497_run24_eq : (box17503_9_gram1497_run16.bind (run row17503Orientation.signs 8 0x2096609492a3a25390626052908192716520)) = box17503_9_gram1497_run24 := by decide +kernel

private def box17503_9_gram1497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1497_run24.bind (run row17503Orientation.signs 1 0x2096))).map Grid.toRows)
private def box17503_9_gram1497_run32 : Option (Grid 11) := box17503_9_gram1497_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1497_run32_eq : (box17503_9_gram1497_run24.bind (run row17503Orientation.signs 1 0x2096)) = box17503_9_gram1497_run32 := by decide +kernel

private theorem box17503_9_gram1497_run : box17503_9_gram1496_left.bind (run row17503Orientation.signs 33 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a886a791a4718387a184a140a1a981a081) = box17503_9_gram1497_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a886a791a4718387a184a140a1a981a081 box17503_9_gram1497_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a8 box17503_9_gram1497_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381 box17503_9_gram1497_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x2096609492a3a25390626052908192716520 box17503_9_gram1497_run24_eq (box17503_9_gram1497_run32_eq))))

def box17503_9_gram1497 : Tree 11 := .close 33 0x2096609492a3a25390626052908192716520321053a891a46084a943978193814381a37184a06480a250215091a851a850a886a791a4718387a184a140a1a981a081
private theorem box17503_9_gram1497_checked : box17503_9_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1496_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1497_run (by decide +kernel)

private def box17503_9_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1496_right.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a9436052938182a0215053a891a851a850a8a28582a0))).map Grid.toRows)
private def box17503_9_gram1498_run0 : Option (Grid 11) := box17503_9_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1498_run0_eq : (box17503_9_gram1496_right.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a9436052938182a0215053a891a851a850a8a28582a0)) = box17503_9_gram1498_run0 := by decide +kernel

private def box17503_9_gram1498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1498_run0.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a94360529381))).map Grid.toRows)
private def box17503_9_gram1498_run8 : Option (Grid 11) := box17503_9_gram1498_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1498_run8_eq : (box17503_9_gram1498_run0.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a94360529381)) = box17503_9_gram1498_run8 := by decide +kernel

private def box17503_9_gram1498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1498_run8.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a0))).map Grid.toRows)
private def box17503_9_gram1498_run16 : Option (Grid 11) := box17503_9_gram1498_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1498_run16_eq : (box17503_9_gram1498_run8.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a0)) = box17503_9_gram1498_run16 := by decide +kernel

private def box17503_9_gram1498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1498_run16.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3))).map Grid.toRows)
private def box17503_9_gram1498_run24 : Option (Grid 11) := box17503_9_gram1498_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1498_run24_eq : (box17503_9_gram1498_run16.bind (run row17503Orientation.signs 8 0xa42121a0a2404296a285a08521a492a382a342a3)) = box17503_9_gram1498_run24 := by decide +kernel

private def box17503_9_gram1498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1498_run24.bind (run row17503Orientation.signs 2 0xa42121a0))).map Grid.toRows)
private def box17503_9_gram1498_run32 : Option (Grid 11) := box17503_9_gram1498_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1498_run32_eq : (box17503_9_gram1498_run24.bind (run row17503Orientation.signs 2 0xa42121a0)) = box17503_9_gram1498_run32 := by decide +kernel

private theorem box17503_9_gram1498_run : box17503_9_gram1496_right.bind (run row17503Orientation.signs 34 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a9436052938182a0215053a891a851a850a8a28582a0) = box17503_9_gram1498_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a9436052938182a0215053a891a851a850a8a28582a0 box17503_9_gram1498_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a94360529381 box17503_9_gram1498_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a0 box17503_9_gram1498_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa42121a0a2404296a285a08521a492a382a342a3 box17503_9_gram1498_run24_eq (box17503_9_gram1498_run32_eq))))

def box17503_9_gram1498 : Tree 11 := .close 34 0xa42121a0a2404296a285a08521a492a382a342a3a25350423240429692a3a943938142a064803210a28591a454a3a9436052938182a0215053a891a851a850a8a28582a0
private theorem box17503_9_gram1498_checked : box17503_9_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1496_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1498_run (by decide +kernel)

def box17503_9_gram1496 : Tree 11 := .split 22 0x91a451a490a454a354a1a9814381a371a27153a886a791a451a450a4718387a184a140a1a981a371a041a031 8 10 (-85348871611687) box17503_9_gram1497 box17503_9_gram1498
private theorem box17503_9_gram1496_checked : box17503_9_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1488_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1496_run box17503_9_gram1496_left_eq box17503_9_gram1496_right_eq box17503_9_gram1497_checked box17503_9_gram1498_checked

def box17503_9_gram1488 : Tree 11 := .split 1 0x8031 1 10 (185942216481569) box17503_9_gram1489 box17503_9_gram1496
private theorem box17503_9_gram1488_checked : box17503_9_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1487_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1488_run box17503_9_gram1488_left_eq box17503_9_gram1488_right_eq box17503_9_gram1489_checked box17503_9_gram1496_checked

private def box17503_9_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1487_right.bind (run row17503Orientation.signs 8 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a4718387a184a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1499_run0 : Option (Grid 11) := box17503_9_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1499_run0_eq : (box17503_9_gram1487_right.bind (run row17503Orientation.signs 8 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a4718387a184a140a1a981a3819381a0818031)) = box17503_9_gram1499_run0 := by decide +kernel

private def box17503_9_gram1499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1499_run0.bind (run row17503Orientation.signs 8 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a47183))).map Grid.toRows)
private def box17503_9_gram1499_run8 : Option (Grid 11) := box17503_9_gram1499_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1499_run8_eq : (box17503_9_gram1499_run0.bind (run row17503Orientation.signs 8 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a47183)) = box17503_9_gram1499_run8 := by decide +kernel

private def box17503_9_gram1499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1499_run8.bind (run row17503Orientation.signs 8 0x503153a8519891a451a450a495a354a3a94354a193814381a371))).map Grid.toRows)
private def box17503_9_gram1499_run16 : Option (Grid 11) := box17503_9_gram1499_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1499_run16_eq : (box17503_9_gram1499_run8.bind (run row17503Orientation.signs 8 0x503153a8519891a451a450a495a354a3a94354a193814381a371)) = box17503_9_gram1499_run16 := by decide +kernel

private def box17503_9_gram1499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1499_run16.bind (run row17503Orientation.signs 5 0x503153a8519891a451a4))).map Grid.toRows)
private def box17503_9_gram1499_run24 : Option (Grid 11) := box17503_9_gram1499_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1499_run24_eq : (box17503_9_gram1499_run16.bind (run row17503Orientation.signs 5 0x503153a8519891a451a4)) = box17503_9_gram1499_run24 := by decide +kernel

private theorem box17503_9_gram1499_run : box17503_9_gram1487_right.bind (run row17503Orientation.signs 29 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a4718387a184a140a1a981a3819381a0818031) = box17503_9_gram1499_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a4718387a184a140a1a981a3819381a0818031 box17503_9_gram1499_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a47183 box17503_9_gram1499_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x503153a8519891a451a450a495a354a3a94354a193814381a371 box17503_9_gram1499_run16_eq (box17503_9_gram1499_run24_eq)))

private def box17503_9_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1499_run24 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1499_left : Option (Grid 11) := box17503_9_gram1499_leftRows.map Grid.ofRows
private theorem box17503_9_gram1499_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1499_run24 0 0 1 10 (185942216481569) false = box17503_9_gram1499_left := by decide +kernel

private def box17503_9_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1499_run24 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1499_right : Option (Grid 11) := box17503_9_gram1499_rightRows.map Grid.ofRows
private theorem box17503_9_gram1499_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1499_run24 0 0 1 10 (185942216481569) true = box17503_9_gram1499_right := by decide +kernel

private def box17503_9_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1499_left.bind (run row17503Orientation.signs 8 0x91a495a384a3a94360529381438150a884a140a1a031))).map Grid.toRows)
private def box17503_9_gram1500_run0 : Option (Grid 11) := box17503_9_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1500_run0_eq : (box17503_9_gram1499_left.bind (run row17503Orientation.signs 8 0x91a495a384a3a94360529381438150a884a140a1a031)) = box17503_9_gram1500_run0 := by decide +kernel

private def box17503_9_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1500_run0.bind (run row17503Orientation.signs 3 0x91a495a384a3))).map Grid.toRows)
private def box17503_9_gram1500_run8 : Option (Grid 11) := box17503_9_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1500_run8_eq : (box17503_9_gram1500_run0.bind (run row17503Orientation.signs 3 0x91a495a384a3)) = box17503_9_gram1500_run8 := by decide +kernel

private theorem box17503_9_gram1500_run : box17503_9_gram1499_left.bind (run row17503Orientation.signs 11 0x91a495a384a3a94360529381438150a884a140a1a031) = box17503_9_gram1500_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a495a384a3a94360529381438150a884a140a1a031 box17503_9_gram1500_run0_eq (box17503_9_gram1500_run8_eq)

private def box17503_9_gram1500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1500_run8 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1500_left : Option (Grid 11) := box17503_9_gram1500_leftRows.map Grid.ofRows
private theorem box17503_9_gram1500_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1500_run8 0 0 8 10 (-85348871611687) false = box17503_9_gram1500_left := by decide +kernel

private def box17503_9_gram1500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1500_run8 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1500_right : Option (Grid 11) := box17503_9_gram1500_rightRows.map Grid.ofRows
private theorem box17503_9_gram1500_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1500_run8 0 0 8 10 (-85348871611687) true = box17503_9_gram1500_right := by decide +kernel

private def box17503_9_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1500_left.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a3718387a184a140a18491a98193814381a081))).map Grid.toRows)
private def box17503_9_gram1501_run0 : Option (Grid 11) := box17503_9_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1501_run0_eq : (box17503_9_gram1500_left.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a3718387a184a140a18491a98193814381a081)) = box17503_9_gram1501_run0 := by decide +kernel

private def box17503_9_gram1501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1501_run0.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a37183))).map Grid.toRows)
private def box17503_9_gram1501_run8 : Option (Grid 11) := box17503_9_gram1501_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1501_run8_eq : (box17503_9_gram1501_run0.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a37183)) = box17503_9_gram1501_run8 := by decide +kernel

private def box17503_9_gram1501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1501_run8.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a8))).map Grid.toRows)
private def box17503_9_gram1501_run16 : Option (Grid 11) := box17503_9_gram1501_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1501_run16_eq : (box17503_9_gram1501_run8.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a8)) = box17503_9_gram1501_run16 := by decide +kernel

private def box17503_9_gram1501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1501_run16.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381))).map Grid.toRows)
private def box17503_9_gram1501_run24 : Option (Grid 11) := box17503_9_gram1501_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1501_run24_eq : (box17503_9_gram1501_run16.bind (run row17503Orientation.signs 8 0x405340525042438153a8429654a384914381)) = box17503_9_gram1501_run24 := by decide +kernel

private def box17503_9_gram1501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1501_run24.bind (run row17503Orientation.signs 1 0x4053))).map Grid.toRows)
private def box17503_9_gram1501_run32 : Option (Grid 11) := box17503_9_gram1501_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1501_run32_eq : (box17503_9_gram1501_run24.bind (run row17503Orientation.signs 1 0x4053)) = box17503_9_gram1501_run32 := by decide +kernel

private theorem box17503_9_gram1501_run : box17503_9_gram1500_left.bind (run row17503Orientation.signs 33 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a3718387a184a140a18491a98193814381a081) = box17503_9_gram1501_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a3718387a184a140a18491a98193814381a081 box17503_9_gram1501_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a37183 box17503_9_gram1501_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a8 box17503_9_gram1501_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x405340525042438153a8429654a384914381 box17503_9_gram1501_run24_eq (box17503_9_gram1501_run32_eq))))

def box17503_9_gram1501 : Tree 11 := .close 33 0x405340525042438153a8429654a384914381a3719271425192316480215097a853a891a851a850a886a791a451a454a3718387a184a140a18491a98193814381a081
private theorem box17503_9_gram1501_checked : box17503_9_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1500_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1501_run (by decide +kernel)

private def box17503_9_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1500_right.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a9436052438153a891a851a850a886a784a3))).map Grid.toRows)
private def box17503_9_gram1502_run0 : Option (Grid 11) := box17503_9_gram1502_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1502_run0_eq : (box17503_9_gram1500_right.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a9436052438153a891a851a850a886a784a3)) = box17503_9_gram1502_run0 := by decide +kernel

private def box17503_9_gram1502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1502_run0.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a943))).map Grid.toRows)
private def box17503_9_gram1502_run8 : Option (Grid 11) := box17503_9_gram1502_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1502_run8_eq : (box17503_9_gram1502_run0.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a943)) = box17503_9_gram1502_run8 := by decide +kernel

private def box17503_9_gram1502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1502_run8.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a9434381))).map Grid.toRows)
private def box17503_9_gram1502_run16 : Option (Grid 11) := box17503_9_gram1502_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1502_run16_eq : (box17503_9_gram1502_run8.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a9434381)) = box17503_9_gram1502_run16 := by decide +kernel

private def box17503_9_gram1502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1502_run16.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a8))).map Grid.toRows)
private def box17503_9_gram1502_run24 : Option (Grid 11) := box17503_9_gram1502_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1502_run24_eq : (box17503_9_gram1502_run16.bind (run row17503Orientation.signs 8 0x8671a25193a891a451a4619484a354a3a943438142516480612093a8)) = box17503_9_gram1502_run24 := by decide +kernel

private def box17503_9_gram1502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1502_run24.bind (run row17503Orientation.signs 6 0x8671a25193a891a451a46194))).map Grid.toRows)
private def box17503_9_gram1502_run32 : Option (Grid 11) := box17503_9_gram1502_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1502_run32_eq : (box17503_9_gram1502_run24.bind (run row17503Orientation.signs 6 0x8671a25193a891a451a46194)) = box17503_9_gram1502_run32 := by decide +kernel

private theorem box17503_9_gram1502_run : box17503_9_gram1500_right.bind (run row17503Orientation.signs 38 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a9436052438153a891a851a850a886a784a3) = box17503_9_gram1502_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a9436052438153a891a851a850a886a784a3 box17503_9_gram1502_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a943 box17503_9_gram1502_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a9434381 box17503_9_gram1502_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8671a25193a891a451a4619484a354a3a943438142516480612093a8 box17503_9_gram1502_run24_eq (box17503_9_gram1502_run32_eq))))

private def box17503_9_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1502_run32 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1502_left : Option (Grid 11) := box17503_9_gram1502_leftRows.map Grid.ofRows
private theorem box17503_9_gram1502_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1502_run32 0 0 1 8 (137542440410966) false = box17503_9_gram1502_left := by decide +kernel

private def box17503_9_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1502_run32 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1502_right : Option (Grid 11) := box17503_9_gram1502_rightRows.map Grid.ofRows
private theorem box17503_9_gram1502_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1502_run32 0 0 1 8 (137542440410966) true = box17503_9_gram1502_right := by decide +kernel

private def box17503_9_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1502_left.bind (run row17503Orientation.signs 8 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a184a140a197814381a081867180316480))).map Grid.toRows)
private def box17503_9_gram1503_run0 : Option (Grid 11) := box17503_9_gram1503_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1503_run0_eq : (box17503_9_gram1502_left.bind (run row17503Orientation.signs 8 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a184a140a197814381a081867180316480)) = box17503_9_gram1503_run0 := by decide +kernel

private def box17503_9_gram1503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1503_run0.bind (run row17503Orientation.signs 8 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a1))).map Grid.toRows)
private def box17503_9_gram1503_run8 : Option (Grid 11) := box17503_9_gram1503_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1503_run8_eq : (box17503_9_gram1503_run0.bind (run row17503Orientation.signs 8 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a1)) = box17503_9_gram1503_run8 := by decide +kernel

private def box17503_9_gram1503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1503_run8.bind (run row17503Orientation.signs 8 0x84208410429640968295609490626052908140819271923182a0648042502150652095a8))).map Grid.toRows)
private def box17503_9_gram1503_run16 : Option (Grid 11) := box17503_9_gram1503_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1503_run16_eq : (box17503_9_gram1503_run8.bind (run row17503Orientation.signs 8 0x84208410429640968295609490626052908140819271923182a0648042502150652095a8)) = box17503_9_gram1503_run16 := by decide +kernel

private def box17503_9_gram1503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1503_run16.bind (run row17503Orientation.signs 8 0x8420841042964096829560949062605290814081))).map Grid.toRows)
private def box17503_9_gram1503_run24 : Option (Grid 11) := box17503_9_gram1503_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1503_run24_eq : (box17503_9_gram1503_run16.bind (run row17503Orientation.signs 8 0x8420841042964096829560949062605290814081)) = box17503_9_gram1503_run24 := by decide +kernel

private def box17503_9_gram1503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1503_run24.bind (run row17503Orientation.signs 2 0x84208410))).map Grid.toRows)
private def box17503_9_gram1503_run32 : Option (Grid 11) := box17503_9_gram1503_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1503_run32_eq : (box17503_9_gram1503_run24.bind (run row17503Orientation.signs 2 0x84208410)) = box17503_9_gram1503_run32 := by decide +kernel

private theorem box17503_9_gram1503_run : box17503_9_gram1502_left.bind (run row17503Orientation.signs 34 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a184a140a197814381a081867180316480) = box17503_9_gram1503_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a184a140a197814381a081867180316480 box17503_9_gram1503_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a1 box17503_9_gram1503_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x84208410429640968295609490626052908140819271923182a0648042502150652095a8 box17503_9_gram1503_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8420841042964096829560949062605290814081 box17503_9_gram1503_run24_eq (box17503_9_gram1503_run32_eq))))

def box17503_9_gram1503 : Tree 11 := .close 34 0x84208410429640968295609490626052908140819271923182a0648042502150652095a851a890a850a891a460847183a94387a184a140a197814381a081867180316480
private theorem box17503_9_gram1503_checked : box17503_9_gram1503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1502_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1503_run (by decide +kernel)

private def box17503_9_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1502_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a94387a184a140a1a3814381a08186718031))).map Grid.toRows)
private def box17503_9_gram1504_run0 : Option (Grid 11) := box17503_9_gram1504_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1504_run0_eq : (box17503_9_gram1502_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a94387a184a140a1a3814381a08186718031)) = box17503_9_gram1504_run0 := by decide +kernel

private def box17503_9_gram1504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1504_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a943))).map Grid.toRows)
private def box17503_9_gram1504_run8 : Option (Grid 11) := box17503_9_gram1504_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1504_run8_eq : (box17503_9_gram1504_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a943)) = box17503_9_gram1504_run8 := by decide +kernel

private def box17503_9_gram1504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1504_run8.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a8))).map Grid.toRows)
private def box17503_9_gram1504_run16 : Option (Grid 11) := box17503_9_gram1504_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1504_run16_eq : (box17503_9_gram1504_run8.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a8)) = box17503_9_gram1504_run16 := by decide +kernel

private def box17503_9_gram1504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1504_run16.bind (run row17503Orientation.signs 3 0x906260529081))).map Grid.toRows)
private def box17503_9_gram1504_run24 : Option (Grid 11) := box17503_9_gram1504_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1504_run24_eq : (box17503_9_gram1504_run16.bind (run row17503Orientation.signs 3 0x906260529081)) = box17503_9_gram1504_run24 := by decide +kernel

private theorem box17503_9_gram1504_run : box17503_9_gram1502_right.bind (run row17503Orientation.signs 27 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a94387a184a140a1a3814381a08186718031) = box17503_9_gram1504_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a94387a184a140a1a3814381a08186718031 box17503_9_gram1504_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a943 box17503_9_gram1504_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906260529081927172512150652097a875a891a851a8 box17503_9_gram1504_run16_eq (box17503_9_gram1504_run24_eq)))

def box17503_9_gram1504 : Tree 11 := .close 27 0x906260529081927172512150652097a875a891a851a890a850a891a451a4608484a354a3a94387a184a140a1a3814381a08186718031
private theorem box17503_9_gram1504_checked : box17503_9_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1502_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1504_run (by decide +kernel)

def box17503_9_gram1502 : Tree 11 := .split 38 0x8671a25193a891a451a4619484a354a3a943438142516480612093a891a484a3a943867193a86194a94343816480215093a891a451a484a354a3a9436052438153a891a851a850a886a784a3 1 8 (137542440410966) box17503_9_gram1503 box17503_9_gram1504
private theorem box17503_9_gram1502_checked : box17503_9_gram1502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1500_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1502_run box17503_9_gram1502_left_eq box17503_9_gram1502_right_eq box17503_9_gram1503_checked box17503_9_gram1504_checked

def box17503_9_gram1500 : Tree 11 := .split 11 0x91a495a384a3a94360529381438150a884a140a1a031 8 10 (-85348871611687) box17503_9_gram1501 box17503_9_gram1502
private theorem box17503_9_gram1500_checked : box17503_9_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1499_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1500_run box17503_9_gram1500_left_eq box17503_9_gram1500_right_eq box17503_9_gram1501_checked box17503_9_gram1502_checked

private def box17503_9_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1499_right.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673a94387a184a140a19381a081a371a031))).map Grid.toRows)
private def box17503_9_gram1505_run0 : Option (Grid 11) := box17503_9_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1505_run0_eq : (box17503_9_gram1499_right.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673a94387a184a140a19381a081a371a031)) = box17503_9_gram1505_run0 := by decide +kernel

private def box17503_9_gram1505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1505_run0.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673))).map Grid.toRows)
private def box17503_9_gram1505_run8 : Option (Grid 11) := box17503_9_gram1505_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1505_run8_eq : (box17503_9_gram1505_run0.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673)) = box17503_9_gram1505_run8 := by decide +kernel

private def box17503_9_gram1505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1505_run8.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a8))).map Grid.toRows)
private def box17503_9_gram1505_run16 : Option (Grid 11) := box17503_9_gram1505_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1505_run16_eq : (box17503_9_gram1505_run8.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a8)) = box17503_9_gram1505_run16 := by decide +kernel

private def box17503_9_gram1505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1505_run16.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a9439062605293814381))).map Grid.toRows)
private def box17503_9_gram1505_run24 : Option (Grid 11) := box17503_9_gram1505_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1505_run24_eq : (box17503_9_gram1505_run16.bind (run row17503Orientation.signs 8 0x54324381849032404296928595a354a3a9439062605293814381)) = box17503_9_gram1505_run24 := by decide +kernel

private def box17503_9_gram1505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1505_run24.bind (run row17503Orientation.signs 5 0x54324381849032404296))).map Grid.toRows)
private def box17503_9_gram1505_run32 : Option (Grid 11) := box17503_9_gram1505_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1505_run32_eq : (box17503_9_gram1505_run24.bind (run row17503Orientation.signs 5 0x54324381849032404296)) = box17503_9_gram1505_run32 := by decide +kernel

private theorem box17503_9_gram1505_run : box17503_9_gram1499_right.bind (run row17503Orientation.signs 37 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673a94387a184a140a19381a081a371a031) = box17503_9_gram1505_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673a94387a184a140a19381a081a371a031 box17503_9_gram1505_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673 box17503_9_gram1505_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a8 box17503_9_gram1505_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x54324381849032404296928595a354a3a9439062605293814381 box17503_9_gram1505_run24_eq (box17503_9_gram1505_run32_eq))))

def box17503_9_gram1505 : Tree 11 := .close 37 0x54324381849032404296928595a354a3a94390626052938143819271425182a06480a250215053a891a850a886a791a451a4608484a397838673a94387a184a140a19381a081a371a031
private theorem box17503_9_gram1505_checked : box17503_9_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1499_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1505_run (by decide +kernel)

def box17503_9_gram1499 : Tree 11 := .split 29 0x503153a8519891a451a450a495a354a3a94354a193814381a371a941903153a891a851a891a451a4718387a184a140a1a981a3819381a0818031 1 10 (185942216481569) box17503_9_gram1500 box17503_9_gram1505
private theorem box17503_9_gram1499_checked : box17503_9_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1487_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1499_run box17503_9_gram1499_left_eq box17503_9_gram1499_right_eq box17503_9_gram1500_checked box17503_9_gram1505_checked

def box17503_9_gram1487 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1488 box17503_9_gram1499
theorem box17503_9_gram1487_checked : box17503_9_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1486_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1487_run box17503_9_gram1487_left_eq box17503_9_gram1487_right_eq box17503_9_gram1488_checked box17503_9_gram1499_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
