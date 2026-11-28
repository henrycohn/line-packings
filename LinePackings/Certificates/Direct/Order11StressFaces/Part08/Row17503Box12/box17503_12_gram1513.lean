module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1512_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1513_run0 : Option (Grid 11) := box17503_12_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1513_run0_eq : (box17503_12_gram1512_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1513_run0 := by decide +kernel

private theorem box17503_12_gram1513_run : box17503_12_gram1512_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1513_run0 :=
  box17503_12_gram1513_run0_eq

private def box17503_12_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1513_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1513_left : Option (Grid 11) := box17503_12_gram1513_leftRows.map Grid.ofRows
private theorem box17503_12_gram1513_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1513_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1513_left := by decide +kernel

private def box17503_12_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1513_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1513_right : Option (Grid 11) := box17503_12_gram1513_rightRows.map Grid.ofRows
private theorem box17503_12_gram1513_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1513_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1513_right := by decide +kernel

private def box17503_12_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1513_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_12_gram1514_run0 : Option (Grid 11) := box17503_12_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1514_run0_eq : (box17503_12_gram1513_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_12_gram1514_run0 := by decide +kernel

private theorem box17503_12_gram1514_run : box17503_12_gram1513_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_12_gram1514_run0 :=
  box17503_12_gram1514_run0_eq

private def box17503_12_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1514_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1514_left : Option (Grid 11) := box17503_12_gram1514_leftRows.map Grid.ofRows
private theorem box17503_12_gram1514_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1514_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1514_left := by decide +kernel

private def box17503_12_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1514_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1514_right : Option (Grid 11) := box17503_12_gram1514_rightRows.map Grid.ofRows
private theorem box17503_12_gram1514_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1514_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1514_right := by decide +kernel

private def box17503_12_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1514_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_12_gram1515_run0 : Option (Grid 11) := box17503_12_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1515_run0_eq : (box17503_12_gram1514_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_12_gram1515_run0 := by decide +kernel

private theorem box17503_12_gram1515_run : box17503_12_gram1514_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_12_gram1515_run0 :=
  box17503_12_gram1515_run0_eq

private def box17503_12_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1515_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1515_left : Option (Grid 11) := box17503_12_gram1515_leftRows.map Grid.ofRows
private theorem box17503_12_gram1515_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1515_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1515_left := by decide +kernel

private def box17503_12_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1515_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1515_right : Option (Grid 11) := box17503_12_gram1515_rightRows.map Grid.ofRows
private theorem box17503_12_gram1515_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1515_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1515_right := by decide +kernel

private def box17503_12_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1515_left.bind (run row17503Orientation.signs 8 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1516_run0 : Option (Grid 11) := box17503_12_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1516_run0_eq : (box17503_12_gram1515_left.bind (run row17503Orientation.signs 8 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram1516_run0 := by decide +kernel

private def box17503_12_gram1516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1516_run0.bind (run row17503Orientation.signs 8 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1516_run8 : Option (Grid 11) := box17503_12_gram1516_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1516_run8_eq : (box17503_12_gram1516_run0.bind (run row17503Orientation.signs 8 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a0)) = box17503_12_gram1516_run8 := by decide +kernel

private def box17503_12_gram1516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1516_run8.bind (run row17503Orientation.signs 8 0x908490a28490a9404098a285905282a0a285928582a0a285))).map Grid.toRows)
private def box17503_12_gram1516_run16 : Option (Grid 11) := box17503_12_gram1516_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1516_run16_eq : (box17503_12_gram1516_run8.bind (run row17503Orientation.signs 8 0x908490a28490a9404098a285905282a0a285928582a0a285)) = box17503_12_gram1516_run16 := by decide +kernel

private def box17503_12_gram1516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1516_run16.bind (run row17503Orientation.signs 4 0x908490a28490a940))).map Grid.toRows)
private def box17503_12_gram1516_run24 : Option (Grid 11) := box17503_12_gram1516_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1516_run24_eq : (box17503_12_gram1516_run16.bind (run row17503Orientation.signs 4 0x908490a28490a940)) = box17503_12_gram1516_run24 := by decide +kernel

private theorem box17503_12_gram1516_run : box17503_12_gram1515_left.bind (run row17503Orientation.signs 28 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram1516_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram1516_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a0 box17503_12_gram1516_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a28490a9404098a285905282a0a285928582a0a285 box17503_12_gram1516_run16_eq (box17503_12_gram1516_run24_eq)))

def box17503_12_gram1516 : Tree 11 := .close 28 0x908490a28490a9404098a285905282a0a285928582a0a2859084954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram1516_checked : box17503_12_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1515_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1516_run (by decide +kernel)

private def box17503_12_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1515_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1517_run0 : Option (Grid 11) := box17503_12_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1517_run0_eq : (box17503_12_gram1515_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a884a1a381a0818031)) = box17503_12_gram1517_run0 := by decide +kernel

private def box17503_12_gram1517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1517_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381))).map Grid.toRows)
private def box17503_12_gram1517_run8 : Option (Grid 11) := box17503_12_gram1517_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1517_run8_eq : (box17503_12_gram1517_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381)) = box17503_12_gram1517_run8 := by decide +kernel

private def box17503_12_gram1517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1517_run8.bind (run row17503Orientation.signs 7 0x93a8a285a94382a093a8a285a943))).map Grid.toRows)
private def box17503_12_gram1517_run16 : Option (Grid 11) := box17503_12_gram1517_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1517_run16_eq : (box17503_12_gram1517_run8.bind (run row17503Orientation.signs 7 0x93a8a285a94382a093a8a285a943)) = box17503_12_gram1517_run16 := by decide +kernel

private theorem box17503_12_gram1517_run : box17503_12_gram1515_right.bind (run row17503Orientation.signs 23 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a884a1a381a0818031) = box17503_12_gram1517_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a884a1a381a0818031 box17503_12_gram1517_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381 box17503_12_gram1517_run8_eq (box17503_12_gram1517_run16_eq))

private def box17503_12_gram1517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1517_run16 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1517_left : Option (Grid 11) := box17503_12_gram1517_leftRows.map Grid.ofRows
private theorem box17503_12_gram1517_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1517_run16 0 0 1 10 (131456694272336) false = box17503_12_gram1517_left := by decide +kernel

private def box17503_12_gram1517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1517_run16 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1517_right : Option (Grid 11) := box17503_12_gram1517_rightRows.map Grid.ofRows
private theorem box17503_12_gram1517_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1517_run16 0 0 1 10 (131456694272336) true = box17503_12_gram1517_right := by decide +kernel

private def box17503_12_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1517_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a0419180913093a84098905292a121a050a891849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1518_run0 : Option (Grid 11) := box17503_12_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1518_run0_eq : (box17503_12_gram1517_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a0419180913093a84098905292a121a050a891849084a94384a140a1a381a081)) = box17503_12_gram1518_run0 := by decide +kernel

private def box17503_12_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1518_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a0419180913093a84098905292a121a0))).map Grid.toRows)
private def box17503_12_gram1518_run8 : Option (Grid 11) := box17503_12_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1518_run8_eq : (box17503_12_gram1518_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a0419180913093a84098905292a121a0)) = box17503_12_gram1518_run8 := by decide +kernel

private def box17503_12_gram1518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1518_run8.bind (run row17503Orientation.signs 3 0x90a290a1a941))).map Grid.toRows)
private def box17503_12_gram1518_run16 : Option (Grid 11) := box17503_12_gram1518_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1518_run16_eq : (box17503_12_gram1518_run8.bind (run row17503Orientation.signs 3 0x90a290a1a941)) = box17503_12_gram1518_run16 := by decide +kernel

private theorem box17503_12_gram1518_run : box17503_12_gram1517_left.bind (run row17503Orientation.signs 19 0x90a290a1a941a0419180913093a84098905292a121a050a891849084a94384a140a1a381a081) = box17503_12_gram1518_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a290a1a941a0419180913093a84098905292a121a050a891849084a94384a140a1a381a081 box17503_12_gram1518_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a290a1a941a0419180913093a84098905292a121a0 box17503_12_gram1518_run8_eq (box17503_12_gram1518_run16_eq))

def box17503_12_gram1518 : Tree 11 := .close 19 0x90a290a1a941a0419180913093a84098905292a121a050a891849084a94384a140a1a381a081
private theorem box17503_12_gram1518_checked : box17503_12_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1517_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1518_run (by decide +kernel)

private def box17503_12_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1517_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1519_run0 : Option (Grid 11) := box17503_12_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1519_run0_eq : (box17503_12_gram1517_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a851a850a89184a94384a140a1a381a081)) = box17503_12_gram1519_run0 := by decide +kernel

private def box17503_12_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1519_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a8))).map Grid.toRows)
private def box17503_12_gram1519_run8 : Option (Grid 11) := box17503_12_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1519_run8_eq : (box17503_12_gram1519_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a8)) = box17503_12_gram1519_run8 := by decide +kernel

private def box17503_12_gram1519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1519_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a94350439052))).map Grid.toRows)
private def box17503_12_gram1519_run16 : Option (Grid 11) := box17503_12_gram1519_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1519_run16_eq : (box17503_12_gram1519_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a94350439052)) = box17503_12_gram1519_run16 := by decide +kernel

private def box17503_12_gram1519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1519_run16.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1))).map Grid.toRows)
private def box17503_12_gram1519_run24 : Option (Grid 11) := box17503_12_gram1519_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1519_run24_eq : (box17503_12_gram1519_run16.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a891849084a943905292a1)) = box17503_12_gram1519_run24 := by decide +kernel

private def box17503_12_gram1519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1519_run24.bind (run row17503Orientation.signs 4 0xa921918021303210))).map Grid.toRows)
private def box17503_12_gram1519_run32 : Option (Grid 11) := box17503_12_gram1519_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1519_run32_eq : (box17503_12_gram1519_run24.bind (run row17503Orientation.signs 4 0xa921918021303210)) = box17503_12_gram1519_run32 := by decide +kernel

private theorem box17503_12_gram1519_run : box17503_12_gram1517_right.bind (run row17503Orientation.signs 36 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a851a850a89184a94384a140a1a381a081) = box17503_12_gram1519_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a851a850a89184a94384a140a1a381a081 box17503_12_gram1519_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a8 box17503_12_gram1519_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a94350439052 box17503_12_gram1519_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa92191802130321032a921a993a891849084a943905292a1 box17503_12_gram1519_run24_eq (box17503_12_gram1519_run32_eq))))

def box17503_12_gram1519 : Tree 11 := .close 36 0xa92191802130321032a921a993a891849084a943905292a1438121a0849093a8a285a9435043905254a192a1438182a021a093a853a891a851a850a89184a94384a140a1a381a081
private theorem box17503_12_gram1519_checked : box17503_12_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1517_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1519_run (by decide +kernel)

def box17503_12_gram1517 : Tree 11 := .split 23 0x93a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a884a1a381a0818031 1 10 (131456694272336) box17503_12_gram1518 box17503_12_gram1519
private theorem box17503_12_gram1517_checked : box17503_12_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1515_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1517_run box17503_12_gram1517_left_eq box17503_12_gram1517_right_eq box17503_12_gram1518_checked box17503_12_gram1519_checked

def box17503_12_gram1515 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (163608991697155) box17503_12_gram1516 box17503_12_gram1517
private theorem box17503_12_gram1515_checked : box17503_12_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1514_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1515_run box17503_12_gram1515_left_eq box17503_12_gram1515_right_eq box17503_12_gram1516_checked box17503_12_gram1517_checked

private def box17503_12_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1514_right.bind (run row17503Orientation.signs 5 0x90414081a25151a884a1))).map Grid.toRows)
private def box17503_12_gram1520_run0 : Option (Grid 11) := box17503_12_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1520_run0_eq : (box17503_12_gram1514_right.bind (run row17503Orientation.signs 5 0x90414081a25151a884a1)) = box17503_12_gram1520_run0 := by decide +kernel

private theorem box17503_12_gram1520_run : box17503_12_gram1514_right.bind (run row17503Orientation.signs 5 0x90414081a25151a884a1) = box17503_12_gram1520_run0 :=
  box17503_12_gram1520_run0_eq

private def box17503_12_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1520_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1520_left : Option (Grid 11) := box17503_12_gram1520_leftRows.map Grid.ofRows
private theorem box17503_12_gram1520_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1520_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1520_left := by decide +kernel

private def box17503_12_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1520_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1520_right : Option (Grid 11) := box17503_12_gram1520_rightRows.map Grid.ofRows
private theorem box17503_12_gram1520_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1520_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1520_right := by decide +kernel

private def box17503_12_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1520_left.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1521_run0 : Option (Grid 11) := box17503_12_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1521_run0_eq : (box17503_12_gram1520_left.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram1521_run0 := by decide +kernel

private def box17503_12_gram1521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1521_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1521_run8 : Option (Grid 11) := box17503_12_gram1521_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1521_run8_eq : (box17503_12_gram1521_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a0)) = box17503_12_gram1521_run8 := by decide +kernel

private def box17503_12_gram1521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1521_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a285))).map Grid.toRows)
private def box17503_12_gram1521_run16 : Option (Grid 11) := box17503_12_gram1521_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1521_run16_eq : (box17503_12_gram1521_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a285)) = box17503_12_gram1521_run16 := by decide +kernel

private def box17503_12_gram1521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1521_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285))).map Grid.toRows)
private def box17503_12_gram1521_run24 : Option (Grid 11) := box17503_12_gram1521_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1521_run24_eq : (box17503_12_gram1521_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04121a0a980a9404098a285)) = box17503_12_gram1521_run24 := by decide +kernel

private def box17503_12_gram1521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1521_run24.bind (run row17503Orientation.signs 3 0xa092905292a1))).map Grid.toRows)
private def box17503_12_gram1521_run32 : Option (Grid 11) := box17503_12_gram1521_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1521_run32_eq : (box17503_12_gram1521_run24.bind (run row17503Orientation.signs 3 0xa092905292a1)) = box17503_12_gram1521_run32 := by decide +kernel

private theorem box17503_12_gram1521_run : box17503_12_gram1520_left.bind (run row17503Orientation.signs 35 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram1521_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram1521_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a0 box17503_12_gram1521_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a285 box17503_12_gram1521_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa092905292a190a150a1a04121a0a980a9404098a285 box17503_12_gram1521_run24_eq (box17503_12_gram1521_run32_eq))))

def box17503_12_gram1521 : Tree 11 := .close 35 0xa092905292a190a150a1a04121a0a980a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram1521_checked : box17503_12_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1520_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1521_run (by decide +kernel)

private def box17503_12_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1520_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1522_run0 : Option (Grid 11) := box17503_12_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run0_eq : (box17503_12_gram1520_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a851a850a8918484a1a3819381a0818031)) = box17503_12_gram1522_run0 := by decide +kernel

private def box17503_12_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a8))).map Grid.toRows)
private def box17503_12_gram1522_run8 : Option (Grid 11) := box17503_12_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run8_eq : (box17503_12_gram1522_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a8)) = box17503_12_gram1522_run8 := by decide +kernel

private def box17503_12_gram1522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1))).map Grid.toRows)
private def box17503_12_gram1522_run16 : Option (Grid 11) := box17503_12_gram1522_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run16_eq : (box17503_12_gram1522_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1)) = box17503_12_gram1522_run16 := by decide +kernel

private def box17503_12_gram1522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183))).map Grid.toRows)
private def box17503_12_gram1522_run24 : Option (Grid 11) := box17503_12_gram1522_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run24_eq : (box17503_12_gram1522_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183)) = box17503_12_gram1522_run24 := by decide +kernel

private def box17503_12_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a9804098928595439052938143818490928591849543438140818490))).map Grid.toRows)
private def box17503_12_gram1522_run32 : Option (Grid 11) := box17503_12_gram1522_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run32_eq : (box17503_12_gram1522_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a9804098928595439052938143818490928591849543438140818490)) = box17503_12_gram1522_run32 := by decide +kernel

private def box17503_12_gram1522_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run32.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381))).map Grid.toRows)
private def box17503_12_gram1522_run40 : Option (Grid 11) := box17503_12_gram1522_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run40_eq : (box17503_12_gram1522_run32.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381)) = box17503_12_gram1522_run40 := by decide +kernel

private def box17503_12_gram1522_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run40.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081))).map Grid.toRows)
private def box17503_12_gram1522_run48 : Option (Grid 11) := box17503_12_gram1522_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run48_eq : (box17503_12_gram1522_run40.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081)) = box17503_12_gram1522_run48 := by decide +kernel

private def box17503_12_gram1522_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1522_run48.bind (run row17503Orientation.signs 6 0x809490a2905292a1a04121a0))).map Grid.toRows)
private def box17503_12_gram1522_run56 : Option (Grid 11) := box17503_12_gram1522_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1522_run56_eq : (box17503_12_gram1522_run48.bind (run row17503Orientation.signs 6 0x809490a2905292a1a04121a0)) = box17503_12_gram1522_run56 := by decide +kernel

private theorem box17503_12_gram1522_run : box17503_12_gram1520_right.bind (run row17503Orientation.signs 62 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a851a850a8918484a1a3819381a0818031) = box17503_12_gram1522_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a851a850a8918484a1a3819381a0818031 box17503_12_gram1522_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a8 box17503_12_gram1522_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1 box17503_12_gram1522_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183 box17503_12_gram1522_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a9804098928595439052938143818490928591849543438140818490 box17503_12_gram1522_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381 box17503_12_gram1522_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081 box17503_12_gram1522_run48_eq (box17503_12_gram1522_run56_eq)))))))

def box17503_12_gram1522 : Tree 11 := .close 62 0x809490a2905292a1a04121a0a94091a850a8409891a4908490524081a0418490a98040989285954390529381438184909285918495434381408184909052a28592859543938182a0a2859183938182a0a2859183938182a054a190a1a98143814081a2519031215053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_12_gram1522_checked : box17503_12_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1520_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1522_run (by decide +kernel)

def box17503_12_gram1520 : Tree 11 := .split 5 0x90414081a25151a884a1 1 8 (163608991697155) box17503_12_gram1521 box17503_12_gram1522
private theorem box17503_12_gram1520_checked : box17503_12_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1514_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1520_run box17503_12_gram1520_left_eq box17503_12_gram1520_right_eq box17503_12_gram1521_checked box17503_12_gram1522_checked

def box17503_12_gram1514 : Tree 11 := .split 1 0x40a1 8 10 (-63107408756384) box17503_12_gram1515 box17503_12_gram1520
private theorem box17503_12_gram1514_checked : box17503_12_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1513_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1514_run box17503_12_gram1514_left_eq box17503_12_gram1514_right_eq box17503_12_gram1515_checked box17503_12_gram1520_checked

private def box17503_12_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1513_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_12_gram1523_run0 : Option (Grid 11) := box17503_12_gram1523_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1523_run0_eq : (box17503_12_gram1513_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_12_gram1523_run0 := by decide +kernel

private theorem box17503_12_gram1523_run : box17503_12_gram1513_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_12_gram1523_run0 :=
  box17503_12_gram1523_run0_eq

private def box17503_12_gram1523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1523_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1523_left : Option (Grid 11) := box17503_12_gram1523_leftRows.map Grid.ofRows
private theorem box17503_12_gram1523_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1523_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1523_left := by decide +kernel

private def box17503_12_gram1523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1523_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1523_right : Option (Grid 11) := box17503_12_gram1523_rightRows.map Grid.ofRows
private theorem box17503_12_gram1523_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1523_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1523_right := by decide +kernel

private def box17503_12_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1523_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_12_gram1524_run0 : Option (Grid 11) := box17503_12_gram1524_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1524_run0_eq : (box17503_12_gram1523_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_12_gram1524_run0 := by decide +kernel

private theorem box17503_12_gram1524_run : box17503_12_gram1523_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_12_gram1524_run0 :=
  box17503_12_gram1524_run0_eq

private def box17503_12_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1524_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1524_left : Option (Grid 11) := box17503_12_gram1524_leftRows.map Grid.ofRows
private theorem box17503_12_gram1524_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1524_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1524_left := by decide +kernel

private def box17503_12_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1524_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1524_right : Option (Grid 11) := box17503_12_gram1524_rightRows.map Grid.ofRows
private theorem box17503_12_gram1524_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1524_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1524_right := by decide +kernel

private def box17503_12_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1524_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1525_run0 : Option (Grid 11) := box17503_12_gram1525_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1525_run0_eq : (box17503_12_gram1524_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a981a381a0818031)) = box17503_12_gram1525_run0 := by decide +kernel

private def box17503_12_gram1525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1525_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a251))).map Grid.toRows)
private def box17503_12_gram1525_run8 : Option (Grid 11) := box17503_12_gram1525_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1525_run8_eq : (box17503_12_gram1525_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a251)) = box17503_12_gram1525_run8 := by decide +kernel

private def box17503_12_gram1525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1525_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a943))).map Grid.toRows)
private def box17503_12_gram1525_run16 : Option (Grid 11) := box17503_12_gram1525_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1525_run16_eq : (box17503_12_gram1525_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a943)) = box17503_12_gram1525_run16 := by decide +kernel

private def box17503_12_gram1525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1525_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a9434381))).map Grid.toRows)
private def box17503_12_gram1525_run24 : Option (Grid 11) := box17503_12_gram1525_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1525_run24_eq : (box17503_12_gram1525_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9849184a9434381)) = box17503_12_gram1525_run24 := by decide +kernel

private theorem box17503_12_gram1525_run : box17503_12_gram1524_left.bind (run row17503Orientation.signs 32 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a981a381a0818031) = box17503_12_gram1525_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a981a381a0818031 box17503_12_gram1525_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a251 box17503_12_gram1525_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a943 box17503_12_gram1525_run16_eq (box17503_12_gram1525_run24_eq)))

def box17503_12_gram1525 : Tree 11 := .close 32 0x321032a921a993a8a9849184a943438184909052a285928582a095a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a981a381a0818031
private theorem box17503_12_gram1525_checked : box17503_12_gram1525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1524_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1525_run (by decide +kernel)

private def box17503_12_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1524_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381a94153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_12_gram1526_run0 : Option (Grid 11) := box17503_12_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1526_run0_eq : (box17503_12_gram1524_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a193814381a94153a891a851a884a1a38184318031)) = box17503_12_gram1526_run0 := by decide +kernel

private def box17503_12_gram1526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1526_run0.bind (run row17503Orientation.signs 6 0x93a8a943954354a193814381))).map Grid.toRows)
private def box17503_12_gram1526_run8 : Option (Grid 11) := box17503_12_gram1526_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1526_run8_eq : (box17503_12_gram1526_run0.bind (run row17503Orientation.signs 6 0x93a8a943954354a193814381)) = box17503_12_gram1526_run8 := by decide +kernel

private theorem box17503_12_gram1526_run : box17503_12_gram1524_right.bind (run row17503Orientation.signs 14 0x93a8a943954354a193814381a94153a891a851a884a1a38184318031) = box17503_12_gram1526_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a943954354a193814381a94153a891a851a884a1a38184318031 box17503_12_gram1526_run0_eq (box17503_12_gram1526_run8_eq)

private def box17503_12_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1526_run8 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1526_left : Option (Grid 11) := box17503_12_gram1526_leftRows.map Grid.ofRows
private theorem box17503_12_gram1526_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1526_run8 0 0 1 10 (143883837093418) false = box17503_12_gram1526_left := by decide +kernel

private def box17503_12_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1526_run8 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1526_right : Option (Grid 11) := box17503_12_gram1526_rightRows.map Grid.ofRows
private theorem box17503_12_gram1526_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1526_run8 0 0 1 10 (143883837093418) true = box17503_12_gram1526_right := by decide +kernel

private def box17503_12_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1526_left.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram1527_run0 : Option (Grid 11) := box17503_12_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1527_run0_eq : (box17503_12_gram1526_left.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251)) = box17503_12_gram1527_run0 := by decide +kernel

private def box17503_12_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1527_run0.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a0))).map Grid.toRows)
private def box17503_12_gram1527_run8 : Option (Grid 11) := box17503_12_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1527_run8_eq : (box17503_12_gram1527_run0.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a0)) = box17503_12_gram1527_run8 := by decide +kernel

private def box17503_12_gram1527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1527_run8.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a28590439052))).map Grid.toRows)
private def box17503_12_gram1527_run16 : Option (Grid 11) := box17503_12_gram1527_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1527_run16_eq : (box17503_12_gram1527_run8.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a28590439052)) = box17503_12_gram1527_run16 := by decide +kernel

private def box17503_12_gram1527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1527_run16.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184))).map Grid.toRows)
private def box17503_12_gram1527_run24 : Option (Grid 11) := box17503_12_gram1527_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1527_run24_eq : (box17503_12_gram1527_run16.bind (run row17503Orientation.signs 8 0xa932a2913281a921a2802180324082a993a84298a28592859184)) = box17503_12_gram1527_run24 := by decide +kernel

private def box17503_12_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1527_run24.bind (run row17503Orientation.signs 5 0xa932a2913281a921a280))).map Grid.toRows)
private def box17503_12_gram1527_run32 : Option (Grid 11) := box17503_12_gram1527_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1527_run32_eq : (box17503_12_gram1527_run24.bind (run row17503Orientation.signs 5 0xa932a2913281a921a280)) = box17503_12_gram1527_run32 := by decide +kernel

private theorem box17503_12_gram1527_run : box17503_12_gram1526_left.bind (run row17503Orientation.signs 37 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251) = box17503_12_gram1527_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251 box17503_12_gram1527_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a0 box17503_12_gram1527_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a28590439052 box17503_12_gram1527_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a2913281a921a2802180324082a993a84298a28592859184 box17503_12_gram1527_run24_eq (box17503_12_gram1527_run32_eq))))

def box17503_12_gram1527 : Tree 11 := .close 37 0xa932a2913281a921a2802180324082a993a84298a28592859184a94182a021a084909180a285904390528295928582a095a8a285a943438182a093a850a8a94384a140a1a381a081a251
private theorem box17503_12_gram1527_checked : box17503_12_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1526_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1527_run (by decide +kernel)

private def box17503_12_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1526_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1528_run0 : Option (Grid 11) := box17503_12_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run0_eq : (box17503_12_gram1526_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a851a850a891a4a94384a140a1a381a081)) = box17503_12_gram1528_run0 := by decide +kernel

private def box17503_12_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a8))).map Grid.toRows)
private def box17503_12_gram1528_run8 : Option (Grid 11) := box17503_12_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run8_eq : (box17503_12_gram1528_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a8)) = box17503_12_gram1528_run8 := by decide +kernel

private def box17503_12_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295))).map Grid.toRows)
private def box17503_12_gram1528_run16 : Option (Grid 11) := box17503_12_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run16_eq : (box17503_12_gram1528_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295)) = box17503_12_gram1528_run16 := by decide +kernel

private def box17503_12_gram1528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a0))).map Grid.toRows)
private def box17503_12_gram1528_run24 : Option (Grid 11) := box17503_12_gram1528_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run24_eq : (box17503_12_gram1528_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a0)) = box17503_12_gram1528_run24 := by decide +kernel

private def box17503_12_gram1528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a08490918021303210))).map Grid.toRows)
private def box17503_12_gram1528_run32 : Option (Grid 11) := box17503_12_gram1528_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run32_eq : (box17503_12_gram1528_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a08490918021303210)) = box17503_12_gram1528_run32 := by decide +kernel

private def box17503_12_gram1528_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1))).map Grid.toRows)
private def box17503_12_gram1528_run40 : Option (Grid 11) := box17503_12_gram1528_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run40_eq : (box17503_12_gram1528_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1)) = box17503_12_gram1528_run40 := by decide +kernel

private def box17503_12_gram1528_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a280428021303210))).map Grid.toRows)
private def box17503_12_gram1528_run48 : Option (Grid 11) := box17503_12_gram1528_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run48_eq : (box17503_12_gram1528_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a143818490a280428021303210)) = box17503_12_gram1528_run48 := by decide +kernel

private def box17503_12_gram1528_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1528_run48.bind (run row17503Orientation.signs 3 0x321021a43294))).map Grid.toRows)
private def box17503_12_gram1528_run56 : Option (Grid 11) := box17503_12_gram1528_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1528_run56_eq : (box17503_12_gram1528_run48.bind (run row17503Orientation.signs 3 0x321021a43294)) = box17503_12_gram1528_run56 := by decide +kernel

private theorem box17503_12_gram1528_run : box17503_12_gram1526_right.bind (run row17503Orientation.signs 59 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a851a850a891a4a94384a140a1a381a081) = box17503_12_gram1528_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a851a850a891a4a94384a140a1a381a081 box17503_12_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a8 box17503_12_gram1528_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295 box17503_12_gram1528_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a0 box17503_12_gram1528_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a08490918021303210 box17503_12_gram1528_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1 box17503_12_gram1528_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a43294429392a143818490a280428021303210 box17503_12_gram1528_run48_eq (box17503_12_gram1528_run56_eq)))))))

def box17503_12_gram1528 : Tree 11 := .close 59 0x321021a43294429392a143818490a28042802130321093a832a8409842968295a285905292a1a2514251a94182a0849091802130321064a995a832a8a285a9439043905282a021a08295a285928582a095a893a88295a94354a192a14381a251215095a893a851a850a891a4a94384a140a1a381a081
private theorem box17503_12_gram1528_checked : box17503_12_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1526_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1528_run (by decide +kernel)

def box17503_12_gram1526 : Tree 11 := .split 14 0x93a8a943954354a193814381a94153a891a851a884a1a38184318031 1 10 (143883837093418) box17503_12_gram1527 box17503_12_gram1528
private theorem box17503_12_gram1526_checked : box17503_12_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1524_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1526_run box17503_12_gram1526_left_eq box17503_12_gram1526_right_eq box17503_12_gram1527_checked box17503_12_gram1528_checked

def box17503_12_gram1524 : Tree 11 := .split 3 0x9031938191a8 1 8 (163608991697155) box17503_12_gram1525 box17503_12_gram1526
private theorem box17503_12_gram1524_checked : box17503_12_gram1524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1523_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1524_run box17503_12_gram1524_left_eq box17503_12_gram1524_right_eq box17503_12_gram1525_checked box17503_12_gram1526_checked

private def box17503_12_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1523_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_12_gram1529_run0 : Option (Grid 11) := box17503_12_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1529_run0_eq : (box17503_12_gram1523_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_12_gram1529_run0 := by decide +kernel

private theorem box17503_12_gram1529_run : box17503_12_gram1523_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_12_gram1529_run0 :=
  box17503_12_gram1529_run0_eq

private def box17503_12_gram1529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1529_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1529_left : Option (Grid 11) := box17503_12_gram1529_leftRows.map Grid.ofRows
private theorem box17503_12_gram1529_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1529_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1529_left := by decide +kernel

private def box17503_12_gram1529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1529_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1529_right : Option (Grid 11) := box17503_12_gram1529_rightRows.map Grid.ofRows
private theorem box17503_12_gram1529_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1529_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1529_right := by decide +kernel

private def box17503_12_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1529_left.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1530_run0 : Option (Grid 11) := box17503_12_gram1530_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1530_run0_eq : (box17503_12_gram1529_left.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram1530_run0 := by decide +kernel

private def box17503_12_gram1530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1530_run0.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1530_run8 : Option (Grid 11) := box17503_12_gram1530_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1530_run8_eq : (box17503_12_gram1530_run0.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a0)) = box17503_12_gram1530_run8 := by decide +kernel

private def box17503_12_gram1530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1530_run8.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8))).map Grid.toRows)
private def box17503_12_gram1530_run16 : Option (Grid 11) := box17503_12_gram1530_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1530_run16_eq : (box17503_12_gram1530_run8.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8)) = box17503_12_gram1530_run16 := by decide +kernel

private def box17503_12_gram1530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1530_run16.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285))).map Grid.toRows)
private def box17503_12_gram1530_run24 : Option (Grid 11) := box17503_12_gram1530_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1530_run24_eq : (box17503_12_gram1530_run16.bind (run row17503Orientation.signs 8 0x908490a290524081a0418490a9804098a2859285)) = box17503_12_gram1530_run24 := by decide +kernel

private def box17503_12_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1530_run24.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_12_gram1530_run32 : Option (Grid 11) := box17503_12_gram1530_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1530_run32_eq : (box17503_12_gram1530_run24.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_12_gram1530_run32 := by decide +kernel

private theorem box17503_12_gram1530_run : box17503_12_gram1529_left.bind (run row17503Orientation.signs 34 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram1530_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram1530_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a0 box17503_12_gram1530_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8 box17503_12_gram1530_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a290524081a0418490a9804098a2859285 box17503_12_gram1530_run24_eq (box17503_12_gram1530_run32_eq))))

def box17503_12_gram1530 : Tree 11 := .close 34 0x908490a290524081a0418490a9804098a2859285a943905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram1530_checked : box17503_12_gram1530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1529_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1530_run (by decide +kernel)

private def box17503_12_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1529_right.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1531_run0 : Option (Grid 11) := box17503_12_gram1531_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run0_eq : (box17503_12_gram1529_right.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031)) = box17503_12_gram1531_run0 := by decide +kernel

private def box17503_12_gram1531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a8))).map Grid.toRows)
private def box17503_12_gram1531_run8 : Option (Grid 11) := box17503_12_gram1531_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run8_eq : (box17503_12_gram1531_run0.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a8)) = box17503_12_gram1531_run8 := by decide +kernel

private def box17503_12_gram1531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_12_gram1531_run16 : Option (Grid 11) := box17503_12_gram1531_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run16_eq : (box17503_12_gram1531_run8.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285)) = box17503_12_gram1531_run16 := by decide +kernel

private def box17503_12_gram1531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run16.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285))).map Grid.toRows)
private def box17503_12_gram1531_run24 : Option (Grid 11) := box17503_12_gram1531_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run24_eq : (box17503_12_gram1531_run16.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285)) = box17503_12_gram1531_run24 := by decide +kernel

private def box17503_12_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run24.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943))).map Grid.toRows)
private def box17503_12_gram1531_run32 : Option (Grid 11) := box17503_12_gram1531_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run32_eq : (box17503_12_gram1531_run24.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943)) = box17503_12_gram1531_run32 := by decide +kernel

private def box17503_12_gram1531_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run32.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943))).map Grid.toRows)
private def box17503_12_gram1531_run40 : Option (Grid 11) := box17503_12_gram1531_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run40_eq : (box17503_12_gram1531_run32.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943)) = box17503_12_gram1531_run40 := by decide +kernel

private def box17503_12_gram1531_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run40.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943))).map Grid.toRows)
private def box17503_12_gram1531_run48 : Option (Grid 11) := box17503_12_gram1531_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run48_eq : (box17503_12_gram1531_run40.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943)) = box17503_12_gram1531_run48 := by decide +kernel

private def box17503_12_gram1531_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run48.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a94191803240913042984098829592859184))).map Grid.toRows)
private def box17503_12_gram1531_run56 : Option (Grid 11) := box17503_12_gram1531_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run56_eq : (box17503_12_gram1531_run48.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a94191803240913042984098829592859184)) = box17503_12_gram1531_run56 := by decide +kernel

private def box17503_12_gram1531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1531_run56.bind (run row17503Orientation.signs 6 0x312032a993a821a44293a941))).map Grid.toRows)
private def box17503_12_gram1531_run64 : Option (Grid 11) := box17503_12_gram1531_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1531_run64_eq : (box17503_12_gram1531_run56.bind (run row17503Orientation.signs 6 0x312032a993a821a44293a941)) = box17503_12_gram1531_run64 := by decide +kernel

private theorem box17503_12_gram1531_run : box17503_12_gram1529_right.bind (run row17503Orientation.signs 70 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031) = box17503_12_gram1531_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031 box17503_12_gram1531_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a8 box17503_12_gram1531_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285 box17503_12_gram1531_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285 box17503_12_gram1531_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943 box17503_12_gram1531_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943 box17503_12_gram1531_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943 box17503_12_gram1531_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a993a821a44293a94191803240913042984098829592859184 box17503_12_gram1531_run56_eq (box17503_12_gram1531_run64_eq))))))))

def box17503_12_gram1531 : Tree 11 := .close 70 0x312032a993a821a44293a9419180324091304298409882959285918490524081849095a893a890a89285a943905243814081849095a893a89285a943905243814081849095a8a2859285a943905282a0a285928582a095a893a8a285a94382a093a8a285a94382a093a8a285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031
private theorem box17503_12_gram1531_checked : box17503_12_gram1531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1529_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1531_run (by decide +kernel)

def box17503_12_gram1529 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (163608991697155) box17503_12_gram1530 box17503_12_gram1531
private theorem box17503_12_gram1529_checked : box17503_12_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1523_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1529_run box17503_12_gram1529_left_eq box17503_12_gram1529_right_eq box17503_12_gram1530_checked box17503_12_gram1531_checked

def box17503_12_gram1523 : Tree 11 := .split 1 0x91a4 8 10 (-63107408756384) box17503_12_gram1524 box17503_12_gram1529
private theorem box17503_12_gram1523_checked : box17503_12_gram1523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1513_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1523_run box17503_12_gram1523_left_eq box17503_12_gram1523_right_eq box17503_12_gram1524_checked box17503_12_gram1529_checked

def box17503_12_gram1513 : Tree 11 := .split 1 0x8031 1 10 (137670265682877) box17503_12_gram1514 box17503_12_gram1523
theorem box17503_12_gram1513_checked : box17503_12_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1512_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1513_run box17503_12_gram1513_left_eq box17503_12_gram1513_right_eq box17503_12_gram1514_checked box17503_12_gram1523_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
