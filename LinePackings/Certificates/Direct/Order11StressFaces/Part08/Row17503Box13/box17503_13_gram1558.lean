module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1532_right.bind (run row17503Orientation.signs 4 0x938191a451a4a031))).map Grid.toRows)
private def box17503_13_gram1558_run0 : Option (Grid 11) := box17503_13_gram1558_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1558_run0_eq : (box17503_13_gram1532_right.bind (run row17503Orientation.signs 4 0x938191a451a4a031)) = box17503_13_gram1558_run0 := by decide +kernel

private theorem box17503_13_gram1558_run : box17503_13_gram1532_right.bind (run row17503Orientation.signs 4 0x938191a451a4a031) = box17503_13_gram1558_run0 :=
  box17503_13_gram1558_run0_eq

private def box17503_13_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1558_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1558_left : Option (Grid 11) := box17503_13_gram1558_leftRows.map Grid.ofRows
private theorem box17503_13_gram1558_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1558_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1558_left := by decide +kernel

private def box17503_13_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1558_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1558_right : Option (Grid 11) := box17503_13_gram1558_rightRows.map Grid.ofRows
private theorem box17503_13_gram1558_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1558_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1558_right := by decide +kernel

private def box17503_13_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1558_left.bind (run row17503Orientation.signs 8 0x954354a1938143819031503153a891a851a887a184a1a381))).map Grid.toRows)
private def box17503_13_gram1559_run0 : Option (Grid 11) := box17503_13_gram1559_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1559_run0_eq : (box17503_13_gram1558_left.bind (run row17503Orientation.signs 8 0x954354a1938143819031503153a891a851a887a184a1a381)) = box17503_13_gram1559_run0 := by decide +kernel

private def box17503_13_gram1559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1559_run0.bind (run row17503Orientation.signs 4 0x954354a193814381))).map Grid.toRows)
private def box17503_13_gram1559_run8 : Option (Grid 11) := box17503_13_gram1559_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1559_run8_eq : (box17503_13_gram1559_run0.bind (run row17503Orientation.signs 4 0x954354a193814381)) = box17503_13_gram1559_run8 := by decide +kernel

private theorem box17503_13_gram1559_run : box17503_13_gram1558_left.bind (run row17503Orientation.signs 12 0x954354a1938143819031503153a891a851a887a184a1a381) = box17503_13_gram1559_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a1938143819031503153a891a851a887a184a1a381 box17503_13_gram1559_run0_eq (box17503_13_gram1559_run8_eq)

private def box17503_13_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1559_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1559_left : Option (Grid 11) := box17503_13_gram1559_leftRows.map Grid.ofRows
private theorem box17503_13_gram1559_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1559_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1559_left := by decide +kernel

private def box17503_13_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1559_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1559_right : Option (Grid 11) := box17503_13_gram1559_rightRows.map Grid.ofRows
private theorem box17503_13_gram1559_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1559_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1559_right := by decide +kernel

private def box17503_13_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1559_left.bind (run row17503Orientation.signs 3 0x718393818031))).map Grid.toRows)
private def box17503_13_gram1560_run0 : Option (Grid 11) := box17503_13_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1560_run0_eq : (box17503_13_gram1559_left.bind (run row17503Orientation.signs 3 0x718393818031)) = box17503_13_gram1560_run0 := by decide +kernel

private theorem box17503_13_gram1560_run : box17503_13_gram1559_left.bind (run row17503Orientation.signs 3 0x718393818031) = box17503_13_gram1560_run0 :=
  box17503_13_gram1560_run0_eq

private def box17503_13_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1560_run0 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1560_left : Option (Grid 11) := box17503_13_gram1560_leftRows.map Grid.ofRows
private theorem box17503_13_gram1560_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1560_run0 0 0 1 10 (144535717181143) false = box17503_13_gram1560_left := by decide +kernel

private def box17503_13_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1560_run0 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1560_right : Option (Grid 11) := box17503_13_gram1560_rightRows.map Grid.ofRows
private theorem box17503_13_gram1560_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1560_run0 0 0 1 10 (144535717181143) true = box17503_13_gram1560_right := by decide +kernel

private def box17503_13_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1560_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a060524381a25151a850a884a1a081))).map Grid.toRows)
private def box17503_13_gram1561_run0 : Option (Grid 11) := box17503_13_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1561_run0_eq : (box17503_13_gram1560_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a060524381a25151a850a884a1a081)) = box17503_13_gram1561_run0 := by decide +kernel

private def box17503_13_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1561_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_13_gram1561_run8 : Option (Grid 11) := box17503_13_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1561_run8_eq : (box17503_13_gram1561_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_13_gram1561_run8 := by decide +kernel

private theorem box17503_13_gram1561_run : box17503_13_gram1560_left.bind (run row17503Orientation.signs 11 0xa25121a0a25121a060524381a25151a850a884a1a081) = box17503_13_gram1561_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a060524381a25151a850a884a1a081 box17503_13_gram1561_run0_eq (box17503_13_gram1561_run8_eq)

private def box17503_13_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1561_run8 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1561_left : Option (Grid 11) := box17503_13_gram1561_leftRows.map Grid.ofRows
private theorem box17503_13_gram1561_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1561_run8 0 0 8 10 (-95024492582796) false = box17503_13_gram1561_left := by decide +kernel

private def box17503_13_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1561_run8 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1561_right : Option (Grid 11) := box17503_13_gram1561_rightRows.map Grid.ofRows
private theorem box17503_13_gram1561_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1561_run8 0 0 8 10 (-95024492582796) true = box17503_13_gram1561_right := by decide +kernel

private def box17503_13_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1561_left.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1562_run0 : Option (Grid 11) := box17503_13_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1562_run0_eq : (box17503_13_gram1561_left.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183a94387a184a140a1a381a081a25121a0)) = box17503_13_gram1562_run0 := by decide +kernel

private def box17503_13_gram1562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1562_run0.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183))).map Grid.toRows)
private def box17503_13_gram1562_run8 : Option (Grid 11) := box17503_13_gram1562_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1562_run8_eq : (box17503_13_gram1562_run0.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183)) = box17503_13_gram1562_run8 := by decide +kernel

private def box17503_13_gram1562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1562_run8.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a1908142513251))).map Grid.toRows)
private def box17503_13_gram1562_run16 : Option (Grid 11) := box17503_13_gram1562_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1562_run16_eq : (box17503_13_gram1562_run8.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a1908142513251)) = box17503_13_gram1562_run16 := by decide +kernel

private def box17503_13_gram1562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1562_run16.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194))).map Grid.toRows)
private def box17503_13_gram1562_run24 : Option (Grid 11) := box17503_13_gram1562_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1562_run24_eq : (box17503_13_gram1562_run16.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194)) = box17503_13_gram1562_run24 := by decide +kernel

private def box17503_13_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1562_run24.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a251))).map Grid.toRows)
private def box17503_13_gram1562_run32 : Option (Grid 11) := box17503_13_gram1562_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1562_run32_eq : (box17503_13_gram1562_run24.bind (run row17503Orientation.signs 8 0x609460849072976270626052504292a186716571a2717261a251)) = box17503_13_gram1562_run32 := by decide +kernel

private def box17503_13_gram1562_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1562_run32.bind (run row17503Orientation.signs 5 0x60946084907297627062))).map Grid.toRows)
private def box17503_13_gram1562_run40 : Option (Grid 11) := box17503_13_gram1562_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1562_run40_eq : (box17503_13_gram1562_run32.bind (run row17503Orientation.signs 5 0x60946084907297627062)) = box17503_13_gram1562_run40 := by decide +kernel

private theorem box17503_13_gram1562_run : box17503_13_gram1561_left.bind (run row17503Orientation.signs 45 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183a94387a184a140a1a381a081a25121a0) = box17503_13_gram1562_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183a94387a184a140a1a381a081a25121a0 box17503_13_gram1562_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183 box17503_13_gram1562_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a1908142513251 box17503_13_gram1562_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194 box17503_13_gram1562_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x609460849072976270626052504292a186716571a2717261a251 box17503_13_gram1562_run32_eq (box17503_13_gram1562_run40_eq)))))

def box17503_13_gram1562 : Tree 11 := .close 45 0x609460849072976270626052504292a186716571a2717261a25172516480213061203210729642966194605297a175a154a192a190814251325121a0648053a891a851a850a886a77183a94387a184a140a1a381a081a25121a0
private theorem box17503_13_gram1562_checked : box17503_13_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1561_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1562_run (by decide +kernel)

private def box17503_13_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1561_right.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a995a853a851a886a7a94340a1a381a081))).map Grid.toRows)
private def box17503_13_gram1563_run0 : Option (Grid 11) := box17503_13_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1563_run0_eq : (box17503_13_gram1561_right.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a995a853a851a886a7a94340a1a381a081)) = box17503_13_gram1563_run0 := by decide +kernel

private def box17503_13_gram1563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1563_run0.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a9))).map Grid.toRows)
private def box17503_13_gram1563_run8 : Option (Grid 11) := box17503_13_gram1563_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1563_run8_eq : (box17503_13_gram1563_run0.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a9)) = box17503_13_gram1563_run8 := by decide +kernel

private def box17503_13_gram1563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1563_run8.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a285))).map Grid.toRows)
private def box17503_13_gram1563_run16 : Option (Grid 11) := box17503_13_gram1563_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1563_run16_eq : (box17503_13_gram1563_run8.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a285)) = box17503_13_gram1563_run16 := by decide +kernel

private def box17503_13_gram1563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1563_run16.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251))).map Grid.toRows)
private def box17503_13_gram1563_run24 : Option (Grid 11) := box17503_13_gram1563_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1563_run24_eq : (box17503_13_gram1563_run16.bind (run row17503Orientation.signs 8 0x60946084645390a286926592609263729052605292a1908165717261a251)) = box17503_13_gram1563_run24 := by decide +kernel

private def box17503_13_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1563_run24.bind (run row17503Orientation.signs 7 0x60946084645390a2869265926092))).map Grid.toRows)
private def box17503_13_gram1563_run32 : Option (Grid 11) := box17503_13_gram1563_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1563_run32_eq : (box17503_13_gram1563_run24.bind (run row17503Orientation.signs 7 0x60946084645390a2869265926092)) = box17503_13_gram1563_run32 := by decide +kernel

private theorem box17503_13_gram1563_run : box17503_13_gram1561_right.bind (run row17503Orientation.signs 39 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a995a853a851a886a7a94340a1a381a081) = box17503_13_gram1563_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a995a853a851a886a7a94340a1a381a081 box17503_13_gram1563_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a9 box17503_13_gram1563_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a285 box17503_13_gram1563_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x60946084645390a286926592609263729052605292a1908165717261a251 box17503_13_gram1563_run24_eq (box17503_13_gram1563_run32_eq))))

def box17503_13_gram1563 : Tree 11 := .close 39 0x60946084645390a286926592609263729052605292a1908165717261a251725121306120321032a872968295a2859285619475a154a182a021a0648064a995a853a851a886a7a94340a1a381a081
private theorem box17503_13_gram1563_checked : box17503_13_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1561_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1563_run (by decide +kernel)

def box17503_13_gram1561 : Tree 11 := .split 11 0xa25121a0a25121a060524381a25151a850a884a1a081 8 10 (-95024492582796) box17503_13_gram1562 box17503_13_gram1563
private theorem box17503_13_gram1561_checked : box17503_13_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1560_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1561_run box17503_13_gram1561_left_eq box17503_13_gram1561_right_eq box17503_13_gram1562_checked box17503_13_gram1563_checked

private def box17503_13_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1560_right.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a791a4718387a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram1564_run0 : Option (Grid 11) := box17503_13_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run0_eq : (box17503_13_gram1560_right.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a791a4718387a140a1a381a081a941a031)) = box17503_13_gram1564_run0 := by decide +kernel

private def box17503_13_gram1564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1564_run0.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a7))).map Grid.toRows)
private def box17503_13_gram1564_run8 : Option (Grid 11) := box17503_13_gram1564_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run8_eq : (box17503_13_gram1564_run0.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a7)) = box17503_13_gram1564_run8 := by decide +kernel

private def box17503_13_gram1564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1564_run8.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1))).map Grid.toRows)
private def box17503_13_gram1564_run16 : Option (Grid 11) := box17503_13_gram1564_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run16_eq : (box17503_13_gram1564_run8.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1)) = box17503_13_gram1564_run16 := by decide +kernel

private def box17503_13_gram1564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1564_run16.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a2516194))).map Grid.toRows)
private def box17503_13_gram1564_run24 : Option (Grid 11) := box17503_13_gram1564_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run24_eq : (box17503_13_gram1564_run16.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a2516194)) = box17503_13_gram1564_run24 := by decide +kernel

private def box17503_13_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1564_run24.bind (run row17503Orientation.signs 8 0x31202176619432546152657172516480213061204296325492436052657142966194648092438671425142966194))).map Grid.toRows)
private def box17503_13_gram1564_run32 : Option (Grid 11) := box17503_13_gram1564_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run32_eq : (box17503_13_gram1564_run24.bind (run row17503Orientation.signs 8 0x31202176619432546152657172516480213061204296325492436052657142966194648092438671425142966194)) = box17503_13_gram1564_run32 := by decide +kernel

private def box17503_13_gram1564_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1564_run32.bind (run row17503Orientation.signs 8 0x312021766194325461526571725164802130612042963254924360526571))).map Grid.toRows)
private def box17503_13_gram1564_run40 : Option (Grid 11) := box17503_13_gram1564_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run40_eq : (box17503_13_gram1564_run32.bind (run row17503Orientation.signs 8 0x312021766194325461526571725164802130612042963254924360526571)) = box17503_13_gram1564_run40 := by decide +kernel

private def box17503_13_gram1564_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1564_run40.bind (run row17503Orientation.signs 7 0x3120217661943254615265717251))).map Grid.toRows)
private def box17503_13_gram1564_run48 : Option (Grid 11) := box17503_13_gram1564_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1564_run48_eq : (box17503_13_gram1564_run40.bind (run row17503Orientation.signs 7 0x3120217661943254615265717251)) = box17503_13_gram1564_run48 := by decide +kernel

private theorem box17503_13_gram1564_run : box17503_13_gram1560_right.bind (run row17503Orientation.signs 55 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a791a4718387a140a1a381a081a941a031) = box17503_13_gram1564_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a791a4718387a140a1a381a081a941a031 box17503_13_gram1564_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a7 box17503_13_gram1564_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1 box17503_13_gram1564_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a2516194 box17503_13_gram1564_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x31202176619432546152657172516480213061204296325492436052657142966194648092438671425142966194 box17503_13_gram1564_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x312021766194325461526571725164802130612042963254924360526571 box17503_13_gram1564_run40_eq (box17503_13_gram1564_run48_eq))))))

def box17503_13_gram1564 : Tree 11 := .close 55 0x3120217661943254615265717251648021306120429632549243605265714296619464809243867142514296619460846480321092a193818671a251619475a154a14381648021505198605284a1849195a853a891a861a851a850a886a791a4718387a140a1a381a081a941a031
private theorem box17503_13_gram1564_checked : box17503_13_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1560_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1564_run (by decide +kernel)

def box17503_13_gram1560 : Tree 11 := .split 3 0x718393818031 1 10 (144535717181143) box17503_13_gram1561 box17503_13_gram1564
private theorem box17503_13_gram1560_checked : box17503_13_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1559_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1560_run box17503_13_gram1560_left_eq box17503_13_gram1560_right_eq box17503_13_gram1561_checked box17503_13_gram1564_checked

private def box17503_13_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1559_right.bind (run row17503Orientation.signs 8 0x605286715198619464a995a893819081a94191a861a850a8718387a1a08184318031))).map Grid.toRows)
private def box17503_13_gram1565_run0 : Option (Grid 11) := box17503_13_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1565_run0_eq : (box17503_13_gram1559_right.bind (run row17503Orientation.signs 8 0x605286715198619464a995a893819081a94191a861a850a8718387a1a08184318031)) = box17503_13_gram1565_run0 := by decide +kernel

private def box17503_13_gram1565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1565_run0.bind (run row17503Orientation.signs 8 0x605286715198619464a995a893819081a941))).map Grid.toRows)
private def box17503_13_gram1565_run8 : Option (Grid 11) := box17503_13_gram1565_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1565_run8_eq : (box17503_13_gram1565_run0.bind (run row17503Orientation.signs 8 0x605286715198619464a995a893819081a941)) = box17503_13_gram1565_run8 := by decide +kernel

private def box17503_13_gram1565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1565_run8.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_13_gram1565_run16 : Option (Grid 11) := box17503_13_gram1565_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1565_run16_eq : (box17503_13_gram1565_run8.bind (run row17503Orientation.signs 1 0x6052)) = box17503_13_gram1565_run16 := by decide +kernel

private theorem box17503_13_gram1565_run : box17503_13_gram1559_right.bind (run row17503Orientation.signs 17 0x605286715198619464a995a893819081a94191a861a850a8718387a1a08184318031) = box17503_13_gram1565_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x605286715198619464a995a893819081a94191a861a850a8718387a1a08184318031 box17503_13_gram1565_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x605286715198619464a995a893819081a941 box17503_13_gram1565_run8_eq (box17503_13_gram1565_run16_eq))

private def box17503_13_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1565_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1565_left : Option (Grid 11) := box17503_13_gram1565_leftRows.map Grid.ofRows
private theorem box17503_13_gram1565_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1565_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1565_left := by decide +kernel

private def box17503_13_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1565_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1565_right : Option (Grid 11) := box17503_13_gram1565_rightRows.map Grid.ofRows
private theorem box17503_13_gram1565_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1565_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1565_right := by decide +kernel

private def box17503_13_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1565_left.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a851a850a884a154a140a1a381a941a031))).map Grid.toRows)
private def box17503_13_gram1566_run0 : Option (Grid 11) := box17503_13_gram1566_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run0_eq : (box17503_13_gram1565_left.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a851a850a884a154a140a1a381a941a031)) = box17503_13_gram1566_run0 := by decide +kernel

private def box17503_13_gram1566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run0.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a8))).map Grid.toRows)
private def box17503_13_gram1566_run8 : Option (Grid 11) := box17503_13_gram1566_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run8_eq : (box17503_13_gram1566_run0.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a8)) = box17503_13_gram1566_run8 := by decide +kernel

private def box17503_13_gram1566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run8.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a1))).map Grid.toRows)
private def box17503_13_gram1566_run16 : Option (Grid 11) := box17503_13_gram1566_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run16_eq : (box17503_13_gram1566_run8.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a1)) = box17503_13_gram1566_run16 := by decide +kernel

private def box17503_13_gram1566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run16.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043))).map Grid.toRows)
private def box17503_13_gram1566_run24 : Option (Grid 11) := box17503_13_gram1566_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run24_eq : (box17503_13_gram1566_run16.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043)) = box17503_13_gram1566_run24 := by decide +kernel

private def box17503_13_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run24.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1))).map Grid.toRows)
private def box17503_13_gram1566_run32 : Option (Grid 11) := box17503_13_gram1566_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run32_eq : (box17503_13_gram1566_run24.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1)) = box17503_13_gram1566_run32 := by decide +kernel

private def box17503_13_gram1566_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run32.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671))).map Grid.toRows)
private def box17503_13_gram1566_run40 : Option (Grid 11) := box17503_13_gram1566_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run40_eq : (box17503_13_gram1566_run32.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671)) = box17503_13_gram1566_run40 := by decide +kernel

private def box17503_13_gram1566_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run40.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a16571725142516480213061205098))).map Grid.toRows)
private def box17503_13_gram1566_run48 : Option (Grid 11) := box17503_13_gram1566_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run48_eq : (box17503_13_gram1566_run40.bind (run row17503Orientation.signs 8 0x8021829092808240923021304210321040962176619460943254409390626152605292a16571725142516480213061205098)) = box17503_13_gram1566_run48 := by decide +kernel

private def box17503_13_gram1566_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run48.bind (run row17503Orientation.signs 8 0x80218290928082409230213042103210409621766194609432544093906261526052))).map Grid.toRows)
private def box17503_13_gram1566_run56 : Option (Grid 11) := box17503_13_gram1566_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run56_eq : (box17503_13_gram1566_run48.bind (run row17503Orientation.signs 8 0x80218290928082409230213042103210409621766194609432544093906261526052)) = box17503_13_gram1566_run56 := by decide +kernel

private def box17503_13_gram1566_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run56.bind (run row17503Orientation.signs 8 0x802182909280824092302130421032104096))).map Grid.toRows)
private def box17503_13_gram1566_run64 : Option (Grid 11) := box17503_13_gram1566_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run64_eq : (box17503_13_gram1566_run56.bind (run row17503Orientation.signs 8 0x802182909280824092302130421032104096)) = box17503_13_gram1566_run64 := by decide +kernel

private def box17503_13_gram1566_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1566_run64.bind (run row17503Orientation.signs 1 0x8021))).map Grid.toRows)
private def box17503_13_gram1566_run72 : Option (Grid 11) := box17503_13_gram1566_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1566_run72_eq : (box17503_13_gram1566_run64.bind (run row17503Orientation.signs 1 0x8021)) = box17503_13_gram1566_run72 := by decide +kernel

private theorem box17503_13_gram1566_run : box17503_13_gram1565_left.bind (run row17503Orientation.signs 73 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a851a850a884a154a140a1a381a941a031) = box17503_13_gram1566_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a851a850a884a154a140a1a381a941a031 box17503_13_gram1566_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a8 box17503_13_gram1566_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a1 box17503_13_gram1566_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043 box17503_13_gram1566_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1 box17503_13_gram1566_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671 box17503_13_gram1566_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x8021829092808240923021304210321040962176619460943254409390626152605292a16571725142516480213061205098 box17503_13_gram1566_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x80218290928082409230213042103210409621766194609432544093906261526052 box17503_13_gram1566_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x802182909280824092302130421032104096 box17503_13_gram1566_run64_eq (box17503_13_gram1566_run72_eq)))))))))

def box17503_13_gram1566 : Tree 11 := .close 73 0x8021829092808240923021304210321040962176619460943254409390626152605292a1657172514251648021306120509842968295608432549243906260528671657164803210429661946084605292a1a2514251648021506598a28560845043605286714351659882956194504375a154a192a14351a251215064a995a853a851a850a884a154a140a1a381a941a031
private theorem box17503_13_gram1566_checked : box17503_13_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1565_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1566_run (by decide +kernel)

private def box17503_13_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1565_right.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a487a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram1567_run0 : Option (Grid 11) := box17503_13_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1567_run0_eq : (box17503_13_gram1565_right.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a487a184a154a140a1a381a081a941a031)) = box17503_13_gram1567_run0 := by decide +kernel

private def box17503_13_gram1567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1567_run0.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a4))).map Grid.toRows)
private def box17503_13_gram1567_run8 : Option (Grid 11) := box17503_13_gram1567_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1567_run8_eq : (box17503_13_gram1567_run0.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a4)) = box17503_13_gram1567_run8 := by decide +kernel

private def box17503_13_gram1567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1567_run8.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a8))).map Grid.toRows)
private def box17503_13_gram1567_run16 : Option (Grid 11) := box17503_13_gram1567_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1567_run16_eq : (box17503_13_gram1567_run8.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a8)) = box17503_13_gram1567_run16 := by decide +kernel

private def box17503_13_gram1567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1567_run16.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a35043))).map Grid.toRows)
private def box17503_13_gram1567_run24 : Option (Grid 11) := box17503_13_gram1567_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1567_run24_eq : (box17503_13_gram1567_run16.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a35043)) = box17503_13_gram1567_run24 := by decide +kernel

private def box17503_13_gram1567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1567_run24.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a9))).map Grid.toRows)
private def box17503_13_gram1567_run32 : Option (Grid 11) := box17503_13_gram1567_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1567_run32_eq : (box17503_13_gram1567_run24.bind (run row17503Orientation.signs 8 0x6094409360929062605292a19081a2717261a25150212130321064a9)) = box17503_13_gram1567_run32 := by decide +kernel

private def box17503_13_gram1567_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1567_run32.bind (run row17503Orientation.signs 6 0x6094409360929062605292a1))).map Grid.toRows)
private def box17503_13_gram1567_run40 : Option (Grid 11) := box17503_13_gram1567_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1567_run40_eq : (box17503_13_gram1567_run32.bind (run row17503Orientation.signs 6 0x6094409360929062605292a1)) = box17503_13_gram1567_run40 := by decide +kernel

private theorem box17503_13_gram1567_run : box17503_13_gram1565_right.bind (run row17503Orientation.signs 46 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a487a184a154a140a1a381a081a941a031) = box17503_13_gram1567_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a487a184a154a140a1a381a081a941a031 box17503_13_gram1567_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a4 box17503_13_gram1567_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a8 box17503_13_gram1567_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a35043 box17503_13_gram1567_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x6094409360929062605292a19081a2717261a25150212130321064a9 box17503_13_gram1567_run32_eq (box17503_13_gram1567_run40_eq)))))

def box17503_13_gram1567 : Tree 11 := .close 46 0x6094409360929062605292a19081a2717261a25150212130321064a96598329591a451a46194608492a3504354a193814351a251a9416480215095a853a891a861a851a850a886a791a451a487a184a154a140a1a381a081a941a031
private theorem box17503_13_gram1567_checked : box17503_13_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1565_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1567_run (by decide +kernel)

def box17503_13_gram1565 : Tree 11 := .split 17 0x605286715198619464a995a893819081a94191a861a850a8718387a1a08184318031 1 10 (144535717181143) box17503_13_gram1566 box17503_13_gram1567
private theorem box17503_13_gram1565_checked : box17503_13_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1559_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1565_run box17503_13_gram1565_left_eq box17503_13_gram1565_right_eq box17503_13_gram1566_checked box17503_13_gram1567_checked

def box17503_13_gram1559 : Tree 11 := .split 12 0x954354a1938143819031503153a891a851a887a184a1a381 1 8 (164169362333132) box17503_13_gram1560 box17503_13_gram1565
private theorem box17503_13_gram1559_checked : box17503_13_gram1559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1558_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1559_run box17503_13_gram1559_left_eq box17503_13_gram1559_right_eq box17503_13_gram1560_checked box17503_13_gram1565_checked

private def box17503_13_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1558_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_13_gram1568_run0 : Option (Grid 11) := box17503_13_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1568_run0_eq : (box17503_13_gram1558_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_13_gram1568_run0 := by decide +kernel

private theorem box17503_13_gram1568_run : box17503_13_gram1558_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_13_gram1568_run0 :=
  box17503_13_gram1568_run0_eq

private def box17503_13_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1568_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1568_left : Option (Grid 11) := box17503_13_gram1568_leftRows.map Grid.ofRows
private theorem box17503_13_gram1568_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1568_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1568_left := by decide +kernel

private def box17503_13_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1568_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1568_right : Option (Grid 11) := box17503_13_gram1568_rightRows.map Grid.ofRows
private theorem box17503_13_gram1568_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1568_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1568_right := by decide +kernel

private def box17503_13_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1568_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a14381a251215053a851a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram1569_run0 : Option (Grid 11) := box17503_13_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1569_run0_eq : (box17503_13_gram1568_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a14381a251215053a851a850a884a1a3819381a08190818031)) = box17503_13_gram1569_run0 := by decide +kernel

private def box17503_13_gram1569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1569_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a14381a251215053a8))).map Grid.toRows)
private def box17503_13_gram1569_run8 : Option (Grid 11) := box17503_13_gram1569_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1569_run8_eq : (box17503_13_gram1569_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a14381a251215053a8)) = box17503_13_gram1569_run8 := by decide +kernel

private def box17503_13_gram1569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1569_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram1569_run16 : Option (Grid 11) := box17503_13_gram1569_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1569_run16_eq : (box17503_13_gram1569_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram1569_run16 := by decide +kernel

private theorem box17503_13_gram1569_run : box17503_13_gram1568_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0954354a14381a251215053a851a850a884a1a3819381a08190818031) = box17503_13_gram1569_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0954354a14381a251215053a851a850a884a1a3819381a08190818031 box17503_13_gram1569_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0954354a14381a251215053a8 box17503_13_gram1569_run8_eq (box17503_13_gram1569_run16_eq))

private def box17503_13_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1569_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1569_left : Option (Grid 11) := box17503_13_gram1569_leftRows.map Grid.ofRows
private theorem box17503_13_gram1569_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1569_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1569_left := by decide +kernel

private def box17503_13_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1569_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1569_right : Option (Grid 11) := box17503_13_gram1569_rightRows.map Grid.ofRows
private theorem box17503_13_gram1569_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1569_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1569_right := by decide +kernel

private def box17503_13_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1569_left.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a095a893a851a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1570_run0 : Option (Grid 11) := box17503_13_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1570_run0_eq : (box17503_13_gram1569_left.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a095a893a851a8a94384a140a1a381a081)) = box17503_13_gram1570_run0 := by decide +kernel

private def box17503_13_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1570_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a0))).map Grid.toRows)
private def box17503_13_gram1570_run8 : Option (Grid 11) := box17503_13_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1570_run8_eq : (box17503_13_gram1570_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a0)) = box17503_13_gram1570_run8 := by decide +kernel

private def box17503_13_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1570_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a0))).map Grid.toRows)
private def box17503_13_gram1570_run16 : Option (Grid 11) := box17503_13_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1570_run16_eq : (box17503_13_gram1570_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a0)) = box17503_13_gram1570_run16 := by decide +kernel

private def box17503_13_gram1570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1570_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198))).map Grid.toRows)
private def box17503_13_gram1570_run24 : Option (Grid 11) := box17503_13_gram1570_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1570_run24_eq : (box17503_13_gram1570_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a09292a19081a251a9419180213032a993a85198)) = box17503_13_gram1570_run24 := by decide +kernel

private def box17503_13_gram1570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1570_run24.bind (run row17503Orientation.signs 5 0x8094409390a2a09292a1))).map Grid.toRows)
private def box17503_13_gram1570_run32 : Option (Grid 11) := box17503_13_gram1570_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1570_run32_eq : (box17503_13_gram1570_run24.bind (run row17503Orientation.signs 5 0x8094409390a2a09292a1)) = box17503_13_gram1570_run32 := by decide +kernel

private theorem box17503_13_gram1570_run : box17503_13_gram1569_left.bind (run row17503Orientation.signs 37 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a095a893a851a8a94384a140a1a381a081) = box17503_13_gram1570_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a095a893a851a8a94384a140a1a381a081 box17503_13_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a0 box17503_13_gram1570_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a0 box17503_13_gram1570_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390a2a09292a19081a251a9419180213032a993a85198 box17503_13_gram1570_run24_eq (box17503_13_gram1570_run32_eq))))

def box17503_13_gram1570 : Tree 11 := .close 37 0x8094409390a2a09292a19081a251a9419180213032a993a85198905292a1a94191803210905292a121a09180a285a943905292a1438182a021a095a893a851a8a94384a140a1a381a081
private theorem box17503_13_gram1570_checked : box17503_13_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1569_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1570_run (by decide +kernel)

private def box17503_13_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1569_right.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a891a47183a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1571_run0 : Option (Grid 11) := box17503_13_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run0_eq : (box17503_13_gram1569_right.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a891a47183a94387a184a140a1a381a081)) = box17503_13_gram1571_run0 := by decide +kernel

private def box17503_13_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a8))).map Grid.toRows)
private def box17503_13_gram1571_run8 : Option (Grid 11) := box17503_13_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run8_eq : (box17503_13_gram1571_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a8)) = box17503_13_gram1571_run8 := by decide +kernel

private def box17503_13_gram1571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a94390526052))).map Grid.toRows)
private def box17503_13_gram1571_run16 : Option (Grid 11) := box17503_13_gram1571_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run16_eq : (box17503_13_gram1571_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a94390526052)) = box17503_13_gram1571_run16 := by decide +kernel

private def box17503_13_gram1571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0))).map Grid.toRows)
private def box17503_13_gram1571_run24 : Option (Grid 11) := box17503_13_gram1571_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run24_eq : (box17503_13_gram1571_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0)) = box17503_13_gram1571_run24 := by decide +kernel

private def box17503_13_gram1571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180))).map Grid.toRows)
private def box17503_13_gram1571_run32 : Option (Grid 11) := box17503_13_gram1571_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run32_eq : (box17503_13_gram1571_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180)) = box17503_13_gram1571_run32 := by decide +kernel

private def box17503_13_gram1571_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a9419180))).map Grid.toRows)
private def box17503_13_gram1571_run40 : Option (Grid 11) := box17503_13_gram1571_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run40_eq : (box17503_13_gram1571_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a9419180)) = box17503_13_gram1571_run40 := by decide +kernel

private def box17503_13_gram1571_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a8))).map Grid.toRows)
private def box17503_13_gram1571_run48 : Option (Grid 11) := box17503_13_gram1571_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run48_eq : (box17503_13_gram1571_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a8)) = box17503_13_gram1571_run48 := by decide +kernel

private def box17503_13_gram1571_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4))).map Grid.toRows)
private def box17503_13_gram1571_run56 : Option (Grid 11) := box17503_13_gram1571_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run56_eq : (box17503_13_gram1571_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4)) = box17503_13_gram1571_run56 := by decide +kernel

private def box17503_13_gram1571_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run56.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a2809180))).map Grid.toRows)
private def box17503_13_gram1571_run64 : Option (Grid 11) := box17503_13_gram1571_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run64_eq : (box17503_13_gram1571_run56.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a2809180)) = box17503_13_gram1571_run64 := by decide +kernel

private def box17503_13_gram1571_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run64.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285))).map Grid.toRows)
private def box17503_13_gram1571_run72 : Option (Grid 11) := box17503_13_gram1571_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run72_eq : (box17503_13_gram1571_run64.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285)) = box17503_13_gram1571_run72 := by decide +kernel

private def box17503_13_gram1571_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run72.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a280428091802180))).map Grid.toRows)
private def box17503_13_gram1571_run80 : Option (Grid 11) := box17503_13_gram1571_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run80_eq : (box17503_13_gram1571_run72.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a93294619443818490a280428091802180)) = box17503_13_gram1571_run80 := by decide +kernel

private def box17503_13_gram1571_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run80.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a9))).map Grid.toRows)
private def box17503_13_gram1571_run88 : Option (Grid 11) := box17503_13_gram1571_run88Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run88_eq : (box17503_13_gram1571_run80.bind (run row17503Orientation.signs 8 0xa291a2717261a921a28021306120321082a9)) = box17503_13_gram1571_run88 := by decide +kernel

private def box17503_13_gram1571_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1571_run88.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_13_gram1571_run96 : Option (Grid 11) := box17503_13_gram1571_run96Rows.map Grid.ofRows
private theorem box17503_13_gram1571_run96_eq : (box17503_13_gram1571_run88.bind (run row17503Orientation.signs 1 0xa291)) = box17503_13_gram1571_run96 := by decide +kernel

private theorem box17503_13_gram1571_run : box17503_13_gram1569_right.bind (run row17503Orientation.signs 97 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a891a47183a94387a184a140a1a381a081) = box17503_13_gram1571_run96 :=
  run_from_eq row17503Orientation.signs 8 89 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a891a47183a94387a184a140a1a381a081 box17503_13_gram1571_run0_eq (run_from_eq row17503Orientation.signs 8 81 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a8 box17503_13_gram1571_run8_eq (run_from_eq row17503Orientation.signs 8 73 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a94390526052 box17503_13_gram1571_run16_eq (run_from_eq row17503Orientation.signs 8 65 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0 box17503_13_gram1571_run24_eq (run_from_eq row17503Orientation.signs 8 57 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180 box17503_13_gram1571_run32_eq (run_from_eq row17503Orientation.signs 8 49 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a9419180 box17503_13_gram1571_run40_eq (run_from_eq row17503Orientation.signs 8 41 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a8 box17503_13_gram1571_run48_eq (run_from_eq row17503Orientation.signs 8 33 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4 box17503_13_gram1571_run56_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a2809180 box17503_13_gram1571_run64_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285 box17503_13_gram1571_run72_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a2717261a921a28021306120321082a93294619443818490a280428091802180 box17503_13_gram1571_run80_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a2717261a921a28021306120321082a9 box17503_13_gram1571_run88_eq (box17503_13_gram1571_run96_eq))))))))))))

def box17503_13_gram1571 : Tree 11 := .close 97 0xa291a2717261a921a28021306120321082a93294619443818490a2804280918021802130321064a982a993a842968295a285905292a14251a94182a08490a28091802130321064a995a832a88295a28591a4905292a19081a94182a09180213095a832a88295a28591a4905292a1a941918095a8829591a4905292a19081a9419180321095a891a4a943905292a1908121a0918095a893a8a28591a4a9439052605292a1438182a021a095a893a891a850a891a47183a94387a184a140a1a381a081
private theorem box17503_13_gram1571_checked : box17503_13_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1569_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1571_run (by decide +kernel)

def box17503_13_gram1569 : Tree 11 := .split 18 0xa28582a0a28582a0954354a14381a251215053a851a850a884a1a3819381a08190818031 1 10 (144535717181143) box17503_13_gram1570 box17503_13_gram1571
private theorem box17503_13_gram1569_checked : box17503_13_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1568_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1569_run box17503_13_gram1569_left_eq box17503_13_gram1569_right_eq box17503_13_gram1570_checked box17503_13_gram1571_checked

private def box17503_13_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1568_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a850a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1572_run0 : Option (Grid 11) := box17503_13_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1572_run0_eq : (box17503_13_gram1568_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a850a1a3814381a08184318031)) = box17503_13_gram1572_run0 := by decide +kernel

private def box17503_13_gram1572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1572_run0.bind (run row17503Orientation.signs 4 0x954354a1938153a8))).map Grid.toRows)
private def box17503_13_gram1572_run8 : Option (Grid 11) := box17503_13_gram1572_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1572_run8_eq : (box17503_13_gram1572_run0.bind (run row17503Orientation.signs 4 0x954354a1938153a8)) = box17503_13_gram1572_run8 := by decide +kernel

private theorem box17503_13_gram1572_run : box17503_13_gram1568_right.bind (run row17503Orientation.signs 12 0x954354a1938153a891a851a850a1a3814381a08184318031) = box17503_13_gram1572_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a1938153a891a851a850a1a3814381a08184318031 box17503_13_gram1572_run0_eq (box17503_13_gram1572_run8_eq)

private def box17503_13_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1572_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1572_left : Option (Grid 11) := box17503_13_gram1572_leftRows.map Grid.ofRows
private theorem box17503_13_gram1572_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1572_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1572_left := by decide +kernel

private def box17503_13_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1572_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1572_right : Option (Grid 11) := box17503_13_gram1572_rightRows.map Grid.ofRows
private theorem box17503_13_gram1572_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1572_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1572_right := by decide +kernel

private def box17503_13_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1572_left.bind (run row17503Orientation.signs 5 0x4381a25151a884a1a081))).map Grid.toRows)
private def box17503_13_gram1573_run0 : Option (Grid 11) := box17503_13_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1573_run0_eq : (box17503_13_gram1572_left.bind (run row17503Orientation.signs 5 0x4381a25151a884a1a081)) = box17503_13_gram1573_run0 := by decide +kernel

private theorem box17503_13_gram1573_run : box17503_13_gram1572_left.bind (run row17503Orientation.signs 5 0x4381a25151a884a1a081) = box17503_13_gram1573_run0 :=
  box17503_13_gram1573_run0_eq

private def box17503_13_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1573_run0 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1573_left : Option (Grid 11) := box17503_13_gram1573_leftRows.map Grid.ofRows
private theorem box17503_13_gram1573_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1573_run0 0 0 8 10 (-82646686433209) false = box17503_13_gram1573_left := by decide +kernel

private def box17503_13_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1573_run0 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1573_right : Option (Grid 11) := box17503_13_gram1573_rightRows.map Grid.ofRows
private theorem box17503_13_gram1573_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1573_run0 0 0 8 10 (-82646686433209) true = box17503_13_gram1573_right := by decide +kernel

private def box17503_13_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1573_left.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1574_run0 : Option (Grid 11) := box17503_13_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run0_eq : (box17503_13_gram1573_left.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183a94387a184a140a1a381a081a25121a0)) = box17503_13_gram1574_run0 := by decide +kernel

private def box17503_13_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run0.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183))).map Grid.toRows)
private def box17503_13_gram1574_run8 : Option (Grid 11) := box17503_13_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run8_eq : (box17503_13_gram1574_run0.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183)) = box17503_13_gram1574_run8 := by decide +kernel

private def box17503_13_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run8.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a251))).map Grid.toRows)
private def box17503_13_gram1574_run16 : Option (Grid 11) := box17503_13_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run16_eq : (box17503_13_gram1574_run8.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a251)) = box17503_13_gram1574_run16 := by decide +kernel

private def box17503_13_gram1574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run16.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a943))).map Grid.toRows)
private def box17503_13_gram1574_run24 : Option (Grid 11) := box17503_13_gram1574_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run24_eq : (box17503_13_gram1574_run16.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a943)) = box17503_13_gram1574_run24 := by decide +kernel

private def box17503_13_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run24.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a2516480))).map Grid.toRows)
private def box17503_13_gram1574_run32 : Option (Grid 11) := box17503_13_gram1574_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run32_eq : (box17503_13_gram1574_run24.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a2516480)) = box17503_13_gram1574_run32 := by decide +kernel

private def box17503_13_gram1574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run32.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a8))).map Grid.toRows)
private def box17503_13_gram1574_run40 : Option (Grid 11) := box17503_13_gram1574_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run40_eq : (box17503_13_gram1574_run32.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a165717261a2517251652121306120321032a8)) = box17503_13_gram1574_run40 := by decide +kernel

private def box17503_13_gram1574_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run40.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a16571))).map Grid.toRows)
private def box17503_13_gram1574_run48 : Option (Grid 11) := box17503_13_gram1574_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run48_eq : (box17503_13_gram1574_run40.bind (run row17503Orientation.signs 8 0x217661946453637291729762615292a16571)) = box17503_13_gram1574_run48 := by decide +kernel

private def box17503_13_gram1574_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1574_run48.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_13_gram1574_run56 : Option (Grid 11) := box17503_13_gram1574_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1574_run56_eq : (box17503_13_gram1574_run48.bind (run row17503Orientation.signs 1 0x2176)) = box17503_13_gram1574_run56 := by decide +kernel

private theorem box17503_13_gram1574_run : box17503_13_gram1573_left.bind (run row17503Orientation.signs 57 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183a94387a184a140a1a381a081a25121a0) = box17503_13_gram1574_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183a94387a184a140a1a381a081a25121a0 box17503_13_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183 box17503_13_gram1574_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a251 box17503_13_gram1574_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a943 box17503_13_gram1574_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a2516480 box17503_13_gram1574_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x217661946453637291729762615292a165717261a2517251652121306120321032a8 box17503_13_gram1574_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x217661946453637291729762615292a16571 box17503_13_gram1574_run48_eq (box17503_13_gram1574_run56_eq)))))))

def box17503_13_gram1574 : Tree 11 := .close 57 0x217661946453637291729762615292a165717261a2517251652121306120321032a882a58295a285619471836052a25164802130321095a832a887a582a58295a9435043605275a154a192a193814381a25121a095a853a891a851a850a886a77183a94387a184a140a1a381a081a25121a0
private theorem box17503_13_gram1574_checked : box17503_13_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1573_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1574_run (by decide +kernel)

private def box17503_13_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1573_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8a943504384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1575_run0 : Option (Grid 11) := box17503_13_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1575_run0_eq : (box17503_13_gram1573_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8a943504384a140a1a381a081a25121a0)) = box17503_13_gram1575_run0 := by decide +kernel

private def box17503_13_gram1575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1575_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8))).map Grid.toRows)
private def box17503_13_gram1575_run8 : Option (Grid 11) := box17503_13_gram1575_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1575_run8_eq : (box17503_13_gram1575_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8)) = box17503_13_gram1575_run8 := by decide +kernel

private def box17503_13_gram1575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1575_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285))).map Grid.toRows)
private def box17503_13_gram1575_run16 : Option (Grid 11) := box17503_13_gram1575_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1575_run16_eq : (box17503_13_gram1575_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285)) = box17503_13_gram1575_run16 := by decide +kernel

private def box17503_13_gram1575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1575_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a2859052))).map Grid.toRows)
private def box17503_13_gram1575_run24 : Option (Grid 11) := box17503_13_gram1575_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1575_run24_eq : (box17503_13_gram1575_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502191802130321032a8509882a58295a2859052)) = box17503_13_gram1575_run24 := by decide +kernel

private def box17503_13_gram1575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1575_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150219180))).map Grid.toRows)
private def box17503_13_gram1575_run32 : Option (Grid 11) := box17503_13_gram1575_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1575_run32_eq : (box17503_13_gram1575_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150219180)) = box17503_13_gram1575_run32 := by decide +kernel

private def box17503_13_gram1575_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1575_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1575_run40 : Option (Grid 11) := box17503_13_gram1575_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1575_run40_eq : (box17503_13_gram1575_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1575_run40 := by decide +kernel

private theorem box17503_13_gram1575_run : box17503_13_gram1573_right.bind (run row17503Orientation.signs 41 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8a943504384a140a1a381a081a25121a0) = box17503_13_gram1575_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8a943504384a140a1a381a081a25121a0 box17503_13_gram1575_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8 box17503_13_gram1575_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285 box17503_13_gram1575_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x80944093905292a14381a251a941502191802130321032a8509882a58295a2859052 box17503_13_gram1575_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905292a14381a251a94150219180 box17503_13_gram1575_run32_eq (box17503_13_gram1575_run40_eq)))))

def box17503_13_gram1575 : Tree 11 := .close 41 0x80944093905292a14381a251a941502191802130321032a8509882a58295a285905292a1a2512130321095a832a882959285a9439081a25182a021a095a893a851a8a943504384a140a1a381a081a25121a0
private theorem box17503_13_gram1575_checked : box17503_13_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1573_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1575_run (by decide +kernel)

def box17503_13_gram1573 : Tree 11 := .split 5 0x4381a25151a884a1a081 8 10 (-82646686433209) box17503_13_gram1574 box17503_13_gram1575
private theorem box17503_13_gram1573_checked : box17503_13_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1572_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1573_run box17503_13_gram1573_left_eq box17503_13_gram1573_right_eq box17503_13_gram1574_checked box17503_13_gram1575_checked

private def box17503_13_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1572_right.bind (run row17503Orientation.signs 8 0xa251215095a891a451a454a1a94191a451a491a851a850a8a081a941a031))).map Grid.toRows)
private def box17503_13_gram1576_run0 : Option (Grid 11) := box17503_13_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1576_run0_eq : (box17503_13_gram1572_right.bind (run row17503Orientation.signs 8 0xa251215095a891a451a454a1a94191a451a491a851a850a8a081a941a031)) = box17503_13_gram1576_run0 := by decide +kernel

private def box17503_13_gram1576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1576_run0.bind (run row17503Orientation.signs 7 0xa251215095a891a451a454a1a941))).map Grid.toRows)
private def box17503_13_gram1576_run8 : Option (Grid 11) := box17503_13_gram1576_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1576_run8_eq : (box17503_13_gram1576_run0.bind (run row17503Orientation.signs 7 0xa251215095a891a451a454a1a941)) = box17503_13_gram1576_run8 := by decide +kernel

private theorem box17503_13_gram1576_run : box17503_13_gram1572_right.bind (run row17503Orientation.signs 15 0xa251215095a891a451a454a1a94191a451a491a851a850a8a081a941a031) = box17503_13_gram1576_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa251215095a891a451a454a1a94191a451a491a851a850a8a081a941a031 box17503_13_gram1576_run0_eq (box17503_13_gram1576_run8_eq)

private def box17503_13_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1576_run8 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1576_left : Option (Grid 11) := box17503_13_gram1576_leftRows.map Grid.ofRows
private theorem box17503_13_gram1576_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1576_run8 0 0 8 10 (-82646686433209) false = box17503_13_gram1576_left := by decide +kernel

private def box17503_13_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1576_run8 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1576_right : Option (Grid 11) := box17503_13_gram1576_rightRows.map Grid.ofRows
private theorem box17503_13_gram1576_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1576_run8 0 0 8 10 (-82646686433209) true = box17503_13_gram1576_right := by decide +kernel

private def box17503_13_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1576_left.bind (run row17503Orientation.signs 8 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941215095a853a891a851a850a8a381a081))).map Grid.toRows)
private def box17503_13_gram1577_run0 : Option (Grid 11) := box17503_13_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1577_run0_eq : (box17503_13_gram1576_left.bind (run row17503Orientation.signs 8 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941215095a853a891a851a850a8a381a081)) = box17503_13_gram1577_run0 := by decide +kernel

private def box17503_13_gram1577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1577_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941))).map Grid.toRows)
private def box17503_13_gram1577_run8 : Option (Grid 11) := box17503_13_gram1577_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1577_run8_eq : (box17503_13_gram1577_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941)) = box17503_13_gram1577_run8 := by decide +kernel

private def box17503_13_gram1577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1577_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a882a58295a28591a4905292a1a25150212130))).map Grid.toRows)
private def box17503_13_gram1577_run16 : Option (Grid 11) := box17503_13_gram1577_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1577_run16_eq : (box17503_13_gram1577_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a882a58295a28591a4905292a1a25150212130)) = box17503_13_gram1577_run16 := by decide +kernel

private def box17503_13_gram1577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1577_run16.bind (run row17503Orientation.signs 6 0xa92191802130321032a882a5))).map Grid.toRows)
private def box17503_13_gram1577_run24 : Option (Grid 11) := box17503_13_gram1577_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1577_run24_eq : (box17503_13_gram1577_run16.bind (run row17503Orientation.signs 6 0xa92191802130321032a882a5)) = box17503_13_gram1577_run24 := by decide +kernel

private theorem box17503_13_gram1577_run : box17503_13_gram1576_left.bind (run row17503Orientation.signs 30 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941215095a853a891a851a850a8a381a081) = box17503_13_gram1577_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941215095a853a891a851a850a8a381a081 box17503_13_gram1577_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941 box17503_13_gram1577_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa92191802130321032a882a58295a28591a4905292a1a25150212130 box17503_13_gram1577_run16_eq (box17503_13_gram1577_run24_eq)))

def box17503_13_gram1577 : Tree 11 := .close 30 0xa92191802130321032a882a58295a28591a4905292a1a25150212130321095a88295329592a19381a251a941215095a853a891a851a850a8a381a081
private theorem box17503_13_gram1577_checked : box17503_13_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1576_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1577_run (by decide +kernel)

private def box17503_13_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1576_right.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a893a851a850a8829584a192a1a381a081))).map Grid.toRows)
private def box17503_13_gram1578_run0 : Option (Grid 11) := box17503_13_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1578_run0_eq : (box17503_13_gram1576_right.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a893a851a850a8829584a192a1a381a081)) = box17503_13_gram1578_run0 := by decide +kernel

private def box17503_13_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1578_run0.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a8))).map Grid.toRows)
private def box17503_13_gram1578_run8 : Option (Grid 11) := box17503_13_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1578_run8_eq : (box17503_13_gram1578_run0.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a8)) = box17503_13_gram1578_run8 := by decide +kernel

private def box17503_13_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1578_run8.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a285))).map Grid.toRows)
private def box17503_13_gram1578_run16 : Option (Grid 11) := box17503_13_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1578_run16_eq : (box17503_13_gram1578_run8.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a285)) = box17503_13_gram1578_run16 := by decide +kernel

private def box17503_13_gram1578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1578_run16.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a251))).map Grid.toRows)
private def box17503_13_gram1578_run24 : Option (Grid 11) := box17503_13_gram1578_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1578_run24_eq : (box17503_13_gram1578_run16.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a251)) = box17503_13_gram1578_run24 := by decide +kernel

private def box17503_13_gram1578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1578_run24.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a8))).map Grid.toRows)
private def box17503_13_gram1578_run32 : Option (Grid 11) := box17503_13_gram1578_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1578_run32_eq : (box17503_13_gram1578_run24.bind (run row17503Orientation.signs 8 0xa291a251a941923191802130321093a832a8)) = box17503_13_gram1578_run32 := by decide +kernel

private def box17503_13_gram1578_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1578_run32.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_13_gram1578_run40 : Option (Grid 11) := box17503_13_gram1578_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1578_run40_eq : (box17503_13_gram1578_run32.bind (run row17503Orientation.signs 1 0xa291)) = box17503_13_gram1578_run40 := by decide +kernel

private theorem box17503_13_gram1578_run : box17503_13_gram1576_right.bind (run row17503Orientation.signs 41 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a893a851a850a8829584a192a1a381a081) = box17503_13_gram1578_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a893a851a850a8829584a192a1a381a081 box17503_13_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a8 box17503_13_gram1578_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a285 box17503_13_gram1578_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a251 box17503_13_gram1578_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a251a941923191802130321093a832a8 box17503_13_gram1578_run32_eq (box17503_13_gram1578_run40_eq)))))

def box17503_13_gram1578 : Tree 11 := .close 41 0xa291a251a941923191802130321093a832a882a58295a28591a4905292a19081a25150212130321095a832a882a58295a28551a4a94354a192a14381a251215095a893a851a850a8829584a192a1a381a081
private theorem box17503_13_gram1578_checked : box17503_13_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1576_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1578_run (by decide +kernel)

def box17503_13_gram1576 : Tree 11 := .split 15 0xa251215095a891a451a454a1a94191a451a491a851a850a8a081a941a031 8 10 (-82646686433209) box17503_13_gram1577 box17503_13_gram1578
private theorem box17503_13_gram1576_checked : box17503_13_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1572_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1576_run box17503_13_gram1576_left_eq box17503_13_gram1576_right_eq box17503_13_gram1577_checked box17503_13_gram1578_checked

def box17503_13_gram1572 : Tree 11 := .split 12 0x954354a1938153a891a851a850a1a3814381a08184318031 1 10 (144535717181143) box17503_13_gram1573 box17503_13_gram1576
private theorem box17503_13_gram1572_checked : box17503_13_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1568_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1572_run box17503_13_gram1572_left_eq box17503_13_gram1572_right_eq box17503_13_gram1573_checked box17503_13_gram1576_checked

def box17503_13_gram1568 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164169362333132) box17503_13_gram1569 box17503_13_gram1572
private theorem box17503_13_gram1568_checked : box17503_13_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1558_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1568_run box17503_13_gram1568_left_eq box17503_13_gram1568_right_eq box17503_13_gram1569_checked box17503_13_gram1572_checked

def box17503_13_gram1558 : Tree 11 := .split 4 0x938191a451a4a031 8 10 (-88835589508002) box17503_13_gram1559 box17503_13_gram1568
theorem box17503_13_gram1558_checked : box17503_13_gram1558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1532_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1558_run box17503_13_gram1558_left_eq box17503_13_gram1558_right_eq box17503_13_gram1559_checked box17503_13_gram1568_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
