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
private def box17503_15_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2276_left.bind (run row17503Orientation.signs 3 0x9041918484a1))).map Grid.toRows)
private def box17503_15_gram2277_run0 : Option (Grid 11) := box17503_15_gram2277_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2277_run0_eq : (box17503_15_gram2276_left.bind (run row17503Orientation.signs 3 0x9041918484a1)) = box17503_15_gram2277_run0 := by decide +kernel

private theorem box17503_15_gram2277_run : box17503_15_gram2276_left.bind (run row17503Orientation.signs 3 0x9041918484a1) = box17503_15_gram2277_run0 :=
  box17503_15_gram2277_run0_eq

private def box17503_15_gram2277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2277_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2277_left : Option (Grid 11) := box17503_15_gram2277_leftRows.map Grid.ofRows
private theorem box17503_15_gram2277_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2277_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2277_left := by decide +kernel

private def box17503_15_gram2277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2277_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2277_right : Option (Grid 11) := box17503_15_gram2277_rightRows.map Grid.ofRows
private theorem box17503_15_gram2277_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2277_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2277_right := by decide +kernel

private def box17503_15_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2277_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2278_run0 : Option (Grid 11) := box17503_15_gram2278_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2278_run0_eq : (box17503_15_gram2277_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2278_run0 := by decide +kernel

private theorem box17503_15_gram2278_run : box17503_15_gram2277_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram2278_run0 :=
  box17503_15_gram2278_run0_eq

private def box17503_15_gram2278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2278_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2278_left : Option (Grid 11) := box17503_15_gram2278_leftRows.map Grid.ofRows
private theorem box17503_15_gram2278_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2278_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2278_left := by decide +kernel

private def box17503_15_gram2278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2278_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2278_right : Option (Grid 11) := box17503_15_gram2278_rightRows.map Grid.ofRows
private theorem box17503_15_gram2278_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2278_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2278_right := by decide +kernel

private def box17503_15_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2278_left.bind (run row17503Orientation.signs 6 0x87a151a887a3a381a0818031))).map Grid.toRows)
private def box17503_15_gram2279_run0 : Option (Grid 11) := box17503_15_gram2279_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2279_run0_eq : (box17503_15_gram2278_left.bind (run row17503Orientation.signs 6 0x87a151a887a3a381a0818031)) = box17503_15_gram2279_run0 := by decide +kernel

private theorem box17503_15_gram2279_run : box17503_15_gram2278_left.bind (run row17503Orientation.signs 6 0x87a151a887a3a381a0818031) = box17503_15_gram2279_run0 :=
  box17503_15_gram2279_run0_eq

private def box17503_15_gram2279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2279_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2279_left : Option (Grid 11) := box17503_15_gram2279_leftRows.map Grid.ofRows
private theorem box17503_15_gram2279_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2279_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2279_left := by decide +kernel

private def box17503_15_gram2279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2279_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2279_right : Option (Grid 11) := box17503_15_gram2279_rightRows.map Grid.ofRows
private theorem box17503_15_gram2279_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2279_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2279_right := by decide +kernel

private def box17503_15_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2279_left.bind (run row17503Orientation.signs 8 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a870a8918487a184a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2280_run0 : Option (Grid 11) := box17503_15_gram2280_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2280_run0_eq : (box17503_15_gram2279_left.bind (run row17503Orientation.signs 8 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a870a8918487a184a140a1a381a081a251)) = box17503_15_gram2280_run0 := by decide +kernel

private def box17503_15_gram2280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2280_run0.bind (run row17503Orientation.signs 8 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a8))).map Grid.toRows)
private def box17503_15_gram2280_run8 : Option (Grid 11) := box17503_15_gram2280_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2280_run8_eq : (box17503_15_gram2280_run0.bind (run row17503Orientation.signs 8 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a8)) = box17503_15_gram2280_run8 := by decide +kernel

private def box17503_15_gram2280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2280_run8.bind (run row17503Orientation.signs 8 0x8094906260727296923132a02130328597819381a25182a02130328591839381a251))).map Grid.toRows)
private def box17503_15_gram2280_run16 : Option (Grid 11) := box17503_15_gram2280_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2280_run16_eq : (box17503_15_gram2280_run8.bind (run row17503Orientation.signs 8 0x8094906260727296923132a02130328597819381a25182a02130328591839381a251)) = box17503_15_gram2280_run16 := by decide +kernel

private def box17503_15_gram2280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2280_run16.bind (run row17503Orientation.signs 8 0x8094906260727296923132a0213032859781))).map Grid.toRows)
private def box17503_15_gram2280_run24 : Option (Grid 11) := box17503_15_gram2280_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2280_run24_eq : (box17503_15_gram2280_run16.bind (run row17503Orientation.signs 8 0x8094906260727296923132a0213032859781)) = box17503_15_gram2280_run24 := by decide +kernel

private def box17503_15_gram2280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2280_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram2280_run32 : Option (Grid 11) := box17503_15_gram2280_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2280_run32_eq : (box17503_15_gram2280_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram2280_run32 := by decide +kernel

private theorem box17503_15_gram2280_run : box17503_15_gram2279_left.bind (run row17503Orientation.signs 33 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a870a8918487a184a140a1a381a081a251) = box17503_15_gram2280_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a870a8918487a184a140a1a381a081a251 box17503_15_gram2280_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a8 box17503_15_gram2280_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906260727296923132a02130328597819381a25182a02130328591839381a251 box17503_15_gram2280_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906260727296923132a0213032859781 box17503_15_gram2280_run24_eq (box17503_15_gram2280_run32_eq))))

def box17503_15_gram2280 : Tree 11 := .close 33 0x8094906260727296923132a02130328597819381a25182a02130328591839381a25182a021303285a25182a053a871a851a870a8918487a184a140a1a381a081a251
private theorem box17503_15_gram2280_checked : box17503_15_gram2280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2279_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2280_run (by decide +kernel)

private def box17503_15_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2279_right.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a25121309184325493814381425184a053a851a884a154a140a1a381a041))).map Grid.toRows)
private def box17503_15_gram2281_run0 : Option (Grid 11) := box17503_15_gram2281_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2281_run0_eq : (box17503_15_gram2279_right.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a25121309184325493814381425184a053a851a884a154a140a1a381a041)) = box17503_15_gram2281_run0 := by decide +kernel

private def box17503_15_gram2281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2281_run0.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a251213091843254938143814251))).map Grid.toRows)
private def box17503_15_gram2281_run8 : Option (Grid 11) := box17503_15_gram2281_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2281_run8_eq : (box17503_15_gram2281_run0.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a251213091843254938143814251)) = box17503_15_gram2281_run8 := by decide +kernel

private def box17503_15_gram2281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2281_run8.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8))).map Grid.toRows)
private def box17503_15_gram2281_run16 : Option (Grid 11) := box17503_15_gram2281_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2281_run16_eq : (box17503_15_gram2281_run8.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8)) = box17503_15_gram2281_run16 := by decide +kernel

private def box17503_15_gram2281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2281_run16.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a25121303285))).map Grid.toRows)
private def box17503_15_gram2281_run24 : Option (Grid 11) := box17503_15_gram2281_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2281_run24_eq : (box17503_15_gram2281_run16.bind (run row17503Orientation.signs 8 0xa251213032a0a251213032a0a25121303285)) = box17503_15_gram2281_run24 := by decide +kernel

private def box17503_15_gram2281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2281_run24.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram2281_run32 : Option (Grid 11) := box17503_15_gram2281_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2281_run32_eq : (box17503_15_gram2281_run24.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram2281_run32 := by decide +kernel

private theorem box17503_15_gram2281_run : box17503_15_gram2279_right.bind (run row17503Orientation.signs 33 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a25121309184325493814381425184a053a851a884a154a140a1a381a041) = box17503_15_gram2281_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a25121309184325493814381425184a053a851a884a154a140a1a381a041 box17503_15_gram2281_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a251213091843254938143814251 box17503_15_gram2281_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8 box17503_15_gram2281_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa251213032a0a251213032a0a25121303285 box17503_15_gram2281_run24_eq (box17503_15_gram2281_run32_eq))))

private def box17503_15_gram2281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2281_run32 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2281_left : Option (Grid 11) := box17503_15_gram2281_leftRows.map Grid.ofRows
private theorem box17503_15_gram2281_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2281_run32 0 0 8 10 (-23055288560168) false = box17503_15_gram2281_left := by decide +kernel

private def box17503_15_gram2281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2281_run32 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2281_right : Option (Grid 11) := box17503_15_gram2281_rightRows.map Grid.ofRows
private theorem box17503_15_gram2281_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2281_run32 0 0 8 10 (-23055288560168) true = box17503_15_gram2281_right := by decide +kernel

private def box17503_15_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2281_left.bind (run row17503Orientation.signs 8 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a285918487a3a943a981a381438184a082a032a0))).map Grid.toRows)
private def box17503_15_gram2282_run0 : Option (Grid 11) := box17503_15_gram2282_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2282_run0_eq : (box17503_15_gram2281_left.bind (run row17503Orientation.signs 8 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a285918487a3a943a981a381438184a082a032a0)) = box17503_15_gram2282_run0 := by decide +kernel

private def box17503_15_gram2282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2282_run0.bind (run row17503Orientation.signs 8 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram2282_run8 : Option (Grid 11) := box17503_15_gram2282_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2282_run8_eq : (box17503_15_gram2282_run0.bind (run row17503Orientation.signs 8 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a2859184)) = box17503_15_gram2282_run8 := by decide +kernel

private def box17503_15_gram2282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2282_run8.bind (run row17503Orientation.signs 8 0x80949062923184a02130607293a87296a981978140519231))).map Grid.toRows)
private def box17503_15_gram2282_run16 : Option (Grid 11) := box17503_15_gram2282_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2282_run16_eq : (box17503_15_gram2282_run8.bind (run row17503Orientation.signs 8 0x80949062923184a02130607293a87296a981978140519231)) = box17503_15_gram2282_run16 := by decide +kernel

private def box17503_15_gram2282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2282_run16.bind (run row17503Orientation.signs 4 0x80949062923184a0))).map Grid.toRows)
private def box17503_15_gram2282_run24 : Option (Grid 11) := box17503_15_gram2282_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2282_run24_eq : (box17503_15_gram2282_run16.bind (run row17503Orientation.signs 4 0x80949062923184a0)) = box17503_15_gram2282_run24 := by decide +kernel

private theorem box17503_15_gram2282_run : box17503_15_gram2281_left.bind (run row17503Orientation.signs 28 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a285918487a3a943a981a381438184a082a032a0) = box17503_15_gram2282_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a285918487a3a943a981a381438184a082a032a0 box17503_15_gram2282_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a2859184 box17503_15_gram2282_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80949062923184a02130607293a87296a981978140519231 box17503_15_gram2282_run16_eq (box17503_15_gram2282_run24_eq)))

def box17503_15_gram2282 : Tree 11 := .close 28 0x80949062923184a02130607293a87296a98197814051923132a0213093a851a870a850a8a285918487a3a943a981a381438184a082a032a0
private theorem box17503_15_gram2282_checked : box17503_15_gram2282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2281_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2282_run (by decide +kernel)

private def box17503_15_gram2283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2281_right.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a850a87296a28587a184a1a081923132a0))).map Grid.toRows)
private def box17503_15_gram2283_run0 : Option (Grid 11) := box17503_15_gram2283_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2283_run0_eq : (box17503_15_gram2281_right.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a850a87296a28587a184a1a081923132a0)) = box17503_15_gram2283_run0 := by decide +kernel

private def box17503_15_gram2283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2283_run0.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a8))).map Grid.toRows)
private def box17503_15_gram2283_run8 : Option (Grid 11) := box17503_15_gram2283_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2283_run8_eq : (box17503_15_gram2283_run0.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a8)) = box17503_15_gram2283_run8 := by decide +kernel

private def box17503_15_gram2283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2283_run8.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251))).map Grid.toRows)
private def box17503_15_gram2283_run16 : Option (Grid 11) := box17503_15_gram2283_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2283_run16_eq : (box17503_15_gram2283_run8.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251)) = box17503_15_gram2283_run16 := by decide +kernel

private def box17503_15_gram2283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2283_run16.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a021306120))).map Grid.toRows)
private def box17503_15_gram2283_run24 : Option (Grid 11) := box17503_15_gram2283_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2283_run24_eq : (box17503_15_gram2283_run16.bind (run row17503Orientation.signs 8 0x8094906260514051923184a032a021306120)) = box17503_15_gram2283_run24 := by decide +kernel

private def box17503_15_gram2283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2283_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram2283_run32 : Option (Grid 11) := box17503_15_gram2283_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2283_run32_eq : (box17503_15_gram2283_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram2283_run32 := by decide +kernel

private theorem box17503_15_gram2283_run : box17503_15_gram2281_right.bind (run row17503Orientation.signs 33 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a850a87296a28587a184a1a081923132a0) = box17503_15_gram2283_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a850a87296a28587a184a1a081923132a0 box17503_15_gram2283_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a8 box17503_15_gram2283_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251 box17503_15_gram2283_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906260514051923184a032a021306120 box17503_15_gram2283_run24_eq (box17503_15_gram2283_run32_eq))))

def box17503_15_gram2283 : Tree 11 := .close 33 0x8094906260514051923184a032a02130612093a8619891846054607254a16571a251405184a032a021a0612075a851a870a850a87296a28587a184a1a081923132a0
private theorem box17503_15_gram2283_checked : box17503_15_gram2283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2281_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2283_run (by decide +kernel)

def box17503_15_gram2281 : Tree 11 := .split 33 0xa251213032a0a251213032a0a2512130328582a09781a25121303285918382a093a8a981a25121309184325493814381425184a053a851a884a154a140a1a381a041 8 10 (-23055288560168) box17503_15_gram2282 box17503_15_gram2283
private theorem box17503_15_gram2281_checked : box17503_15_gram2281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2279_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2281_run box17503_15_gram2281_left_eq box17503_15_gram2281_right_eq box17503_15_gram2282_checked box17503_15_gram2283_checked

def box17503_15_gram2279 : Tree 11 := .split 6 0x87a151a887a3a381a0818031 1 10 (133563052548788) box17503_15_gram2280 box17503_15_gram2281
private theorem box17503_15_gram2279_checked : box17503_15_gram2279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2278_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2279_run box17503_15_gram2279_left_eq box17503_15_gram2279_right_eq box17503_15_gram2280_checked box17503_15_gram2281_checked

private def box17503_15_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2278_right.bind (run row17503Orientation.signs 4 0x87a3a38193818031))).map Grid.toRows)
private def box17503_15_gram2284_run0 : Option (Grid 11) := box17503_15_gram2284_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2284_run0_eq : (box17503_15_gram2278_right.bind (run row17503Orientation.signs 4 0x87a3a38193818031)) = box17503_15_gram2284_run0 := by decide +kernel

private theorem box17503_15_gram2284_run : box17503_15_gram2278_right.bind (run row17503Orientation.signs 4 0x87a3a38193818031) = box17503_15_gram2284_run0 :=
  box17503_15_gram2284_run0_eq

private def box17503_15_gram2284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2284_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2284_left : Option (Grid 11) := box17503_15_gram2284_leftRows.map Grid.ofRows
private theorem box17503_15_gram2284_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2284_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2284_left := by decide +kernel

private def box17503_15_gram2284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2284_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2284_right : Option (Grid 11) := box17503_15_gram2284_rightRows.map Grid.ofRows
private theorem box17503_15_gram2284_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2284_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2284_right := by decide +kernel

private def box17503_15_gram2285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2284_left.bind (run row17503Orientation.signs 8 0x93a832544251a9412130325491834251213093a832544251a94154a19781438153a851a89184918387a184a1a381))).map Grid.toRows)
private def box17503_15_gram2285_run0 : Option (Grid 11) := box17503_15_gram2285_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2285_run0_eq : (box17503_15_gram2284_left.bind (run row17503Orientation.signs 8 0x93a832544251a9412130325491834251213093a832544251a94154a19781438153a851a89184918387a184a1a381)) = box17503_15_gram2285_run0 := by decide +kernel

private def box17503_15_gram2285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2285_run0.bind (run row17503Orientation.signs 8 0x93a832544251a9412130325491834251213093a832544251a94154a19781))).map Grid.toRows)
private def box17503_15_gram2285_run8 : Option (Grid 11) := box17503_15_gram2285_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2285_run8_eq : (box17503_15_gram2285_run0.bind (run row17503Orientation.signs 8 0x93a832544251a9412130325491834251213093a832544251a94154a19781)) = box17503_15_gram2285_run8 := by decide +kernel

private def box17503_15_gram2285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2285_run8.bind (run row17503Orientation.signs 7 0x93a832544251a941213032549183))).map Grid.toRows)
private def box17503_15_gram2285_run16 : Option (Grid 11) := box17503_15_gram2285_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2285_run16_eq : (box17503_15_gram2285_run8.bind (run row17503Orientation.signs 7 0x93a832544251a941213032549183)) = box17503_15_gram2285_run16 := by decide +kernel

private theorem box17503_15_gram2285_run : box17503_15_gram2284_left.bind (run row17503Orientation.signs 23 0x93a832544251a9412130325491834251213093a832544251a94154a19781438153a851a89184918387a184a1a381) = box17503_15_gram2285_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a832544251a9412130325491834251213093a832544251a94154a19781438153a851a89184918387a184a1a381 box17503_15_gram2285_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a832544251a9412130325491834251213093a832544251a94154a19781 box17503_15_gram2285_run8_eq (box17503_15_gram2285_run16_eq))

private def box17503_15_gram2285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2285_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2285_left : Option (Grid 11) := box17503_15_gram2285_leftRows.map Grid.ofRows
private theorem box17503_15_gram2285_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2285_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2285_left := by decide +kernel

private def box17503_15_gram2285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2285_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2285_right : Option (Grid 11) := box17503_15_gram2285_rightRows.map Grid.ofRows
private theorem box17503_15_gram2285_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2285_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2285_right := by decide +kernel

private def box17503_15_gram2286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2285_left.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8a2859184918384a140a1a381a0812130))).map Grid.toRows)
private def box17503_15_gram2286_run0 : Option (Grid 11) := box17503_15_gram2286_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2286_run0_eq : (box17503_15_gram2285_left.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8a2859184918384a140a1a381a0812130)) = box17503_15_gram2286_run0 := by decide +kernel

private def box17503_15_gram2286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2286_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram2286_run8 : Option (Grid 11) := box17503_15_gram2286_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2286_run8_eq : (box17503_15_gram2286_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8)) = box17503_15_gram2286_run8 := by decide +kernel

private def box17503_15_gram2286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2286_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a1))).map Grid.toRows)
private def box17503_15_gram2286_run16 : Option (Grid 11) := box17503_15_gram2286_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2286_run16_eq : (box17503_15_gram2286_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a1)) = box17503_15_gram2286_run16 := by decide +kernel

private def box17503_15_gram2286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2286_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a07296))).map Grid.toRows)
private def box17503_15_gram2286_run24 : Option (Grid 11) := box17503_15_gram2286_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2286_run24_eq : (box17503_15_gram2286_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a07296)) = box17503_15_gram2286_run24 := by decide +kernel

private def box17503_15_gram2286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2286_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940))).map Grid.toRows)
private def box17503_15_gram2286_run32 : Option (Grid 11) := box17503_15_gram2286_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2286_run32_eq : (box17503_15_gram2286_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a041a9809580a940)) = box17503_15_gram2286_run32 := by decide +kernel

private theorem box17503_15_gram2286_run : box17503_15_gram2285_left.bind (run row17503Orientation.signs 40 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8a2859184918384a140a1a381a0812130) = box17503_15_gram2286_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8a2859184918384a140a1a381a0812130 box17503_15_gram2286_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8 box17503_15_gram2286_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a1 box17503_15_gram2286_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a150a19251a041a9809580a940954090a8409890629285607282a07296 box17503_15_gram2286_run24_eq (box17503_15_gram2286_run32_eq))))

def box17503_15_gram2286 : Tree 11 := .close 40 0x905290a150a19251a041a9809580a940954090a8409890629285607282a072969285a25182a0213097a83254954354a14381a2514251a94153a851a870a850a8a2859184918384a140a1a381a0812130
private theorem box17503_15_gram2286_checked : box17503_15_gram2286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2285_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2286_run (by decide +kernel)

private def box17503_15_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2285_right.bind (run row17503Orientation.signs 8 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a850a8918487a184a1a381a08121306120))).map Grid.toRows)
private def box17503_15_gram2287_run0 : Option (Grid 11) := box17503_15_gram2287_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2287_run0_eq : (box17503_15_gram2285_right.bind (run row17503Orientation.signs 8 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a850a8918487a184a1a381a08121306120)) = box17503_15_gram2287_run0 := by decide +kernel

private def box17503_15_gram2287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2287_run0.bind (run row17503Orientation.signs 8 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a8))).map Grid.toRows)
private def box17503_15_gram2287_run8 : Option (Grid 11) := box17503_15_gram2287_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2287_run8_eq : (box17503_15_gram2287_run0.bind (run row17503Orientation.signs 8 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a8)) = box17503_15_gram2287_run8 := by decide +kernel

private def box17503_15_gram2287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2287_run8.bind (run row17503Orientation.signs 8 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381))).map Grid.toRows)
private def box17503_15_gram2287_run16 : Option (Grid 11) := box17503_15_gram2287_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2287_run16_eq : (box17503_15_gram2287_run8.bind (run row17503Orientation.signs 8 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381)) = box17503_15_gram2287_run16 := by decide +kernel

private def box17503_15_gram2287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2287_run16.bind (run row17503Orientation.signs 8 0x409880949062925184909580954021303254605490624251))).map Grid.toRows)
private def box17503_15_gram2287_run24 : Option (Grid 11) := box17503_15_gram2287_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2287_run24_eq : (box17503_15_gram2287_run16.bind (run row17503Orientation.signs 8 0x409880949062925184909580954021303254605490624251)) = box17503_15_gram2287_run24 := by decide +kernel

private def box17503_15_gram2287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2287_run24.bind (run row17503Orientation.signs 4 0x4098809490629251))).map Grid.toRows)
private def box17503_15_gram2287_run32 : Option (Grid 11) := box17503_15_gram2287_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2287_run32_eq : (box17503_15_gram2287_run24.bind (run row17503Orientation.signs 4 0x4098809490629251)) = box17503_15_gram2287_run32 := by decide +kernel

private theorem box17503_15_gram2287_run : box17503_15_gram2285_right.bind (run row17503Orientation.signs 36 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a850a8918487a184a1a381a08121306120) = box17503_15_gram2287_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a850a8918487a184a1a381a08121306120 box17503_15_gram2287_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a8 box17503_15_gram2287_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381 box17503_15_gram2287_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x409880949062925184909580954021303254605490624251 box17503_15_gram2287_run24_eq (box17503_15_gram2287_run32_eq))))

def box17503_15_gram2287 : Tree 11 := .close 36 0x40988094906292518490958095402130325460549062425140519231213090a83254605454a14381657142514051a94175a853a871a851a850a8918487a184a1a381a08121306120
private theorem box17503_15_gram2287_checked : box17503_15_gram2287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2285_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2287_run (by decide +kernel)

def box17503_15_gram2285 : Tree 11 := .split 23 0x93a832544251a9412130325491834251213093a832544251a94154a19781438153a851a89184918387a184a1a381 8 10 (-23055288560168) box17503_15_gram2286 box17503_15_gram2287
private theorem box17503_15_gram2285_checked : box17503_15_gram2285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2284_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2285_run box17503_15_gram2285_left_eq box17503_15_gram2285_right_eq box17503_15_gram2286_checked box17503_15_gram2287_checked

private def box17503_15_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2284_right.bind (run row17503Orientation.signs 8 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1a381))).map Grid.toRows)
private def box17503_15_gram2288_run0 : Option (Grid 11) := box17503_15_gram2288_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2288_run0_eq : (box17503_15_gram2284_right.bind (run row17503Orientation.signs 8 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1a381)) = box17503_15_gram2288_run0 := by decide +kernel

private def box17503_15_gram2288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2288_run0.bind (run row17503Orientation.signs 8 0x93a8a941213032549183425193a854a1))).map Grid.toRows)
private def box17503_15_gram2288_run8 : Option (Grid 11) := box17503_15_gram2288_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2288_run8_eq : (box17503_15_gram2288_run0.bind (run row17503Orientation.signs 8 0x93a8a941213032549183425193a854a1)) = box17503_15_gram2288_run8 := by decide +kernel

private theorem box17503_15_gram2288_run : box17503_15_gram2284_right.bind (run row17503Orientation.signs 16 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1a381) = box17503_15_gram2288_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1a381 box17503_15_gram2288_run0_eq (box17503_15_gram2288_run8_eq)

private def box17503_15_gram2288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2288_run8 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2288_left : Option (Grid 11) := box17503_15_gram2288_leftRows.map Grid.ofRows
private theorem box17503_15_gram2288_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2288_run8 0 0 8 10 (-23055288560168) false = box17503_15_gram2288_left := by decide +kernel

private def box17503_15_gram2288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2288_run8 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2288_right : Option (Grid 11) := box17503_15_gram2288_rightRows.map Grid.ofRows
private theorem box17503_15_gram2288_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2288_run8 0 0 8 10 (-23055288560168) true = box17503_15_gram2288_right := by decide +kernel

private def box17503_15_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2288_left.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2289_run0 : Option (Grid 11) := box17503_15_gram2289_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2289_run0_eq : (box17503_15_gram2288_left.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081)) = box17503_15_gram2289_run0 := by decide +kernel

private def box17503_15_gram2289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2289_run0.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram2289_run8 : Option (Grid 11) := box17503_15_gram2289_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2289_run8_eq : (box17503_15_gram2289_run0.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8)) = box17503_15_gram2289_run8 := by decide +kernel

private def box17503_15_gram2289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2289_run8.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381))).map Grid.toRows)
private def box17503_15_gram2289_run16 : Option (Grid 11) := box17503_15_gram2289_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2289_run16_eq : (box17503_15_gram2289_run8.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381)) = box17503_15_gram2289_run16 := by decide +kernel

private def box17503_15_gram2289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2289_run16.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a285))).map Grid.toRows)
private def box17503_15_gram2289_run24 : Option (Grid 11) := box17503_15_gram2289_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2289_run24_eq : (box17503_15_gram2289_run16.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a285)) = box17503_15_gram2289_run24 := by decide +kernel

private def box17503_15_gram2289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2289_run24.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a0))).map Grid.toRows)
private def box17503_15_gram2289_run32 : Option (Grid 11) := box17503_15_gram2289_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2289_run32_eq : (box17503_15_gram2289_run24.bind (run row17503Orientation.signs 8 0x3190918093a890a891a49062a980a94090a892856072906282a0)) = box17503_15_gram2289_run32 := by decide +kernel

private def box17503_15_gram2289_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2289_run32.bind (run row17503Orientation.signs 5 0x3190918093a890a891a4))).map Grid.toRows)
private def box17503_15_gram2289_run40 : Option (Grid 11) := box17503_15_gram2289_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2289_run40_eq : (box17503_15_gram2289_run32.bind (run row17503Orientation.signs 5 0x3190918093a890a891a4)) = box17503_15_gram2289_run40 := by decide +kernel

private theorem box17503_15_gram2289_run : box17503_15_gram2288_left.bind (run row17503Orientation.signs 45 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081) = box17503_15_gram2289_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081 box17503_15_gram2289_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8 box17503_15_gram2289_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381 box17503_15_gram2289_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a285 box17503_15_gram2289_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x3190918093a890a891a49062a980a94090a892856072906282a0 box17503_15_gram2289_run32_eq (box17503_15_gram2289_run40_eq)))))

def box17503_15_gram2289 : Tree 11 := .close 45 0x3190918093a890a891a49062a980a94090a892856072906282a07296a2859285607282a097a87296a2859285a94182a097a89183954354a14381a251a941215093a853a851a870a850a8a285918487a3918384a140a1a381a081
private theorem box17503_15_gram2289_checked : box17503_15_gram2289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2288_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2289_run (by decide +kernel)

private def box17503_15_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2288_right.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8918487a384a140a1a381a08142516120))).map Grid.toRows)
private def box17503_15_gram2290_run0 : Option (Grid 11) := box17503_15_gram2290_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2290_run0_eq : (box17503_15_gram2288_right.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8918487a384a140a1a381a08142516120)) = box17503_15_gram2290_run0 := by decide +kernel

private def box17503_15_gram2290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2290_run0.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2290_run8 : Option (Grid 11) := box17503_15_gram2290_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2290_run8_eq : (box17503_15_gram2290_run0.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8)) = box17503_15_gram2290_run8 := by decide +kernel

private def box17503_15_gram2290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2290_run8.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a842966054906265719231645032402130612032546054425140516450))).map Grid.toRows)
private def box17503_15_gram2290_run16 : Option (Grid 11) := box17503_15_gram2290_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2290_run16_eq : (box17503_15_gram2290_run8.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a842966054906265719231645032402130612032546054425140516450)) = box17503_15_gram2290_run16 := by decide +kernel

private def box17503_15_gram2290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2290_run16.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450))).map Grid.toRows)
private def box17503_15_gram2290_run24 : Option (Grid 11) := box17503_15_gram2290_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2290_run24_eq : (box17503_15_gram2290_run16.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450)) = box17503_15_gram2290_run24 := by decide +kernel

private def box17503_15_gram2290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2290_run24.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940))).map Grid.toRows)
private def box17503_15_gram2290_run32 : Option (Grid 11) := box17503_15_gram2290_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2290_run32_eq : (box17503_15_gram2290_run24.bind (run row17503Orientation.signs 8 0x319093a890a891a490629231a980a940)) = box17503_15_gram2290_run32 := by decide +kernel

private theorem box17503_15_gram2290_run : box17503_15_gram2288_right.bind (run row17503Orientation.signs 40 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8918487a384a140a1a381a08142516120) = box17503_15_gram2290_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8918487a384a140a1a381a08142516120 box17503_15_gram2290_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8 box17503_15_gram2290_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x319093a890a891a490629231a980a940324090a842966054906265719231645032402130612032546054425140516450 box17503_15_gram2290_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x319093a890a891a490629231a980a940324090a8429660549062657192316450 box17503_15_gram2290_run24_eq (box17503_15_gram2290_run32_eq))))

def box17503_15_gram2290 : Tree 11 := .close 40 0x319093a890a891a490629231a980a940324090a8429660549062657192316450324021306120325460544251405164502130325454a1657175a853a851a850a8918487a384a140a1a381a08142516120
private theorem box17503_15_gram2290_checked : box17503_15_gram2290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2288_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2290_run (by decide +kernel)

def box17503_15_gram2288 : Tree 11 := .split 16 0x93a8a941213032549183425193a854a14381a94153a851a89184918384a1a381 8 10 (-23055288560168) box17503_15_gram2289 box17503_15_gram2290
private theorem box17503_15_gram2288_checked : box17503_15_gram2288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2284_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2288_run box17503_15_gram2288_left_eq box17503_15_gram2288_right_eq box17503_15_gram2289_checked box17503_15_gram2290_checked

def box17503_15_gram2284 : Tree 11 := .split 4 0x87a3a38193818031 1 10 (133563052548788) box17503_15_gram2285 box17503_15_gram2288
private theorem box17503_15_gram2284_checked : box17503_15_gram2284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2278_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2284_run box17503_15_gram2284_left_eq box17503_15_gram2284_right_eq box17503_15_gram2285_checked box17503_15_gram2288_checked

def box17503_15_gram2278 : Tree 11 := .split 1 0xa285 1 8 (165292165390749) box17503_15_gram2279 box17503_15_gram2284
private theorem box17503_15_gram2278_checked : box17503_15_gram2278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2277_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2278_run box17503_15_gram2278_left_eq box17503_15_gram2278_right_eq box17503_15_gram2279_checked box17503_15_gram2284_checked

private def box17503_15_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2277_right.bind (run row17503Orientation.signs 5 0xa25153a851a8a285a381))).map Grid.toRows)
private def box17503_15_gram2291_run0 : Option (Grid 11) := box17503_15_gram2291_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2291_run0_eq : (box17503_15_gram2277_right.bind (run row17503Orientation.signs 5 0xa25153a851a8a285a381)) = box17503_15_gram2291_run0 := by decide +kernel

private theorem box17503_15_gram2291_run : box17503_15_gram2277_right.bind (run row17503Orientation.signs 5 0xa25153a851a8a285a381) = box17503_15_gram2291_run0 :=
  box17503_15_gram2291_run0_eq

private def box17503_15_gram2291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2291_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2291_left : Option (Grid 11) := box17503_15_gram2291_leftRows.map Grid.ofRows
private theorem box17503_15_gram2291_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2291_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2291_left := by decide +kernel

private def box17503_15_gram2291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2291_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2291_right : Option (Grid 11) := box17503_15_gram2291_rightRows.map Grid.ofRows
private theorem box17503_15_gram2291_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2291_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2291_right := by decide +kernel

private def box17503_15_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2291_left.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a075a851a850a8918487a3a08140818031))).map Grid.toRows)
private def box17503_15_gram2292_run0 : Option (Grid 11) := box17503_15_gram2292_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2292_run0_eq : (box17503_15_gram2291_left.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a075a851a850a8918487a3a08140818031)) = box17503_15_gram2292_run0 := by decide +kernel

private def box17503_15_gram2292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2292_run0.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a0))).map Grid.toRows)
private def box17503_15_gram2292_run8 : Option (Grid 11) := box17503_15_gram2292_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2292_run8_eq : (box17503_15_gram2292_run0.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a0)) = box17503_15_gram2292_run8 := by decide +kernel

private def box17503_15_gram2292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2292_run8.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a861988694918493814381657184a064506120))).map Grid.toRows)
private def box17503_15_gram2292_run16 : Option (Grid 11) := box17503_15_gram2292_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2292_run16_eq : (box17503_15_gram2292_run8.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a861988694918493814381657184a064506120)) = box17503_15_gram2292_run16 := by decide +kernel

private def box17503_15_gram2292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2292_run16.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a86198))).map Grid.toRows)
private def box17503_15_gram2292_run24 : Option (Grid 11) := box17503_15_gram2292_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2292_run24_eq : (box17503_15_gram2292_run16.bind (run row17503Orientation.signs 8 0x8094906260519231403121306120321060a86198)) = box17503_15_gram2292_run24 := by decide +kernel

private def box17503_15_gram2292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2292_run24.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_15_gram2292_run32 : Option (Grid 11) := box17503_15_gram2292_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2292_run32_eq : (box17503_15_gram2292_run24.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_15_gram2292_run32 := by decide +kernel

private theorem box17503_15_gram2292_run : box17503_15_gram2291_left.bind (run row17503Orientation.signs 34 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a075a851a850a8918487a3a08140818031) = box17503_15_gram2292_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a075a851a850a8918487a3a08140818031 box17503_15_gram2292_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a0 box17503_15_gram2292_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8094906260519231403121306120321060a861988694918493814381657184a064506120 box17503_15_gram2292_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906260519231403121306120321060a86198 box17503_15_gram2292_run24_eq (box17503_15_gram2292_run32_eq))))

def box17503_15_gram2292 : Tree 11 := .close 34 0x8094906260519231403121306120321060a861988694918493814381657184a0645061209183605293814081657184a054a021a075a851a850a8918487a3a08140818031
private theorem box17503_15_gram2292_checked : box17503_15_gram2292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2291_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2292_run (by decide +kernel)

private def box17503_15_gram2293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2291_right.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2293_run0 : Option (Grid 11) := box17503_15_gram2293_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run0_eq : (box17503_15_gram2291_right.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5918487a3918384a1a3819381a0818031)) = box17503_15_gram2293_run0 := by decide +kernel

private def box17503_15_gram2293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run0.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5))).map Grid.toRows)
private def box17503_15_gram2293_run8 : Option (Grid 11) := box17503_15_gram2293_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run8_eq : (box17503_15_gram2293_run0.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5)) = box17503_15_gram2293_run8 := by decide +kernel

private def box17503_15_gram2293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run8.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251))).map Grid.toRows)
private def box17503_15_gram2293_run16 : Option (Grid 11) := box17503_15_gram2293_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run16_eq : (box17503_15_gram2293_run8.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251)) = box17503_15_gram2293_run16 := by decide +kernel

private def box17503_15_gram2293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run16.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183))).map Grid.toRows)
private def box17503_15_gram2293_run24 : Option (Grid 11) := box17503_15_gram2293_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run24_eq : (box17503_15_gram2293_run16.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183)) = box17503_15_gram2293_run24 := by decide +kernel

private def box17503_15_gram2293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run24.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a9419231))).map Grid.toRows)
private def box17503_15_gram2293_run32 : Option (Grid 11) := box17503_15_gram2293_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run32_eq : (box17503_15_gram2293_run24.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a9419231)) = box17503_15_gram2293_run32 := by decide +kernel

private def box17503_15_gram2293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run32.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8))).map Grid.toRows)
private def box17503_15_gram2293_run40 : Option (Grid 11) := box17503_15_gram2293_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run40_eq : (box17503_15_gram2293_run32.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8)) = box17503_15_gram2293_run40 := by decide +kernel

private def box17503_15_gram2293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run40.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a981))).map Grid.toRows)
private def box17503_15_gram2293_run48 : Option (Grid 11) := box17503_15_gram2293_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run48_eq : (box17503_15_gram2293_run40.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a981)) = box17503_15_gram2293_run48 := by decide +kernel

private def box17503_15_gram2293_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run48.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a94192316450))).map Grid.toRows)
private def box17503_15_gram2293_run56 : Option (Grid 11) := box17503_15_gram2293_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run56_eq : (box17503_15_gram2293_run48.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a94192316450)) = box17503_15_gram2293_run56 := by decide +kernel

private def box17503_15_gram2293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run56.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a8))).map Grid.toRows)
private def box17503_15_gram2293_run64 : Option (Grid 11) := box17503_15_gram2293_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run64_eq : (box17503_15_gram2293_run56.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a8)) = box17503_15_gram2293_run64 := by decide +kernel

private def box17503_15_gram2293_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run64.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a9816571))).map Grid.toRows)
private def box17503_15_gram2293_run72 : Option (Grid 11) := box17503_15_gram2293_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run72_eq : (box17503_15_gram2293_run64.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a9816571)) = box17503_15_gram2293_run72 := by decide +kernel

private def box17503_15_gram2293_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run72.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a94192316450))).map Grid.toRows)
private def box17503_15_gram2293_run80 : Option (Grid 11) := box17503_15_gram2293_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run80_eq : (box17503_15_gram2293_run72.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a94192316450)) = box17503_15_gram2293_run80 := by decide +kernel

private def box17503_15_gram2293_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run80.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a8))).map Grid.toRows)
private def box17503_15_gram2293_run88 : Option (Grid 11) := box17503_15_gram2293_run88Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run88_eq : (box17503_15_gram2293_run80.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a8)) = box17503_15_gram2293_run88 := by decide +kernel

private def box17503_15_gram2293_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run88.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296))).map Grid.toRows)
private def box17503_15_gram2293_run96 : Option (Grid 11) := box17503_15_gram2293_run96Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run96_eq : (box17503_15_gram2293_run88.bind (run row17503Orientation.signs 8 0xa091a941a0419031a980409891a490629231a98021306072906232407296)) = box17503_15_gram2293_run96 := by decide +kernel

private def box17503_15_gram2293_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2293_run96.bind (run row17503Orientation.signs 7 0xa091a941a0419031a980409891a4))).map Grid.toRows)
private def box17503_15_gram2293_run104 : Option (Grid 11) := box17503_15_gram2293_run104Rows.map Grid.ofRows
private theorem box17503_15_gram2293_run104_eq : (box17503_15_gram2293_run96.bind (run row17503Orientation.signs 7 0xa091a941a0419031a980409891a4)) = box17503_15_gram2293_run104 := by decide +kernel

private theorem box17503_15_gram2293_run : box17503_15_gram2291_right.bind (run row17503Orientation.signs 111 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5918487a3918384a1a3819381a0818031) = box17503_15_gram2293_run104 :=
  run_from_eq row17503Orientation.signs 8 103 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5918487a3918384a1a3819381a0818031 box17503_15_gram2293_run0_eq (run_from_eq row17503Orientation.signs 8 95 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5 box17503_15_gram2293_run8_eq (run_from_eq row17503Orientation.signs 8 87 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251 box17503_15_gram2293_run16_eq (run_from_eq row17503Orientation.signs 8 79 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183 box17503_15_gram2293_run24_eq (run_from_eq row17503Orientation.signs 8 71 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a9419231 box17503_15_gram2293_run32_eq (run_from_eq row17503Orientation.signs 8 63 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8 box17503_15_gram2293_run40_eq (run_from_eq row17503Orientation.signs 8 55 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a981 box17503_15_gram2293_run48_eq (run_from_eq row17503Orientation.signs 8 47 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a94192316450 box17503_15_gram2293_run56_eq (run_from_eq row17503Orientation.signs 8 39 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a8 box17503_15_gram2293_run64_eq (run_from_eq row17503Orientation.signs 8 31 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a9816571 box17503_15_gram2293_run72_eq (run_from_eq row17503Orientation.signs 8 23 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a94192316450 box17503_15_gram2293_run80_eq (run_from_eq row17503Orientation.signs 8 15 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a8 box17503_15_gram2293_run88_eq (run_from_eq row17503Orientation.signs 8 7 0xa091a941a0419031a980409891a490629231a98021306072906232407296 box17503_15_gram2293_run96_eq (box17503_15_gram2293_run104_eq)))))))))))))

def box17503_15_gram2293 : Tree 11 := .close 111 0xa091a941a0419031a980409891a490629231a98021306072906232407296429660724251923164503240213097a872964296a98165714251a9419231645032402130612097a842969183a98165714251a9419231645032402130612093a842969183a98165714251a9419231645032402130612093a8429660549183a9816571a9419231645032402130612093a8429632a591836571a2514251a941923164502130612075a893a870a832a59183605287a154a19381438140816571a251a941213075a853a851a850a8619832a5918487a3918384a1a3819381a0818031
private theorem box17503_15_gram2293_checked : box17503_15_gram2293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2291_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2293_run (by decide +kernel)

def box17503_15_gram2291 : Tree 11 := .split 5 0xa25153a851a8a285a381 1 8 (165292165390749) box17503_15_gram2292 box17503_15_gram2293
private theorem box17503_15_gram2291_checked : box17503_15_gram2291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2277_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2291_run box17503_15_gram2291_left_eq box17503_15_gram2291_right_eq box17503_15_gram2292_checked box17503_15_gram2293_checked

def box17503_15_gram2277 : Tree 11 := .split 3 0x9041918484a1 8 10 (-16915968338578) box17503_15_gram2278 box17503_15_gram2291
theorem box17503_15_gram2277_checked : box17503_15_gram2277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2276_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2277_run box17503_15_gram2277_left_eq box17503_15_gram2277_right_eq box17503_15_gram2278_checked box17503_15_gram2291_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
