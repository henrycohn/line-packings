module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram735_left.bind (run row36647Orientation.signs 2 0xa2655062))).map Grid.toRows)
private def box36647_15_gram736_run0 : Option (Grid 11) := box36647_15_gram736_run0Rows.map Grid.ofRows
private theorem box36647_15_gram736_run0_eq : (box36647_15_gram735_left.bind (run row36647Orientation.signs 2 0xa2655062)) = box36647_15_gram736_run0 := by decide +kernel

private theorem box36647_15_gram736_run : box36647_15_gram735_left.bind (run row36647Orientation.signs 2 0xa2655062) = box36647_15_gram736_run0 :=
  box36647_15_gram736_run0_eq

private def box36647_15_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram736_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram736_left : Option (Grid 11) := box36647_15_gram736_leftRows.map Grid.ofRows
private theorem box36647_15_gram736_left_eq : splitChild? row36647Orientation.signs box36647_15_gram736_run0 0 0 4 5 (41473249224938) false = box36647_15_gram736_left := by decide +kernel

private def box36647_15_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram736_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram736_right : Option (Grid 11) := box36647_15_gram736_rightRows.map Grid.ofRows
private theorem box36647_15_gram736_right_eq : splitChild? row36647Orientation.signs box36647_15_gram736_run0 0 0 4 5 (41473249224938) true = box36647_15_gram736_right := by decide +kernel

private def box36647_15_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram736_left.bind (run row36647Orientation.signs 4 0x9041915495644051))).map Grid.toRows)
private def box36647_15_gram737_run0 : Option (Grid 11) := box36647_15_gram737_run0Rows.map Grid.ofRows
private theorem box36647_15_gram737_run0_eq : (box36647_15_gram736_left.bind (run row36647Orientation.signs 4 0x9041915495644051)) = box36647_15_gram737_run0 := by decide +kernel

private theorem box36647_15_gram737_run : box36647_15_gram736_left.bind (run row36647Orientation.signs 4 0x9041915495644051) = box36647_15_gram737_run0 :=
  box36647_15_gram737_run0_eq

private def box36647_15_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram737_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram737_left : Option (Grid 11) := box36647_15_gram737_leftRows.map Grid.ofRows
private theorem box36647_15_gram737_left_eq : splitChild? row36647Orientation.signs box36647_15_gram737_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram737_left := by decide +kernel

private def box36647_15_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram737_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram737_right : Option (Grid 11) := box36647_15_gram737_rightRows.map Grid.ofRows
private theorem box36647_15_gram737_right_eq : splitChild? row36647Orientation.signs box36647_15_gram737_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram737_right := by decide +kernel

private def box36647_15_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram737_left.bind (run row36647Orientation.signs 8 0x42969254a961425121a9749642966194a96498549254915485a642a6a496a4657465426595648654))).map Grid.toRows)
private def box36647_15_gram738_run0 : Option (Grid 11) := box36647_15_gram738_run0Rows.map Grid.ofRows
private theorem box36647_15_gram738_run0_eq : (box36647_15_gram737_left.bind (run row36647Orientation.signs 8 0x42969254a961425121a9749642966194a96498549254915485a642a6a496a4657465426595648654)) = box36647_15_gram738_run0 := by decide +kernel

private def box36647_15_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram738_run0.bind (run row36647Orientation.signs 8 0x42969254a961425121a9749642966194a964985492549154))).map Grid.toRows)
private def box36647_15_gram738_run8 : Option (Grid 11) := box36647_15_gram738_run8Rows.map Grid.ofRows
private theorem box36647_15_gram738_run8_eq : (box36647_15_gram738_run0.bind (run row36647Orientation.signs 8 0x42969254a961425121a9749642966194a964985492549154)) = box36647_15_gram738_run8 := by decide +kernel

private def box36647_15_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram738_run8.bind (run row36647Orientation.signs 4 0x42969254a9614251))).map Grid.toRows)
private def box36647_15_gram738_run16 : Option (Grid 11) := box36647_15_gram738_run16Rows.map Grid.ofRows
private theorem box36647_15_gram738_run16_eq : (box36647_15_gram738_run8.bind (run row36647Orientation.signs 4 0x42969254a9614251)) = box36647_15_gram738_run16 := by decide +kernel

private theorem box36647_15_gram738_run : box36647_15_gram737_left.bind (run row36647Orientation.signs 20 0x42969254a961425121a9749642966194a96498549254915485a642a6a496a4657465426595648654) = box36647_15_gram738_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42969254a961425121a9749642966194a96498549254915485a642a6a496a4657465426595648654 box36647_15_gram738_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x42969254a961425121a9749642966194a964985492549154 box36647_15_gram738_run8_eq (box36647_15_gram738_run16_eq))

private def box36647_15_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram738_run16 0 0 5 6 (161905879807453) false).map Grid.toRows)
private def box36647_15_gram738_left : Option (Grid 11) := box36647_15_gram738_leftRows.map Grid.ofRows
private theorem box36647_15_gram738_left_eq : splitChild? row36647Orientation.signs box36647_15_gram738_run16 0 0 5 6 (161905879807453) false = box36647_15_gram738_left := by decide +kernel

private def box36647_15_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram738_run16 0 0 5 6 (161905879807453) true).map Grid.toRows)
private def box36647_15_gram738_right : Option (Grid 11) := box36647_15_gram738_rightRows.map Grid.ofRows
private theorem box36647_15_gram738_right_eq : splitChild? row36647Orientation.signs box36647_15_gram738_run16 0 0 5 6 (161905879807453) true = box36647_15_gram738_right := by decide +kernel

private def box36647_15_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram738_left.bind (run row36647Orientation.signs 8 0x85a981a921a9749642967654925450626052a96150614296a265426592546154))).map Grid.toRows)
private def box36647_15_gram739_run0 : Option (Grid 11) := box36647_15_gram739_run0Rows.map Grid.ofRows
private theorem box36647_15_gram739_run0_eq : (box36647_15_gram738_left.bind (run row36647Orientation.signs 8 0x85a981a921a9749642967654925450626052a96150614296a265426592546154)) = box36647_15_gram739_run0 := by decide +kernel

private def box36647_15_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram739_run0.bind (run row36647Orientation.signs 8 0x85a981a921a974964296765492545062))).map Grid.toRows)
private def box36647_15_gram739_run8 : Option (Grid 11) := box36647_15_gram739_run8Rows.map Grid.ofRows
private theorem box36647_15_gram739_run8_eq : (box36647_15_gram739_run0.bind (run row36647Orientation.signs 8 0x85a981a921a974964296765492545062)) = box36647_15_gram739_run8 := by decide +kernel

private theorem box36647_15_gram739_run : box36647_15_gram738_left.bind (run row36647Orientation.signs 16 0x85a981a921a9749642967654925450626052a96150614296a265426592546154) = box36647_15_gram739_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a981a921a9749642967654925450626052a96150614296a265426592546154 box36647_15_gram739_run0_eq (box36647_15_gram739_run8_eq)

private def box36647_15_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram739_run8 0 0 4 5 (35333929003348) false).map Grid.toRows)
private def box36647_15_gram739_left : Option (Grid 11) := box36647_15_gram739_leftRows.map Grid.ofRows
private theorem box36647_15_gram739_left_eq : splitChild? row36647Orientation.signs box36647_15_gram739_run8 0 0 4 5 (35333929003348) false = box36647_15_gram739_left := by decide +kernel

private def box36647_15_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram739_run8 0 0 4 5 (35333929003348) true).map Grid.toRows)
private def box36647_15_gram739_right : Option (Grid 11) := box36647_15_gram739_rightRows.map Grid.ofRows
private theorem box36647_15_gram739_right_eq : splitChild? row36647Orientation.signs box36647_15_gram739_run8 0 0 4 5 (35333929003348) true = box36647_15_gram739_right := by decide +kernel

private def box36647_15_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram739_left.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a9615061a465426561949564915461544051))).map Grid.toRows)
private def box36647_15_gram740_run0 : Option (Grid 11) := box36647_15_gram740_run0Rows.map Grid.ofRows
private theorem box36647_15_gram740_run0_eq : (box36647_15_gram739_left.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a9615061a465426561949564915461544051)) = box36647_15_gram740_run0 := by decide +kernel

private def box36647_15_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram740_run0.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a961))).map Grid.toRows)
private def box36647_15_gram740_run8 : Option (Grid 11) := box36647_15_gram740_run8Rows.map Grid.ofRows
private theorem box36647_15_gram740_run8_eq : (box36647_15_gram740_run0.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a961)) = box36647_15_gram740_run8 := by decide +kernel

private def box36647_15_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram740_run8.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a9))).map Grid.toRows)
private def box36647_15_gram740_run16 : Option (Grid 11) := box36647_15_gram740_run16Rows.map Grid.ofRows
private theorem box36647_15_gram740_run16_eq : (box36647_15_gram740_run8.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a9)) = box36647_15_gram740_run16 := by decide +kernel

private def box36647_15_gram740_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram740_run16.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a842969254))).map Grid.toRows)
private def box36647_15_gram740_run24 : Option (Grid 11) := box36647_15_gram740_run24Rows.map Grid.ofRows
private theorem box36647_15_gram740_run24_eq : (box36647_15_gram740_run16.bind (run row36647Orientation.signs 8 0x5042504140a840858054a092504290a1408185a990a842969254)) = box36647_15_gram740_run24 := by decide +kernel

private def box36647_15_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram740_run24.bind (run row36647Orientation.signs 5 0x5042504140a840858054))).map Grid.toRows)
private def box36647_15_gram740_run32 : Option (Grid 11) := box36647_15_gram740_run32Rows.map Grid.ofRows
private theorem box36647_15_gram740_run32_eq : (box36647_15_gram740_run24.bind (run row36647Orientation.signs 5 0x5042504140a840858054)) = box36647_15_gram740_run32 := by decide +kernel

private theorem box36647_15_gram740_run : box36647_15_gram739_left.bind (run row36647Orientation.signs 37 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a9615061a465426561949564915461544051) = box36647_15_gram740_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a9615061a465426561949564915461544051 box36647_15_gram740_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a961 box36647_15_gram740_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a9 box36647_15_gram740_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x5042504140a840858054a092504290a1408185a990a842969254 box36647_15_gram740_run24_eq (box36647_15_gram740_run32_eq))))

def box36647_15_gram740 : Tree 11 := .close 37 0x5042504140a840858054a092504290a1408185a990a8429692548154a092a961a06190619041804185a981a94296985492549154a0526052a9615061a465426561949564915461544051
private theorem box36647_15_gram740_checked : box36647_15_gram740.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram739_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram740_run (by decide +kernel)

private def box36647_15_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram739_right.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a46574654265716561949564985476549254915461542154905442514051))).map Grid.toRows)
private def box36647_15_gram741_run0 : Option (Grid 11) := box36647_15_gram741_run0Rows.map Grid.ofRows
private theorem box36647_15_gram741_run0_eq : (box36647_15_gram739_right.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a46574654265716561949564985476549254915461542154905442514051)) = box36647_15_gram741_run0 := by decide +kernel

private def box36647_15_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run0.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a465746542657165619495649854))).map Grid.toRows)
private def box36647_15_gram741_run8 : Option (Grid 11) := box36647_15_gram741_run8Rows.map Grid.ofRows
private theorem box36647_15_gram741_run8_eq : (box36647_15_gram741_run0.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a465746542657165619495649854)) = box36647_15_gram741_run8 := by decide +kernel

private def box36647_15_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run8.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a974964296))).map Grid.toRows)
private def box36647_15_gram741_run16 : Option (Grid 11) := box36647_15_gram741_run16Rows.map Grid.ofRows
private theorem box36647_15_gram741_run16_eq : (box36647_15_gram741_run8.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a974964296)) = box36647_15_gram741_run16 := by decide +kernel

private def box36647_15_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run16.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a0626152))).map Grid.toRows)
private def box36647_15_gram741_run24 : Option (Grid 11) := box36647_15_gram741_run24Rows.map Grid.ofRows
private theorem box36647_15_gram741_run24_eq : (box36647_15_gram741_run16.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a0626152)) = box36647_15_gram741_run24 := by decide +kernel

private def box36647_15_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run24.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296))).map Grid.toRows)
private def box36647_15_gram741_run32 : Option (Grid 11) := box36647_15_gram741_run32Rows.map Grid.ofRows
private theorem box36647_15_gram741_run32_eq : (box36647_15_gram741_run24.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296)) = box36647_15_gram741_run32 := by decide +kernel

private def box36647_15_gram741_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run32.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a0619061))).map Grid.toRows)
private def box36647_15_gram741_run40 : Option (Grid 11) := box36647_15_gram741_run40Rows.map Grid.ofRows
private theorem box36647_15_gram741_run40_eq : (box36647_15_gram741_run32.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a0619061)) = box36647_15_gram741_run40 := by decide +kernel

private def box36647_15_gram741_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run40.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154))).map Grid.toRows)
private def box36647_15_gram741_run48 : Option (Grid 11) := box36647_15_gram741_run48Rows.map Grid.ofRows
private theorem box36647_15_gram741_run48_eq : (box36647_15_gram741_run40.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154)) = box36647_15_gram741_run48 := by decide +kernel

private def box36647_15_gram741_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run48.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a84296))).map Grid.toRows)
private def box36647_15_gram741_run56 : Option (Grid 11) := box36647_15_gram741_run56Rows.map Grid.ofRows
private theorem box36647_15_gram741_run56_eq : (box36647_15_gram741_run48.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a84296)) = box36647_15_gram741_run56 := by decide +kernel

private def box36647_15_gram741_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run56.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a3425042873240813280))).map Grid.toRows)
private def box36647_15_gram741_run64 : Option (Grid 11) := box36647_15_gram741_run64Rows.map Grid.ofRows
private theorem box36647_15_gram741_run64_eq : (box36647_15_gram741_run56.bind (run row36647Orientation.signs 8 0xa0838073a3827082a0528052a3425042873240813280)) = box36647_15_gram741_run64 := by decide +kernel

private def box36647_15_gram741_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram741_run64.bind (run row36647Orientation.signs 3 0xa0838073a382))).map Grid.toRows)
private def box36647_15_gram741_run72 : Option (Grid 11) := box36647_15_gram741_run72Rows.map Grid.ofRows
private theorem box36647_15_gram741_run72_eq : (box36647_15_gram741_run64.bind (run row36647Orientation.signs 3 0xa0838073a382)) = box36647_15_gram741_run72 := by decide +kernel

private theorem box36647_15_gram741_run : box36647_15_gram739_right.bind (run row36647Orientation.signs 75 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a46574654265716561949564985476549254915461542154905442514051) = box36647_15_gram741_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a46574654265716561949564985476549254915461542154905442514051 box36647_15_gram741_run0_eq (run_from_eq row36647Orientation.signs 8 59 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a465746542657165619495649854 box36647_15_gram741_run8_eq (run_from_eq row36647Orientation.signs 8 51 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a974964296 box36647_15_gram741_run16_eq (run_from_eq row36647Orientation.signs 8 43 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a0626152 box36647_15_gram741_run24_eq (run_from_eq row36647Orientation.signs 8 35 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296 box36647_15_gram741_run32_eq (run_from_eq row36647Orientation.signs 8 27 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a0619061 box36647_15_gram741_run40_eq (run_from_eq row36647Orientation.signs 8 19 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154 box36647_15_gram741_run48_eq (run_from_eq row36647Orientation.signs 8 11 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a84296 box36647_15_gram741_run56_eq (run_from_eq row36647Orientation.signs 8 3 0xa0838073a3827082a0528052a3425042873240813280 box36647_15_gram741_run64_eq (box36647_15_gram741_run72_eq)))))))))

def box36647_15_gram741 : Tree 11 := .close 75 0xa0838073a3827082a0528052a34250428732408132808120821085a982a980a943a890a8429692765084985487547654925472548154a083a092a34290a14081a961a06190614051804150213270821085a974964296765492549154815421544372a06261526052a96170615061804185a9749642969276a46574654265716561949564985476549254915461542154905442514051
private theorem box36647_15_gram741_checked : box36647_15_gram741.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram739_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram741_run (by decide +kernel)

def box36647_15_gram739 : Tree 11 := .split 16 0x85a981a921a9749642967654925450626052a96150614296a265426592546154 4 5 (35333929003348) box36647_15_gram740 box36647_15_gram741
private theorem box36647_15_gram739_checked : box36647_15_gram739.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram738_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram739_run box36647_15_gram739_left_eq box36647_15_gram739_right_eq box36647_15_gram740_checked box36647_15_gram741_checked

private def box36647_15_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram738_right.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654635492546154a0627062506260525061))).map Grid.toRows)
private def box36647_15_gram742_run0 : Option (Grid 11) := box36647_15_gram742_run0Rows.map Grid.ofRows
private theorem box36647_15_gram742_run0_eq : (box36647_15_gram738_right.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654635492546154a0627062506260525061)) = box36647_15_gram742_run0 := by decide +kernel

private def box36647_15_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram742_run0.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654))).map Grid.toRows)
private def box36647_15_gram742_run8 : Option (Grid 11) := box36647_15_gram742_run8Rows.map Grid.ofRows
private theorem box36647_15_gram742_run8_eq : (box36647_15_gram742_run0.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654)) = box36647_15_gram742_run8 := by decide +kernel

private def box36647_15_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram742_run8.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765))).map Grid.toRows)
private def box36647_15_gram742_run16 : Option (Grid 11) := box36647_15_gram742_run16Rows.map Grid.ofRows
private theorem box36647_15_gram742_run16_eq : (box36647_15_gram742_run8.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765)) = box36647_15_gram742_run16 := by decide +kernel

private def box36647_15_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram742_run16.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9))).map Grid.toRows)
private def box36647_15_gram742_run24 : Option (Grid 11) := box36647_15_gram742_run24Rows.map Grid.ofRows
private theorem box36647_15_gram742_run24_eq : (box36647_15_gram742_run16.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9)) = box36647_15_gram742_run24 := by decide +kernel

private def box36647_15_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram742_run24.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a87496829642968195809598547654))).map Grid.toRows)
private def box36647_15_gram742_run32 : Option (Grid 11) := box36647_15_gram742_run32Rows.map Grid.ofRows
private theorem box36647_15_gram742_run32_eq : (box36647_15_gram742_run24.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a943a87496829642968195809598547654)) = box36647_15_gram742_run32 := by decide +kernel

private def box36647_15_gram742_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram742_run32.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a9))).map Grid.toRows)
private def box36647_15_gram742_run40 : Option (Grid 11) := box36647_15_gram742_run40Rows.map Grid.ofRows
private theorem box36647_15_gram742_run40_eq : (box36647_15_gram742_run32.bind (run row36647Orientation.signs 8 0xa120a17571542154a083a742a3428041812082a9)) = box36647_15_gram742_run40 := by decide +kernel

private def box36647_15_gram742_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram742_run40.bind (run row36647Orientation.signs 2 0xa120a175))).map Grid.toRows)
private def box36647_15_gram742_run48 : Option (Grid 11) := box36647_15_gram742_run48Rows.map Grid.ofRows
private theorem box36647_15_gram742_run48_eq : (box36647_15_gram742_run40.bind (run row36647Orientation.signs 2 0xa120a175)) = box36647_15_gram742_run48 := by decide +kernel

private theorem box36647_15_gram742_run : box36647_15_gram738_right.bind (run row36647Orientation.signs 50 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654635492546154a0627062506260525061) = box36647_15_gram742_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654635492546154a0627062506260525061 box36647_15_gram742_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654 box36647_15_gram742_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765 box36647_15_gram742_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9 box36647_15_gram742_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a17571542154a083a742a3428041812082a943a87496829642968195809598547654 box36647_15_gram742_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a17571542154a083a742a3428041812082a9 box36647_15_gram742_run40_eq (box36647_15_gram742_run48_eq))))))

def box36647_15_gram742 : Tree 11 := .close 50 0xa120a17571542154a083a742a3428041812082a943a874968296429681958095985476549254a34290a1a3614051327085a921a9749642969276317686a5a4954375a765a4657465a26542657165a06595647654635492546154a0627062506260525061
private theorem box36647_15_gram742_checked : box36647_15_gram742.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram738_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram742_run (by decide +kernel)

def box36647_15_gram738 : Tree 11 := .split 20 0x42969254a961425121a9749642966194a96498549254915485a642a6a496a4657465426595648654 5 6 (161905879807453) box36647_15_gram739 box36647_15_gram742
private theorem box36647_15_gram738_checked : box36647_15_gram738.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram737_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram738_run box36647_15_gram738_left_eq box36647_15_gram738_right_eq box36647_15_gram739_checked box36647_15_gram742_checked

private def box36647_15_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram737_right.bind (run row36647Orientation.signs 8 0x21a942964265a9616194915492a6a96498649564))).map Grid.toRows)
private def box36647_15_gram743_run0 : Option (Grid 11) := box36647_15_gram743_run0Rows.map Grid.ofRows
private theorem box36647_15_gram743_run0_eq : (box36647_15_gram737_right.bind (run row36647Orientation.signs 8 0x21a942964265a9616194915492a6a96498649564)) = box36647_15_gram743_run0 := by decide +kernel

private def box36647_15_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram743_run0.bind (run row36647Orientation.signs 2 0x21a94296))).map Grid.toRows)
private def box36647_15_gram743_run8 : Option (Grid 11) := box36647_15_gram743_run8Rows.map Grid.ofRows
private theorem box36647_15_gram743_run8_eq : (box36647_15_gram743_run0.bind (run row36647Orientation.signs 2 0x21a94296)) = box36647_15_gram743_run8 := by decide +kernel

private theorem box36647_15_gram743_run : box36647_15_gram737_right.bind (run row36647Orientation.signs 10 0x21a942964265a9616194915492a6a96498649564) = box36647_15_gram743_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x21a942964265a9616194915492a6a96498649564 box36647_15_gram743_run0_eq (box36647_15_gram743_run8_eq)

private def box36647_15_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram743_run8 0 0 5 6 (161905879807453) false).map Grid.toRows)
private def box36647_15_gram743_left : Option (Grid 11) := box36647_15_gram743_leftRows.map Grid.ofRows
private theorem box36647_15_gram743_left_eq : splitChild? row36647Orientation.signs box36647_15_gram743_run8 0 0 5 6 (161905879807453) false = box36647_15_gram743_left := by decide +kernel

private def box36647_15_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram743_run8 0 0 5 6 (161905879807453) true).map Grid.toRows)
private def box36647_15_gram743_right : Option (Grid 11) := box36647_15_gram743_rightRows.map Grid.ofRows
private theorem box36647_15_gram743_right_eq : splitChild? row36647Orientation.signs box36647_15_gram743_run8 0 0 5 6 (161905879807453) true = box36647_15_gram743_right := by decide +kernel

private def box36647_15_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram743_left.bind (run row36647Orientation.signs 8 0x85a96152a96121546152a05285a6a265426521656152))).map Grid.toRows)
private def box36647_15_gram744_run0 : Option (Grid 11) := box36647_15_gram744_run0Rows.map Grid.ofRows
private theorem box36647_15_gram744_run0_eq : (box36647_15_gram743_left.bind (run row36647Orientation.signs 8 0x85a96152a96121546152a05285a6a265426521656152)) = box36647_15_gram744_run0 := by decide +kernel

private def box36647_15_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram744_run0.bind (run row36647Orientation.signs 3 0x85a96152a961))).map Grid.toRows)
private def box36647_15_gram744_run8 : Option (Grid 11) := box36647_15_gram744_run8Rows.map Grid.ofRows
private theorem box36647_15_gram744_run8_eq : (box36647_15_gram744_run0.bind (run row36647Orientation.signs 3 0x85a96152a961)) = box36647_15_gram744_run8 := by decide +kernel

private theorem box36647_15_gram744_run : box36647_15_gram743_left.bind (run row36647Orientation.signs 11 0x85a96152a96121546152a05285a6a265426521656152) = box36647_15_gram744_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a96152a96121546152a05285a6a265426521656152 box36647_15_gram744_run0_eq (box36647_15_gram744_run8_eq)

private def box36647_15_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram744_run8 0 0 4 5 (35333929003348) false).map Grid.toRows)
private def box36647_15_gram744_left : Option (Grid 11) := box36647_15_gram744_leftRows.map Grid.ofRows
private theorem box36647_15_gram744_left_eq : splitChild? row36647Orientation.signs box36647_15_gram744_run8 0 0 4 5 (35333929003348) false = box36647_15_gram744_left := by decide +kernel

private def box36647_15_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram744_run8 0 0 4 5 (35333929003348) true).map Grid.toRows)
private def box36647_15_gram744_right : Option (Grid 11) := box36647_15_gram744_rightRows.map Grid.ofRows
private theorem box36647_15_gram744_right_eq : splitChild? row36647Orientation.signs box36647_15_gram744_run8 0 0 4 5 (35333929003348) true = box36647_15_gram744_right := by decide +kernel

private def box36647_15_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram744_left.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265a1652165956498546354915461544251))).map Grid.toRows)
private def box36647_15_gram745_run0 : Option (Grid 11) := box36647_15_gram745_run0Rows.map Grid.ofRows
private theorem box36647_15_gram745_run0_eq : (box36647_15_gram744_left.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265a1652165956498546354915461544251)) = box36647_15_gram745_run0 := by decide +kernel

private def box36647_15_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram745_run0.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265))).map Grid.toRows)
private def box36647_15_gram745_run8 : Option (Grid 11) := box36647_15_gram745_run8Rows.map Grid.ofRows
private theorem box36647_15_gram745_run8_eq : (box36647_15_gram745_run0.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265)) = box36647_15_gram745_run8 := by decide +kernel

private def box36647_15_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram745_run8.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361))).map Grid.toRows)
private def box36647_15_gram745_run16 : Option (Grid 11) := box36647_15_gram745_run16Rows.map Grid.ofRows
private theorem box36647_15_gram745_run16_eq : (box36647_15_gram745_run8.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361)) = box36647_15_gram745_run16 := by decide +kernel

private def box36647_15_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram745_run16.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a9))).map Grid.toRows)
private def box36647_15_gram745_run24 : Option (Grid 11) := box36647_15_gram745_run24Rows.map Grid.ofRows
private theorem box36647_15_gram745_run24_eq : (box36647_15_gram745_run16.bind (run row36647Orientation.signs 8 0x21a0a098a1659854a083a34290a1a961a061804185a9)) = box36647_15_gram745_run24 := by decide +kernel

private def box36647_15_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram745_run24.bind (run row36647Orientation.signs 3 0x21a0a098a165))).map Grid.toRows)
private def box36647_15_gram745_run32 : Option (Grid 11) := box36647_15_gram745_run32Rows.map Grid.ofRows
private theorem box36647_15_gram745_run32_eq : (box36647_15_gram745_run24.bind (run row36647Orientation.signs 3 0x21a0a098a165)) = box36647_15_gram745_run32 := by decide +kernel

private theorem box36647_15_gram745_run : box36647_15_gram744_left.bind (run row36647Orientation.signs 35 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265a1652165956498546354915461544251) = box36647_15_gram745_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265a1652165956498546354915461544251 box36647_15_gram745_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265 box36647_15_gram745_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361 box36647_15_gram745_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a098a1659854a083a34290a1a961a061804185a9 box36647_15_gram745_run24_eq (box36647_15_gram745_run32_eq))))

def box36647_15_gram745 : Tree 11 := .close 35 0x21a0a098a1659854a083a34290a1a961a061804185a943a881542154905461526052a961a361506140515021312085a981a9a4654265a1652165956498546354915461544251
private theorem box36647_15_gram745_checked : box36647_15_gram745.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram744_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram745_run (by decide +kernel)

private def box36647_15_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram744_right.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9a465a165216595646354915461544251))).map Grid.toRows)
private def box36647_15_gram746_run0 : Option (Grid 11) := box36647_15_gram746_run0Rows.map Grid.ofRows
private theorem box36647_15_gram746_run0_eq : (box36647_15_gram744_right.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9a465a165216595646354915461544251)) = box36647_15_gram746_run0 := by decide +kernel

private def box36647_15_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram746_run0.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9))).map Grid.toRows)
private def box36647_15_gram746_run8 : Option (Grid 11) := box36647_15_gram746_run8Rows.map Grid.ofRows
private theorem box36647_15_gram746_run8_eq : (box36647_15_gram746_run0.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9)) = box36647_15_gram746_run8 := by decide +kernel

private def box36647_15_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram746_run8.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961))).map Grid.toRows)
private def box36647_15_gram746_run16 : Option (Grid 11) := box36647_15_gram746_run16Rows.map Grid.ofRows
private theorem box36647_15_gram746_run16_eq : (box36647_15_gram746_run8.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961)) = box36647_15_gram746_run16 := by decide +kernel

private def box36647_15_gram746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram746_run16.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296))).map Grid.toRows)
private def box36647_15_gram746_run24 : Option (Grid 11) := box36647_15_gram746_run24Rows.map Grid.ofRows
private theorem box36647_15_gram746_run24_eq : (box36647_15_gram746_run16.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296)) = box36647_15_gram746_run24 := by decide +kernel

private def box36647_15_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram746_run24.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a342))).map Grid.toRows)
private def box36647_15_gram746_run32 : Option (Grid 11) := box36647_15_gram746_run32Rows.map Grid.ofRows
private theorem box36647_15_gram746_run32_eq : (box36647_15_gram746_run24.bind (run row36647Orientation.signs 8 0x802121a0a120812082a980a990a8a09898542154a083a342)) = box36647_15_gram746_run32 := by decide +kernel

private def box36647_15_gram746_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram746_run32.bind (run row36647Orientation.signs 4 0x802121a0a1208120))).map Grid.toRows)
private def box36647_15_gram746_run40 : Option (Grid 11) := box36647_15_gram746_run40Rows.map Grid.ofRows
private theorem box36647_15_gram746_run40_eq : (box36647_15_gram746_run32.bind (run row36647Orientation.signs 4 0x802121a0a1208120)) = box36647_15_gram746_run40 := by decide +kernel

private theorem box36647_15_gram746_run : box36647_15_gram744_right.bind (run row36647Orientation.signs 44 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9a465a165216595646354915461544251) = box36647_15_gram746_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9a465a165216595646354915461544251 box36647_15_gram746_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9 box36647_15_gram746_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961 box36647_15_gram746_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296 box36647_15_gram746_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x802121a0a120812082a980a990a8a09898542154a083a342 box36647_15_gram746_run32_eq (box36647_15_gram746_run40_eq)))))

def box36647_15_gram746 : Tree 11 := .close 44 0x802121a0a120812082a980a990a8a09898542154a083a34290a1a961a0618041821085a943a84296a165985492549154815461526052a961a3615061405180415021312085a981a9a465a165216595646354915461544251
private theorem box36647_15_gram746_checked : box36647_15_gram746.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram744_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram746_run (by decide +kernel)

def box36647_15_gram744 : Tree 11 := .split 11 0x85a96152a96121546152a05285a6a265426521656152 4 5 (35333929003348) box36647_15_gram745 box36647_15_gram746
private theorem box36647_15_gram744_checked : box36647_15_gram744.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram743_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram744_run box36647_15_gram744_left_eq box36647_15_gram744_right_eq box36647_15_gram745_checked box36647_15_gram746_checked

private def box36647_15_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram743_right.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a96142962165619492549154425185a621a64296a465a265956492546154))).map Grid.toRows)
private def box36647_15_gram747_run0 : Option (Grid 11) := box36647_15_gram747_run0Rows.map Grid.ofRows
private theorem box36647_15_gram747_run0_eq : (box36647_15_gram743_right.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a96142962165619492549154425185a621a64296a465a265956492546154)) = box36647_15_gram747_run0 := by decide +kernel

private def box36647_15_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run0.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a961429621656194925491544251))).map Grid.toRows)
private def box36647_15_gram747_run8 : Option (Grid 11) := box36647_15_gram747_run8Rows.map Grid.ofRows
private theorem box36647_15_gram747_run8_eq : (box36647_15_gram747_run0.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a961429621656194925491544251)) = box36647_15_gram747_run8 := by decide +kernel

private def box36647_15_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run8.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a9429698549254215450626152))).map Grid.toRows)
private def box36647_15_gram747_run16 : Option (Grid 11) := box36647_15_gram747_run16Rows.map Grid.ofRows
private theorem box36647_15_gram747_run16_eq : (box36647_15_gram747_run8.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a9429698549254215450626152)) = box36647_15_gram747_run16 := by decide +kernel

private def box36647_15_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run16.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961))).map Grid.toRows)
private def box36647_15_gram747_run24 : Option (Grid 11) := box36647_15_gram747_run24Rows.map Grid.ofRows
private theorem box36647_15_gram747_run24_eq : (box36647_15_gram747_run16.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961)) = box36647_15_gram747_run24 := by decide +kernel

private def box36647_15_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run24.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a9618041))).map Grid.toRows)
private def box36647_15_gram747_run32 : Option (Grid 11) := box36647_15_gram747_run32Rows.map Grid.ofRows
private theorem box36647_15_gram747_run32_eq : (box36647_15_gram747_run24.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a9618041)) = box36647_15_gram747_run32 := by decide +kernel

private def box36647_15_gram747_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run32.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051))).map Grid.toRows)
private def box36647_15_gram747_run40 : Option (Grid 11) := box36647_15_gram747_run40Rows.map Grid.ofRows
private theorem box36647_15_gram747_run40_eq : (box36647_15_gram747_run32.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051)) = box36647_15_gram747_run40 := by decide +kernel

private def box36647_15_gram747_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run40.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254))).map Grid.toRows)
private def box36647_15_gram747_run48 : Option (Grid 11) := box36647_15_gram747_run48Rows.map Grid.ofRows
private theorem box36647_15_gram747_run48_eq : (box36647_15_gram747_run40.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254)) = box36647_15_gram747_run48 := by decide +kernel

private def box36647_15_gram747_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run48.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a05260525042))).map Grid.toRows)
private def box36647_15_gram747_run56 : Option (Grid 11) := box36647_15_gram747_run56Rows.map Grid.ofRows
private theorem box36647_15_gram747_run56_eq : (box36647_15_gram747_run48.bind (run row36647Orientation.signs 8 0x5042504140a84085a065a0845084a05260525042)) = box36647_15_gram747_run56 := by decide +kernel

private def box36647_15_gram747_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram747_run56.bind (run row36647Orientation.signs 2 0x50425041))).map Grid.toRows)
private def box36647_15_gram747_run64 : Option (Grid 11) := box36647_15_gram747_run64Rows.map Grid.ofRows
private theorem box36647_15_gram747_run64_eq : (box36647_15_gram747_run56.bind (run row36647Orientation.signs 2 0x50425041)) = box36647_15_gram747_run64 := by decide +kernel

private theorem box36647_15_gram747_run : box36647_15_gram743_right.bind (run row36647Orientation.signs 66 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a96142962165619492549154425185a621a64296a465a265956492546154) = box36647_15_gram747_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a96142962165619492549154425185a621a64296a465a265956492546154 box36647_15_gram747_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a961429621656194925491544251 box36647_15_gram747_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a9429698549254215450626152 box36647_15_gram747_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961 box36647_15_gram747_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a9618041 box36647_15_gram747_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051 box36647_15_gram747_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254 box36647_15_gram747_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x5042504140a84085a065a0845084a05260525042 box36647_15_gram747_run56_eq (box36647_15_gram747_run64_eq))))))))

def box36647_15_gram747 : Tree 11 := .close 66 0x5042504140a84085a065a0845084a0526052504240815061812085a982a9429698549254a9618041821085a981546152a9614051502185a98195985421546152a961804185a9429681959854925421546152a961405185a94296985492542154506261526052a96142962165619492549154425185a621a64296a465a265956492546154
private theorem box36647_15_gram747_checked : box36647_15_gram747.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram743_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram747_run (by decide +kernel)

def box36647_15_gram743 : Tree 11 := .split 10 0x21a942964265a9616194915492a6a96498649564 5 6 (161905879807453) box36647_15_gram744 box36647_15_gram747
private theorem box36647_15_gram743_checked : box36647_15_gram743.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram737_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram743_run box36647_15_gram743_left_eq box36647_15_gram743_right_eq box36647_15_gram744_checked box36647_15_gram747_checked

def box36647_15_gram737 : Tree 11 := .split 4 0x9041915495644051 4 6 (-188816934543098) box36647_15_gram738 box36647_15_gram743
private theorem box36647_15_gram737_checked : box36647_15_gram737.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram736_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram737_run box36647_15_gram737_left_eq box36647_15_gram737_right_eq box36647_15_gram738_checked box36647_15_gram743_checked

private def box36647_15_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram736_right.bind (run row36647Orientation.signs 8 0x425121a9a961615292a121a9a9616194a964915485a6746595646154))).map Grid.toRows)
private def box36647_15_gram748_run0 : Option (Grid 11) := box36647_15_gram748_run0Rows.map Grid.ofRows
private theorem box36647_15_gram748_run0_eq : (box36647_15_gram736_right.bind (run row36647Orientation.signs 8 0x425121a9a961615292a121a9a9616194a964915485a6746595646154)) = box36647_15_gram748_run0 := by decide +kernel

private def box36647_15_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram748_run0.bind (run row36647Orientation.signs 6 0x425121a9a961615292a121a9))).map Grid.toRows)
private def box36647_15_gram748_run8 : Option (Grid 11) := box36647_15_gram748_run8Rows.map Grid.ofRows
private theorem box36647_15_gram748_run8_eq : (box36647_15_gram748_run0.bind (run row36647Orientation.signs 6 0x425121a9a961615292a121a9)) = box36647_15_gram748_run8 := by decide +kernel

private theorem box36647_15_gram748_run : box36647_15_gram736_right.bind (run row36647Orientation.signs 14 0x425121a9a961615292a121a9a9616194a964915485a6746595646154) = box36647_15_gram748_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x425121a9a961615292a121a9a9616194a964915485a6746595646154 box36647_15_gram748_run0_eq (box36647_15_gram748_run8_eq)

private def box36647_15_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram748_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram748_left : Option (Grid 11) := box36647_15_gram748_leftRows.map Grid.ofRows
private theorem box36647_15_gram748_left_eq : splitChild? row36647Orientation.signs box36647_15_gram748_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram748_left := by decide +kernel

private def box36647_15_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram748_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram748_right : Option (Grid 11) := box36647_15_gram748_rightRows.map Grid.ofRows
private theorem box36647_15_gram748_right_eq : splitChild? row36647Orientation.signs box36647_15_gram748_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram748_right := by decide +kernel

private def box36647_15_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram748_left.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a496749642969276a46574659564865476546154))).map Grid.toRows)
private def box36647_15_gram749_run0 : Option (Grid 11) := box36647_15_gram749_run0Rows.map Grid.ofRows
private theorem box36647_15_gram749_run0_eq : (box36647_15_gram748_left.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a496749642969276a46574659564865476546154)) = box36647_15_gram749_run0 := by decide +kernel

private def box36647_15_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run0.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a4967496))).map Grid.toRows)
private def box36647_15_gram749_run8 : Option (Grid 11) := box36647_15_gram749_run8Rows.map Grid.ofRows
private theorem box36647_15_gram749_run8_eq : (box36647_15_gram749_run0.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a4967496)) = box36647_15_gram749_run8 := by decide +kernel

private def box36647_15_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run8.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062))).map Grid.toRows)
private def box36647_15_gram749_run16 : Option (Grid 11) := box36647_15_gram749_run16Rows.map Grid.ofRows
private theorem box36647_15_gram749_run16_eq : (box36647_15_gram749_run8.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062)) = box36647_15_gram749_run16 := by decide +kernel

private def box36647_15_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run16.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a974964296))).map Grid.toRows)
private def box36647_15_gram749_run24 : Option (Grid 11) := box36647_15_gram749_run24Rows.map Grid.ofRows
private theorem box36647_15_gram749_run24_eq : (box36647_15_gram749_run16.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a974964296)) = box36647_15_gram749_run24 := by decide +kernel

private def box36647_15_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run24.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342))).map Grid.toRows)
private def box36647_15_gram749_run32 : Option (Grid 11) := box36647_15_gram749_run32Rows.map Grid.ofRows
private theorem box36647_15_gram749_run32_eq : (box36647_15_gram749_run24.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342)) = box36647_15_gram749_run32 := by decide +kernel

private def box36647_15_gram749_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run32.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a874964296))).map Grid.toRows)
private def box36647_15_gram749_run40 : Option (Grid 11) := box36647_15_gram749_run40Rows.map Grid.ofRows
private theorem box36647_15_gram749_run40_eq : (box36647_15_gram749_run32.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a874964296)) = box36647_15_gram749_run40 := by decide +kernel

private def box36647_15_gram749_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run40.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a495769498548754925481547154))).map Grid.toRows)
private def box36647_15_gram749_run48 : Option (Grid 11) := box36647_15_gram749_run48Rows.map Grid.ofRows
private theorem box36647_15_gram749_run48_eq : (box36647_15_gram749_run40.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a495769498548754925481547154)) = box36647_15_gram749_run48 := by decide +kernel

private def box36647_15_gram749_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run48.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a87496829642969276))).map Grid.toRows)
private def box36647_15_gram749_run56 : Option (Grid 11) := box36647_15_gram749_run56Rows.map Grid.ofRows
private theorem box36647_15_gram749_run56_eq : (box36647_15_gram749_run48.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a87496829642969276)) = box36647_15_gram749_run56 := by decide +kernel

private def box36647_15_gram749_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run56.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021))).map Grid.toRows)
private def box36647_15_gram749_run64 : Option (Grid 11) := box36647_15_gram749_run64Rows.map Grid.ofRows
private theorem box36647_15_gram749_run64_eq : (box36647_15_gram749_run56.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021)) = box36647_15_gram749_run64 := by decide +kernel

private def box36647_15_gram749_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run64.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052))).map Grid.toRows)
private def box36647_15_gram749_run72 : Option (Grid 11) := box36647_15_gram749_run72Rows.map Grid.ofRows
private theorem box36647_15_gram749_run72_eq : (box36647_15_gram749_run64.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052)) = box36647_15_gram749_run72 := by decide +kernel

private def box36647_15_gram749_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run72.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a1757694985487546354))).map Grid.toRows)
private def box36647_15_gram749_run80 : Option (Grid 11) := box36647_15_gram749_run80Rows.map Grid.ofRows
private theorem box36647_15_gram749_run80_eq : (box36647_15_gram749_run72.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a1757694985487546354)) = box36647_15_gram749_run80 := by decide +kernel

private def box36647_15_gram749_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run80.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a8))).map Grid.toRows)
private def box36647_15_gram749_run88 : Option (Grid 11) := box36647_15_gram749_run88Rows.map Grid.ofRows
private theorem box36647_15_gram749_run88_eq : (box36647_15_gram749_run80.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a8)) = box36647_15_gram749_run88 := by decide +kernel

private def box36647_15_gram749_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run88.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061))).map Grid.toRows)
private def box36647_15_gram749_run96 : Option (Grid 11) := box36647_15_gram749_run96Rows.map Grid.ofRows
private theorem box36647_15_gram749_run96_eq : (box36647_15_gram749_run88.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061)) = box36647_15_gram749_run96 := by decide +kernel

private def box36647_15_gram749_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run96.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a09280726152))).map Grid.toRows)
private def box36647_15_gram749_run104 : Option (Grid 11) := box36647_15_gram749_run104Rows.map Grid.ofRows
private theorem box36647_15_gram749_run104_eq : (box36647_15_gram749_run96.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a09280726152)) = box36647_15_gram749_run104 := by decide +kernel

private def box36647_15_gram749_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run104.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254))).map Grid.toRows)
private def box36647_15_gram749_run112 : Option (Grid 11) := box36647_15_gram749_run112Rows.map Grid.ofRows
private theorem box36647_15_gram749_run112_eq : (box36647_15_gram749_run104.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254)) = box36647_15_gram749_run112 := by decide +kernel

private def box36647_15_gram749_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run112.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a9))).map Grid.toRows)
private def box36647_15_gram749_run120 : Option (Grid 11) := box36647_15_gram749_run120Rows.map Grid.ofRows
private theorem box36647_15_gram749_run120_eq : (box36647_15_gram749_run112.bind (run row36647Orientation.signs 8 0x873232a17280827031608720a120a2108210321082a9)) = box36647_15_gram749_run120 := by decide +kernel

private def box36647_15_gram749_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram749_run120.bind (run row36647Orientation.signs 3 0x873232a17280))).map Grid.toRows)
private def box36647_15_gram749_run128 : Option (Grid 11) := box36647_15_gram749_run128Rows.map Grid.ofRows
private theorem box36647_15_gram749_run128_eq : (box36647_15_gram749_run120.bind (run row36647Orientation.signs 3 0x873232a17280)) = box36647_15_gram749_run128 := by decide +kernel

private theorem box36647_15_gram749_run : box36647_15_gram748_left.bind (run row36647Orientation.signs 131 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a496749642969276a46574659564865476546154) = box36647_15_gram749_run128 :=
  run_from_eq row36647Orientation.signs 8 123 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a496749642969276a46574659564865476546154 box36647_15_gram749_run0_eq (run_from_eq row36647Orientation.signs 8 115 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a4967496 box36647_15_gram749_run8_eq (run_from_eq row36647Orientation.signs 8 107 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062 box36647_15_gram749_run16_eq (run_from_eq row36647Orientation.signs 8 99 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a974964296 box36647_15_gram749_run24_eq (run_from_eq row36647Orientation.signs 8 91 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342 box36647_15_gram749_run32_eq (run_from_eq row36647Orientation.signs 8 83 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a874964296 box36647_15_gram749_run40_eq (run_from_eq row36647Orientation.signs 8 75 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a495769498548754925481547154 box36647_15_gram749_run48_eq (run_from_eq row36647Orientation.signs 8 67 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a87496829642969276 box36647_15_gram749_run56_eq (run_from_eq row36647Orientation.signs 8 59 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021 box36647_15_gram749_run64_eq (run_from_eq row36647Orientation.signs 8 51 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052 box36647_15_gram749_run72_eq (run_from_eq row36647Orientation.signs 8 43 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a1757694985487546354 box36647_15_gram749_run80_eq (run_from_eq row36647Orientation.signs 8 35 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a8 box36647_15_gram749_run88_eq (run_from_eq row36647Orientation.signs 8 27 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061 box36647_15_gram749_run96_eq (run_from_eq row36647Orientation.signs 8 19 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a09280726152 box36647_15_gram749_run104_eq (run_from_eq row36647Orientation.signs 8 11 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254 box36647_15_gram749_run112_eq (run_from_eq row36647Orientation.signs 8 3 0x873232a17280827031608720a120a2108210321082a9 box36647_15_gram749_run120_eq (box36647_15_gram749_run128_eq))))))))))))))))

def box36647_15_gram749 : Tree 11 := .close 131 0x873232a17280827031608720a120a2108210321082a963973176a17576949854875463549254725481547154a0837083a0928072615260528742a342534290a1a961a7617061504132703160821085a982a993a843a863977496a475a175769498548754635472548154715421549054708361526052a34253424081a961a76150618041a021502185a993a843a8749682964296927686a5a49576949854875492548154715421546152a342a96185a943a8749642969276769461849854925481542154a342a9614051327085a981a921a9749642967694619498549254915443729072a062706250626052a961506185a6a496749642969276a46574659564865476546154
private theorem box36647_15_gram749_checked : box36647_15_gram749.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram748_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram749_run (by decide +kernel)

private def box36647_15_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram748_right.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052a9614296925491544296619498649564))).map Grid.toRows)
private def box36647_15_gram750_run0 : Option (Grid 11) := box36647_15_gram750_run0Rows.map Grid.ofRows
private theorem box36647_15_gram750_run0_eq : (box36647_15_gram748_right.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052a9614296925491544296619498649564)) = box36647_15_gram750_run0 := by decide +kernel

private def box36647_15_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram750_run0.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052))).map Grid.toRows)
private def box36647_15_gram750_run8 : Option (Grid 11) := box36647_15_gram750_run8Rows.map Grid.ofRows
private theorem box36647_15_gram750_run8_eq : (box36647_15_gram750_run0.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052)) = box36647_15_gram750_run8 := by decide +kernel

private def box36647_15_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram750_run8.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a942969276769498549254))).map Grid.toRows)
private def box36647_15_gram750_run16 : Option (Grid 11) := box36647_15_gram750_run16Rows.map Grid.ofRows
private theorem box36647_15_gram750_run16_eq : (box36647_15_gram750_run8.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a942969276769498549254)) = box36647_15_gram750_run16 := by decide +kernel

private def box36647_15_gram750_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram750_run16.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a961))).map Grid.toRows)
private def box36647_15_gram750_run24 : Option (Grid 11) := box36647_15_gram750_run24Rows.map Grid.ofRows
private theorem box36647_15_gram750_run24_eq : (box36647_15_gram750_run16.bind (run row36647Orientation.signs 8 0x85a9749642969854925481544372615240518041502185a998542154a961)) = box36647_15_gram750_run24 := by decide +kernel

private def box36647_15_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram750_run24.bind (run row36647Orientation.signs 7 0x85a9749642969854925481544372))).map Grid.toRows)
private def box36647_15_gram750_run32 : Option (Grid 11) := box36647_15_gram750_run32Rows.map Grid.ofRows
private theorem box36647_15_gram750_run32_eq : (box36647_15_gram750_run24.bind (run row36647Orientation.signs 7 0x85a9749642969854925481544372)) = box36647_15_gram750_run32 := by decide +kernel

private theorem box36647_15_gram750_run : box36647_15_gram748_right.bind (run row36647Orientation.signs 39 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052a9614296925491544296619498649564) = box36647_15_gram750_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052a9614296925491544296619498649564 box36647_15_gram750_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052 box36647_15_gram750_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a942969276769498549254 box36647_15_gram750_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x85a9749642969854925481544372615240518041502185a998542154a961 box36647_15_gram750_run24_eq (box36647_15_gram750_run32_eq))))

private def box36647_15_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram750_run32 0 0 5 6 (161905879807453) false).map Grid.toRows)
private def box36647_15_gram750_left : Option (Grid 11) := box36647_15_gram750_leftRows.map Grid.ofRows
private theorem box36647_15_gram750_left_eq : splitChild? row36647Orientation.signs box36647_15_gram750_run32 0 0 5 6 (161905879807453) false = box36647_15_gram750_left := by decide +kernel

private def box36647_15_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram750_run32 0 0 5 6 (161905879807453) true).map Grid.toRows)
private def box36647_15_gram750_right : Option (Grid 11) := box36647_15_gram750_rightRows.map Grid.ofRows
private theorem box36647_15_gram750_right_eq : splitChild? row36647Orientation.signs box36647_15_gram750_run32 0 0 5 6 (161905879807453) true = box36647_15_gram750_right := by decide +kernel

private def box36647_15_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram750_left.bind (run row36647Orientation.signs 8 0x542121a0a120a083a34243a8a452a3428041a021a465a265))).map Grid.toRows)
private def box36647_15_gram751_run0 : Option (Grid 11) := box36647_15_gram751_run0Rows.map Grid.ofRows
private theorem box36647_15_gram751_run0_eq : (box36647_15_gram750_left.bind (run row36647Orientation.signs 8 0x542121a0a120a083a34243a8a452a3428041a021a465a265)) = box36647_15_gram751_run0 := by decide +kernel

private def box36647_15_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram751_run0.bind (run row36647Orientation.signs 4 0x542121a0a120a083))).map Grid.toRows)
private def box36647_15_gram751_run8 : Option (Grid 11) := box36647_15_gram751_run8Rows.map Grid.ofRows
private theorem box36647_15_gram751_run8_eq : (box36647_15_gram751_run0.bind (run row36647Orientation.signs 4 0x542121a0a120a083)) = box36647_15_gram751_run8 := by decide +kernel

private theorem box36647_15_gram751_run : box36647_15_gram750_left.bind (run row36647Orientation.signs 12 0x542121a0a120a083a34243a8a452a3428041a021a465a265) = box36647_15_gram751_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x542121a0a120a083a34243a8a452a3428041a021a465a265 box36647_15_gram751_run0_eq (box36647_15_gram751_run8_eq)

def box36647_15_gram751 : Tree 11 := .close 12 0x542121a0a120a083a34243a8a452a3428041a021a465a265
private theorem box36647_15_gram751_checked : box36647_15_gram751.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram750_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram751_run (by decide +kernel)

private def box36647_15_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram750_right.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a2659564985476549254915495626152a96180418210))).map Grid.toRows)
private def box36647_15_gram752_run0 : Option (Grid 11) := box36647_15_gram752_run0Rows.map Grid.ofRows
private theorem box36647_15_gram752_run0_eq : (box36647_15_gram750_right.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a2659564985476549254915495626152a96180418210)) = box36647_15_gram752_run0 := by decide +kernel

private def box36647_15_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram752_run0.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a26595649854))).map Grid.toRows)
private def box36647_15_gram752_run8 : Option (Grid 11) := box36647_15_gram752_run8Rows.map Grid.ofRows
private theorem box36647_15_gram752_run8_eq : (box36647_15_gram752_run0.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a26595649854)) = box36647_15_gram752_run8 := by decide +kernel

private def box36647_15_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram752_run8.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9))).map Grid.toRows)
private def box36647_15_gram752_run16 : Option (Grid 11) := box36647_15_gram752_run16Rows.map Grid.ofRows
private theorem box36647_15_gram752_run16_eq : (box36647_15_gram752_run8.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9)) = box36647_15_gram752_run16 := by decide +kernel

private def box36647_15_gram752_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram752_run16.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a9429692764085769498549254))).map Grid.toRows)
private def box36647_15_gram752_run24 : Option (Grid 11) := box36647_15_gram752_run24Rows.map Grid.ofRows
private theorem box36647_15_gram752_run24_eq : (box36647_15_gram752_run16.bind (run row36647Orientation.signs 8 0x40828052405250425041821085a982a9429692764085769498549254)) = box36647_15_gram752_run24 := by decide +kernel

private def box36647_15_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram752_run24.bind (run row36647Orientation.signs 6 0x408280524052504250418210))).map Grid.toRows)
private def box36647_15_gram752_run32 : Option (Grid 11) := box36647_15_gram752_run32Rows.map Grid.ofRows
private theorem box36647_15_gram752_run32_eq : (box36647_15_gram752_run24.bind (run row36647Orientation.signs 6 0x408280524052504250418210)) = box36647_15_gram752_run32 := by decide +kernel

private theorem box36647_15_gram752_run : box36647_15_gram750_right.bind (run row36647Orientation.signs 38 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a2659564985476549254915495626152a96180418210) = box36647_15_gram752_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a2659564985476549254915495626152a96180418210 box36647_15_gram752_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a26595649854 box36647_15_gram752_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9 box36647_15_gram752_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40828052405250425041821085a982a9429692764085769498549254 box36647_15_gram752_run24_eq (box36647_15_gram752_run32_eq))))

def box36647_15_gram752 : Tree 11 := .close 38 0x40828052405250425041821085a982a94296927640857694985492548154805450424081a961812085a982a9749642969276a1957465a2659564985476549254915495626152a96180418210
private theorem box36647_15_gram752_checked : box36647_15_gram752.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram750_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram752_run (by decide +kernel)

def box36647_15_gram750 : Tree 11 := .split 39 0x85a9749642969854925481544372615240518041502185a998542154a9614051502185a9429692767694985492546152215485a981a9749642969254a052a9614296925491544296619498649564 5 6 (161905879807453) box36647_15_gram751 box36647_15_gram752
private theorem box36647_15_gram750_checked : box36647_15_gram750.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram748_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram750_run box36647_15_gram750_left_eq box36647_15_gram750_right_eq box36647_15_gram751_checked box36647_15_gram752_checked

def box36647_15_gram748 : Tree 11 := .split 14 0x425121a9a961615292a121a9a9616194a964915485a6746595646154 4 6 (-188816934543098) box36647_15_gram749 box36647_15_gram750
private theorem box36647_15_gram748_checked : box36647_15_gram748.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram736_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram748_run box36647_15_gram748_left_eq box36647_15_gram748_right_eq box36647_15_gram749_checked box36647_15_gram750_checked

def box36647_15_gram736 : Tree 11 := .split 2 0xa2655062 4 5 (41473249224938) box36647_15_gram737 box36647_15_gram748
theorem box36647_15_gram736_checked : box36647_15_gram736.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram735_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram736_run box36647_15_gram736_left_eq box36647_15_gram736_right_eq box36647_15_gram737_checked box36647_15_gram748_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
