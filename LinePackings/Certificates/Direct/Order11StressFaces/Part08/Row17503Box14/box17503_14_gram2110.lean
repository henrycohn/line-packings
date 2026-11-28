module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2094_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_14_gram2110_run0 : Option (Grid 11) := box17503_14_gram2110_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2110_run0_eq : (box17503_14_gram2094_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_14_gram2110_run0 := by decide +kernel

private theorem box17503_14_gram2110_run : box17503_14_gram2094_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_14_gram2110_run0 :=
  box17503_14_gram2110_run0_eq

private def box17503_14_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2110_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2110_left : Option (Grid 11) := box17503_14_gram2110_leftRows.map Grid.ofRows
private theorem box17503_14_gram2110_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2110_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2110_left := by decide +kernel

private def box17503_14_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2110_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2110_right : Option (Grid 11) := box17503_14_gram2110_rightRows.map Grid.ofRows
private theorem box17503_14_gram2110_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2110_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2110_right := by decide +kernel

private theorem box17503_14_gram2111_run : box17503_14_gram2110_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2110_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2110_left

private def box17503_14_gram2111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2110_left 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2111_left : Option (Grid 11) := box17503_14_gram2111_leftRows.map Grid.ofRows
private theorem box17503_14_gram2111_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2110_left 0 0 1 8 (164730420639040) false = box17503_14_gram2111_left := by decide +kernel

private def box17503_14_gram2111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2110_left 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2111_right : Option (Grid 11) := box17503_14_gram2111_rightRows.map Grid.ofRows
private theorem box17503_14_gram2111_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2110_left 0 0 1 8 (164730420639040) true = box17503_14_gram2111_right := by decide +kernel

private def box17503_14_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2111_left.bind (run row17503Orientation.signs 3 0x9381a0818031))).map Grid.toRows)
private def box17503_14_gram2112_run0 : Option (Grid 11) := box17503_14_gram2112_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2112_run0_eq : (box17503_14_gram2111_left.bind (run row17503Orientation.signs 3 0x9381a0818031)) = box17503_14_gram2112_run0 := by decide +kernel

private theorem box17503_14_gram2112_run : box17503_14_gram2111_left.bind (run row17503Orientation.signs 3 0x9381a0818031) = box17503_14_gram2112_run0 :=
  box17503_14_gram2112_run0_eq

private def box17503_14_gram2112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2112_run0 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2112_left : Option (Grid 11) := box17503_14_gram2112_leftRows.map Grid.ofRows
private theorem box17503_14_gram2112_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2112_run0 0 0 1 10 (145188335813993) false = box17503_14_gram2112_left := by decide +kernel

private def box17503_14_gram2112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2112_run0 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2112_right : Option (Grid 11) := box17503_14_gram2112_rightRows.map Grid.ofRows
private theorem box17503_14_gram2112_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2112_run0 0 0 1 10 (145188335813993) true = box17503_14_gram2112_right := by decide +kernel

private def box17503_14_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2112_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1a25153a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2113_run0 : Option (Grid 11) := box17503_14_gram2113_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2113_run0_eq : (box17503_14_gram2112_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1a25153a851a8918484a140a1a381a081)) = box17503_14_gram2113_run0 := by decide +kernel

private def box17503_14_gram2113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2113_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1))).map Grid.toRows)
private def box17503_14_gram2113_run8 : Option (Grid 11) := box17503_14_gram2113_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2113_run8_eq : (box17503_14_gram2113_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1)) = box17503_14_gram2113_run8 := by decide +kernel

private def box17503_14_gram2113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2113_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0))).map Grid.toRows)
private def box17503_14_gram2113_run16 : Option (Grid 11) := box17503_14_gram2113_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2113_run16_eq : (box17503_14_gram2113_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0)) = box17503_14_gram2113_run16 := by decide +kernel

private def box17503_14_gram2113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2113_run16.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a0))).map Grid.toRows)
private def box17503_14_gram2113_run24 : Option (Grid 11) := box17503_14_gram2113_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2113_run24_eq : (box17503_14_gram2113_run16.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a0)) = box17503_14_gram2113_run24 := by decide +kernel

private def box17503_14_gram2113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2113_run24.bind (run row17503Orientation.signs 3 0x93a8a285a941))).map Grid.toRows)
private def box17503_14_gram2113_run32 : Option (Grid 11) := box17503_14_gram2113_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2113_run32_eq : (box17503_14_gram2113_run24.bind (run row17503Orientation.signs 3 0x93a8a285a941)) = box17503_14_gram2113_run32 := by decide +kernel

private theorem box17503_14_gram2113_run : box17503_14_gram2112_left.bind (run row17503Orientation.signs 35 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1a25153a851a8918484a140a1a381a081) = box17503_14_gram2113_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1a25153a851a8918484a140a1a381a081 box17503_14_gram2113_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1 box17503_14_gram2113_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0 box17503_14_gram2113_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a285a94182a0a28582a0a28582a0a285918382a0 box17503_14_gram2113_run24_eq (box17503_14_gram2113_run32_eq))))

private def box17503_14_gram2113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2113_run32 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2113_left : Option (Grid 11) := box17503_14_gram2113_leftRows.map Grid.ofRows
private theorem box17503_14_gram2113_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2113_run32 0 0 8 10 (-21905282244464) false = box17503_14_gram2113_left := by decide +kernel

private def box17503_14_gram2113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2113_run32 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2113_right : Option (Grid 11) := box17503_14_gram2113_rightRows.map Grid.ofRows
private theorem box17503_14_gram2113_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2113_run32 0 0 8 10 (-21905282244464) true = box17503_14_gram2113_right := by decide +kernel

private def box17503_14_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2113_left.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a0213053a851a850a8a28584a1a38182a032a0))).map Grid.toRows)
private def box17503_14_gram2114_run0 : Option (Grid 11) := box17503_14_gram2114_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2114_run0_eq : (box17503_14_gram2113_left.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a0213053a851a850a8a28584a1a38182a032a0)) = box17503_14_gram2114_run0 := by decide +kernel

private def box17503_14_gram2114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2114_run0.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a02130))).map Grid.toRows)
private def box17503_14_gram2114_run8 : Option (Grid 11) := box17503_14_gram2114_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2114_run8_eq : (box17503_14_gram2114_run0.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a02130)) = box17503_14_gram2114_run8 := by decide +kernel

private def box17503_14_gram2114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2114_run8.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a4429382a0324093a84298a2859285))).map Grid.toRows)
private def box17503_14_gram2114_run16 : Option (Grid 11) := box17503_14_gram2114_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2114_run16_eq : (box17503_14_gram2114_run8.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a4429382a0324093a84298a2859285)) = box17503_14_gram2114_run16 := by decide +kernel

private def box17503_14_gram2114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2114_run16.bind (run row17503Orientation.signs 5 0x934242a121303210a285))).map Grid.toRows)
private def box17503_14_gram2114_run24 : Option (Grid 11) := box17503_14_gram2114_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2114_run24_eq : (box17503_14_gram2114_run16.bind (run row17503Orientation.signs 5 0x934242a121303210a285)) = box17503_14_gram2114_run24 := by decide +kernel

private theorem box17503_14_gram2114_run : box17503_14_gram2113_left.bind (run row17503Orientation.signs 29 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a0213053a851a850a8a28584a1a38182a032a0) = box17503_14_gram2114_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a0213053a851a850a8a28584a1a38182a032a0 box17503_14_gram2114_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a02130 box17503_14_gram2114_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a121303210a28521a4429382a0324093a84298a2859285 box17503_14_gram2114_run16_eq (box17503_14_gram2114_run24_eq)))

def box17503_14_gram2114 : Tree 11 := .close 29 0x934242a121303210a28521a4429382a0324093a84298a2859285a943954354a143814251405182a0213053a851a850a8a28584a1a38182a032a0
private theorem box17503_14_gram2114_checked : box17503_14_gram2114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2113_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2114_run (by decide +kernel)

private def box17503_14_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2113_right.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a94384a140a1a3814381a08184a082a032a0))).map Grid.toRows)
private def box17503_14_gram2115_run0 : Option (Grid 11) := box17503_14_gram2115_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2115_run0_eq : (box17503_14_gram2113_right.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a94384a140a1a3814381a08184a082a032a0)) = box17503_14_gram2115_run0 := by decide +kernel

private def box17503_14_gram2115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2115_run0.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a943))).map Grid.toRows)
private def box17503_14_gram2115_run8 : Option (Grid 11) := box17503_14_gram2115_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2115_run8_eq : (box17503_14_gram2115_run0.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a943)) = box17503_14_gram2115_run8 := by decide +kernel

private def box17503_14_gram2115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2115_run8.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a02130))).map Grid.toRows)
private def box17503_14_gram2115_run16 : Option (Grid 11) := box17503_14_gram2115_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2115_run16_eq : (box17503_14_gram2115_run8.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a02130)) = box17503_14_gram2115_run16 := by decide +kernel

private def box17503_14_gram2115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2115_run16.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a0213032109184))).map Grid.toRows)
private def box17503_14_gram2115_run24 : Option (Grid 11) := box17503_14_gram2115_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2115_run24_eq : (box17503_14_gram2115_run16.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193659240519231903184a0213032109184)) = box17503_14_gram2115_run24 := by decide +kernel

private def box17503_14_gram2115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2115_run24.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193))).map Grid.toRows)
private def box17503_14_gram2115_run32 : Option (Grid 11) := box17503_14_gram2115_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2115_run32_eq : (box17503_14_gram2115_run24.bind (run row17503Orientation.signs 8 0x90629231213032109184908460542193)) = box17503_14_gram2115_run32 := by decide +kernel

private theorem box17503_14_gram2115_run : box17503_14_gram2113_right.bind (run row17503Orientation.signs 40 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a94384a140a1a3814381a08184a082a032a0) = box17503_14_gram2115_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a94384a140a1a3814381a08184a082a032a0 box17503_14_gram2115_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a943 box17503_14_gram2115_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a02130 box17503_14_gram2115_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90629231213032109184908460542193659240519231903184a0213032109184 box17503_14_gram2115_run24_eq (box17503_14_gram2115_run32_eq))))

def box17503_14_gram2115 : Tree 11 := .close 40 0x90629231213032109184908460542193659240519231903184a02130321091842193954354a14381405184a032a0213095a893a853a851a850a8a2859184a94384a140a1a3814381a08184a082a032a0
private theorem box17503_14_gram2115_checked : box17503_14_gram2115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2113_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2115_run (by decide +kernel)

def box17503_14_gram2113 : Tree 11 := .split 35 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28582a0a285a94182a0a285918382a0a2512130328582a054a1a25153a851a8918484a140a1a381a081 8 10 (-21905282244464) box17503_14_gram2114 box17503_14_gram2115
private theorem box17503_14_gram2113_checked : box17503_14_gram2113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2112_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2113_run box17503_14_gram2113_left_eq box17503_14_gram2113_right_eq box17503_14_gram2114_checked box17503_14_gram2115_checked

private def box17503_14_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2112_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a981a25151a8918484a140a1a381a041))).map Grid.toRows)
private def box17503_14_gram2116_run0 : Option (Grid 11) := box17503_14_gram2116_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2116_run0_eq : (box17503_14_gram2112_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a981a25151a8918484a140a1a381a041)) = box17503_14_gram2116_run0 := by decide +kernel

private def box17503_14_gram2116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2116_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8))).map Grid.toRows)
private def box17503_14_gram2116_run8 : Option (Grid 11) := box17503_14_gram2116_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2116_run8_eq : (box17503_14_gram2116_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8)) = box17503_14_gram2116_run8 := by decide +kernel

private def box17503_14_gram2116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2116_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2116_run16 : Option (Grid 11) := box17503_14_gram2116_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2116_run16_eq : (box17503_14_gram2116_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_14_gram2116_run16 := by decide +kernel

private def box17503_14_gram2116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2116_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2116_run24 : Option (Grid 11) := box17503_14_gram2116_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2116_run24_eq : (box17503_14_gram2116_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2116_run24 := by decide +kernel

private theorem box17503_14_gram2116_run : box17503_14_gram2112_right.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a981a25151a8918484a140a1a381a041) = box17503_14_gram2116_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a981a25151a8918484a140a1a381a041 box17503_14_gram2116_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8 box17503_14_gram2116_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_14_gram2116_run16_eq (box17503_14_gram2116_run24_eq)))

private def box17503_14_gram2116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2116_run24 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2116_left : Option (Grid 11) := box17503_14_gram2116_leftRows.map Grid.ofRows
private theorem box17503_14_gram2116_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2116_run24 0 0 8 10 (-21905282244464) false = box17503_14_gram2116_left := by decide +kernel

private def box17503_14_gram2116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2116_run24 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2116_right : Option (Grid 11) := box17503_14_gram2116_rightRows.map Grid.ofRows
private theorem box17503_14_gram2116_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2116_run24 0 0 8 10 (-21905282244464) true = box17503_14_gram2116_right := by decide +kernel

private def box17503_14_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2116_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a042a095a853a851a850a8a28584a1a381))).map Grid.toRows)
private def box17503_14_gram2117_run0 : Option (Grid 11) := box17503_14_gram2117_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2117_run0_eq : (box17503_14_gram2116_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a042a095a853a851a850a8a28584a1a381)) = box17503_14_gram2117_run0 := by decide +kernel

private def box17503_14_gram2117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2117_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a0))).map Grid.toRows)
private def box17503_14_gram2117_run8 : Option (Grid 11) := box17503_14_gram2117_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2117_run8_eq : (box17503_14_gram2117_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a0)) = box17503_14_gram2117_run8 := by decide +kernel

private def box17503_14_gram2117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2117_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a8))).map Grid.toRows)
private def box17503_14_gram2117_run16 : Option (Grid 11) := box17503_14_gram2117_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2117_run16_eq : (box17503_14_gram2117_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a8)) = box17503_14_gram2117_run16 := by decide +kernel

private theorem box17503_14_gram2117_run : box17503_14_gram2116_left.bind (run row17503Orientation.signs 24 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a042a095a853a851a850a8a28584a1a381) = box17503_14_gram2117_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a042a095a853a851a850a8a28584a1a381 box17503_14_gram2117_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a0 box17503_14_gram2117_run8_eq (box17503_14_gram2117_run16_eq))

def box17503_14_gram2117 : Tree 11 := .close 24 0x4210409821a44293905242a0324093a84298a2859285a943954354a1438182a042a095a853a851a850a8a28584a1a381
private theorem box17503_14_gram2117_checked : box17503_14_gram2117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2116_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2117_run (by decide +kernel)

private def box17503_14_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2116_right.bind (run row17503Orientation.signs 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a2859184a94384a1a3814381a08182a032a0))).map Grid.toRows)
private def box17503_14_gram2118_run0 : Option (Grid 11) := box17503_14_gram2118_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2118_run0_eq : (box17503_14_gram2116_right.bind (run row17503Orientation.signs 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a2859184a94384a1a3814381a08182a032a0)) = box17503_14_gram2118_run0 := by decide +kernel

private def box17503_14_gram2118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2118_run0.bind (run row17503Orientation.signs 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a285))).map Grid.toRows)
private def box17503_14_gram2118_run8 : Option (Grid 11) := box17503_14_gram2118_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2118_run8_eq : (box17503_14_gram2118_run0.bind (run row17503Orientation.signs 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a285)) = box17503_14_gram2118_run8 := by decide +kernel

private def box17503_14_gram2118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2118_run8.bind (run row17503Orientation.signs 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a1))).map Grid.toRows)
private def box17503_14_gram2118_run16 : Option (Grid 11) := box17503_14_gram2118_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2118_run16_eq : (box17503_14_gram2118_run8.bind (run row17503Orientation.signs 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a1)) = box17503_14_gram2118_run16 := by decide +kernel

private def box17503_14_gram2118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2118_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121303210215442939231))).map Grid.toRows)
private def box17503_14_gram2118_run24 : Option (Grid 11) := box17503_14_gram2118_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2118_run24_eq : (box17503_14_gram2118_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121303210215442939231)) = box17503_14_gram2118_run24 := by decide +kernel

private theorem box17503_14_gram2118_run : box17503_14_gram2116_right.bind (run row17503Orientation.signs 32 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a2859184a94384a1a3814381a08182a032a0) = box17503_14_gram2118_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a2859184a94384a1a3814381a08182a032a0 box17503_14_gram2118_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a285 box17503_14_gram2118_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a1 box17503_14_gram2118_run16_eq (box17503_14_gram2118_run24_eq)))

def box17503_14_gram2118 : Tree 11 := .close 32 0x934242a1a2512130321021544293923142a02130321093a842982193a94354a14381923182a032a0213093a851a8a2859184a94384a1a3814381a08182a032a0
private theorem box17503_14_gram2118_checked : box17503_14_gram2118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2116_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2118_run (by decide +kernel)

def box17503_14_gram2116 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a981a25151a8918484a140a1a381a041 8 10 (-21905282244464) box17503_14_gram2117 box17503_14_gram2118
private theorem box17503_14_gram2116_checked : box17503_14_gram2116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2112_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2116_run box17503_14_gram2116_left_eq box17503_14_gram2116_right_eq box17503_14_gram2117_checked box17503_14_gram2118_checked

def box17503_14_gram2112 : Tree 11 := .split 3 0x9381a0818031 1 10 (145188335813993) box17503_14_gram2113 box17503_14_gram2116
private theorem box17503_14_gram2112_checked : box17503_14_gram2112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2111_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2112_run box17503_14_gram2112_left_eq box17503_14_gram2112_right_eq box17503_14_gram2113_checked box17503_14_gram2116_checked

private def box17503_14_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2111_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_14_gram2119_run0 : Option (Grid 11) := box17503_14_gram2119_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2119_run0_eq : (box17503_14_gram2111_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_14_gram2119_run0 := by decide +kernel

private theorem box17503_14_gram2119_run : box17503_14_gram2111_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_14_gram2119_run0 :=
  box17503_14_gram2119_run0_eq

private def box17503_14_gram2119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2119_run0 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2119_left : Option (Grid 11) := box17503_14_gram2119_leftRows.map Grid.ofRows
private theorem box17503_14_gram2119_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2119_run0 0 0 1 10 (145188335813993) false = box17503_14_gram2119_left := by decide +kernel

private def box17503_14_gram2119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2119_run0 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2119_right : Option (Grid 11) := box17503_14_gram2119_rightRows.map Grid.ofRows
private theorem box17503_14_gram2119_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2119_run0 0 0 1 10 (145188335813993) true = box17503_14_gram2119_right := by decide +kernel

private def box17503_14_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2119_left.bind (run row17503Orientation.signs 8 0x6120213093a832544251a941213032549183425154a1438153a851a8918484a1a381))).map Grid.toRows)
private def box17503_14_gram2120_run0 : Option (Grid 11) := box17503_14_gram2120_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2120_run0_eq : (box17503_14_gram2119_left.bind (run row17503Orientation.signs 8 0x6120213093a832544251a941213032549183425154a1438153a851a8918484a1a381)) = box17503_14_gram2120_run0 := by decide +kernel

private def box17503_14_gram2120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2120_run0.bind (run row17503Orientation.signs 8 0x6120213093a832544251a941213032549183))).map Grid.toRows)
private def box17503_14_gram2120_run8 : Option (Grid 11) := box17503_14_gram2120_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2120_run8_eq : (box17503_14_gram2120_run0.bind (run row17503Orientation.signs 8 0x6120213093a832544251a941213032549183)) = box17503_14_gram2120_run8 := by decide +kernel

private def box17503_14_gram2120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2120_run8.bind (run row17503Orientation.signs 1 0x6120))).map Grid.toRows)
private def box17503_14_gram2120_run16 : Option (Grid 11) := box17503_14_gram2120_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2120_run16_eq : (box17503_14_gram2120_run8.bind (run row17503Orientation.signs 1 0x6120)) = box17503_14_gram2120_run16 := by decide +kernel

private theorem box17503_14_gram2120_run : box17503_14_gram2119_left.bind (run row17503Orientation.signs 17 0x6120213093a832544251a941213032549183425154a1438153a851a8918484a1a381) = box17503_14_gram2120_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x6120213093a832544251a941213032549183425154a1438153a851a8918484a1a381 box17503_14_gram2120_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x6120213093a832544251a941213032549183 box17503_14_gram2120_run8_eq (box17503_14_gram2120_run16_eq))

private def box17503_14_gram2120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2120_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2120_left : Option (Grid 11) := box17503_14_gram2120_leftRows.map Grid.ofRows
private theorem box17503_14_gram2120_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2120_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2120_left := by decide +kernel

private def box17503_14_gram2120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2120_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2120_right : Option (Grid 11) := box17503_14_gram2120_rightRows.map Grid.ofRows
private theorem box17503_14_gram2120_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2120_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2120_right := by decide +kernel

private def box17503_14_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2120_left.bind (run row17503Orientation.signs 8 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2121_run0 : Option (Grid 11) := box17503_14_gram2121_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2121_run0_eq : (box17503_14_gram2120_left.bind (run row17503Orientation.signs 8 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081)) = box17503_14_gram2121_run0 := by decide +kernel

private def box17503_14_gram2121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2121_run0.bind (run row17503Orientation.signs 8 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8))).map Grid.toRows)
private def box17503_14_gram2121_run8 : Option (Grid 11) := box17503_14_gram2121_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2121_run8_eq : (box17503_14_gram2121_run0.bind (run row17503Orientation.signs 8 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8)) = box17503_14_gram2121_run8 := by decide +kernel

private def box17503_14_gram2121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2121_run8.bind (run row17503Orientation.signs 8 0x40988094906290a860727296928582a097a8954354a1))).map Grid.toRows)
private def box17503_14_gram2121_run16 : Option (Grid 11) := box17503_14_gram2121_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2121_run16_eq : (box17503_14_gram2121_run8.bind (run row17503Orientation.signs 8 0x40988094906290a860727296928582a097a8954354a1)) = box17503_14_gram2121_run16 := by decide +kernel

private def box17503_14_gram2121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2121_run16.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_14_gram2121_run24 : Option (Grid 11) := box17503_14_gram2121_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2121_run24_eq : (box17503_14_gram2121_run16.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_14_gram2121_run24 := by decide +kernel

private theorem box17503_14_gram2121_run : box17503_14_gram2120_left.bind (run row17503Orientation.signs 27 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081) = box17503_14_gram2121_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081 box17503_14_gram2121_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8 box17503_14_gram2121_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906290a860727296928582a097a8954354a1 box17503_14_gram2121_run16_eq (box17503_14_gram2121_run24_eq)))

def box17503_14_gram2121 : Tree 11 := .close 27 0x40988094906290a860727296928582a097a8954354a14381a251a941215053a851a870a850a8a285918487a3918384a140a1a381a081
private theorem box17503_14_gram2121_checked : box17503_14_gram2121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2120_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2121_run (by decide +kernel)

private def box17503_14_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2120_right.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a850a8918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2122_run0 : Option (Grid 11) := box17503_14_gram2122_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run0_eq : (box17503_14_gram2120_right.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a850a8918487a3918384a140a1a381a081)) = box17503_14_gram2122_run0 := by decide +kernel

private def box17503_14_gram2122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run0.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a8))).map Grid.toRows)
private def box17503_14_gram2122_run8 : Option (Grid 11) := box17503_14_gram2122_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run8_eq : (box17503_14_gram2122_run0.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a8)) = box17503_14_gram2122_run8 := by decide +kernel

private def box17503_14_gram2122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run8.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a14381))).map Grid.toRows)
private def box17503_14_gram2122_run16 : Option (Grid 11) := box17503_14_gram2122_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run16_eq : (box17503_14_gram2122_run8.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a14381)) = box17503_14_gram2122_run16 := by decide +kernel

private def box17503_14_gram2122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run16.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a941645032402130612072964296325491839251425140519231))).map Grid.toRows)
private def box17503_14_gram2122_run24 : Option (Grid 11) := box17503_14_gram2122_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run24_eq : (box17503_14_gram2122_run16.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a941645032402130612072964296325491839251425140519231)) = box17503_14_gram2122_run24 := by decide +kernel

private def box17503_14_gram2122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run24.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120))).map Grid.toRows)
private def box17503_14_gram2122_run32 : Option (Grid 11) := box17503_14_gram2122_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run32_eq : (box17503_14_gram2122_run24.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120)) = box17503_14_gram2122_run32 := by decide +kernel

private def box17503_14_gram2122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run32.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072))).map Grid.toRows)
private def box17503_14_gram2122_run40 : Option (Grid 11) := box17503_14_gram2122_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run40_eq : (box17503_14_gram2122_run32.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072)) = box17503_14_gram2122_run40 := by decide +kernel

private def box17503_14_gram2122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run40.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098))).map Grid.toRows)
private def box17503_14_gram2122_run48 : Option (Grid 11) := box17503_14_gram2122_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run48_eq : (box17503_14_gram2122_run40.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098)) = box17503_14_gram2122_run48 := by decide +kernel

private def box17503_14_gram2122_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2122_run48.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a1))).map Grid.toRows)
private def box17503_14_gram2122_run56 : Option (Grid 11) := box17503_14_gram2122_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2122_run56_eq : (box17503_14_gram2122_run48.bind (run row17503Orientation.signs 8 0x109891a490a4a0948094905250a140a1)) = box17503_14_gram2122_run56 := by decide +kernel

private theorem box17503_14_gram2122_run : box17503_14_gram2120_right.bind (run row17503Orientation.signs 64 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a850a8918487a3918384a140a1a381a081) = box17503_14_gram2122_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a850a8918487a3918384a140a1a381a081 box17503_14_gram2122_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a8 box17503_14_gram2122_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a14381 box17503_14_gram2122_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a941645032402130612072964296325491839251425140519231 box17503_14_gram2122_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120 box17503_14_gram2122_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072 box17503_14_gram2122_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098 box17503_14_gram2122_run48_eq (box17503_14_gram2122_run56_eq)))))))

def box17503_14_gram2122 : Tree 11 := .close 64 0x109891a490a4a0948094905250a140a192519541a0418490a980958091804098906292313240213090a8429660546072657192514251a9416450324021306120729642963254918392514251405192316450213097a893a83254954354a1438165714251a94195a875a853a851a870a850a8918487a3918384a140a1a381a081
private theorem box17503_14_gram2122_checked : box17503_14_gram2122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2120_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2122_run (by decide +kernel)

def box17503_14_gram2120 : Tree 11 := .split 17 0x6120213093a832544251a941213032549183425154a1438153a851a8918484a1a381 8 10 (-21905282244464) box17503_14_gram2121 box17503_14_gram2122
private theorem box17503_14_gram2120_checked : box17503_14_gram2120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2119_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2120_run box17503_14_gram2120_left_eq box17503_14_gram2120_right_eq box17503_14_gram2121_checked box17503_14_gram2122_checked

private def box17503_14_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2119_right.bind (run row17503Orientation.signs 3 0x9184918384a1))).map Grid.toRows)
private def box17503_14_gram2123_run0 : Option (Grid 11) := box17503_14_gram2123_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2123_run0_eq : (box17503_14_gram2119_right.bind (run row17503Orientation.signs 3 0x9184918384a1)) = box17503_14_gram2123_run0 := by decide +kernel

private theorem box17503_14_gram2123_run : box17503_14_gram2119_right.bind (run row17503Orientation.signs 3 0x9184918384a1) = box17503_14_gram2123_run0 :=
  box17503_14_gram2123_run0_eq

private def box17503_14_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2123_run0 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2123_left : Option (Grid 11) := box17503_14_gram2123_leftRows.map Grid.ofRows
private theorem box17503_14_gram2123_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2123_run0 0 0 8 10 (-21905282244464) false = box17503_14_gram2123_left := by decide +kernel

private def box17503_14_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2123_run0 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2123_right : Option (Grid 11) := box17503_14_gram2123_rightRows.map Grid.ofRows
private theorem box17503_14_gram2123_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2123_run0 0 0 8 10 (-21905282244464) true = box17503_14_gram2123_right := by decide +kernel

private def box17503_14_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2123_left.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram2124_run0 : Option (Grid 11) := box17503_14_gram2124_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2124_run0_eq : (box17503_14_gram2123_left.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081a941)) = box17503_14_gram2124_run0 := by decide +kernel

private def box17503_14_gram2124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2124_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a8))).map Grid.toRows)
private def box17503_14_gram2124_run8 : Option (Grid 11) := box17503_14_gram2124_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2124_run8_eq : (box17503_14_gram2124_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a8)) = box17503_14_gram2124_run8 := by decide +kernel

private def box17503_14_gram2124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2124_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8))).map Grid.toRows)
private def box17503_14_gram2124_run16 : Option (Grid 11) := box17503_14_gram2124_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2124_run16_eq : (box17503_14_gram2124_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8)) = box17503_14_gram2124_run16 := by decide +kernel

private def box17503_14_gram2124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2124_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a9809580))).map Grid.toRows)
private def box17503_14_gram2124_run24 : Option (Grid 11) := box17503_14_gram2124_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2124_run24_eq : (box17503_14_gram2124_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a9809580)) = box17503_14_gram2124_run24 := by decide +kernel

private theorem box17503_14_gram2124_run : box17503_14_gram2123_left.bind (run row17503Orientation.signs 32 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081a941) = box17503_14_gram2124_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081a941 box17503_14_gram2124_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a8 box17503_14_gram2124_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8 box17503_14_gram2124_run16_eq (box17503_14_gram2124_run24_eq)))

def box17503_14_gram2124 : Tree 11 := .close 32 0x905290a150a1a9419541a041a98095809180409890529285918382a093a890a8a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081a941
private theorem box17503_14_gram2124_checked : box17503_14_gram2124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2123_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2124_run (by decide +kernel)

private def box17503_14_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2123_right.bind (run row17503Orientation.signs 8 0x93a8325454a14251a94151a454a1438195a853a851a884a1a381))).map Grid.toRows)
private def box17503_14_gram2125_run0 : Option (Grid 11) := box17503_14_gram2125_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2125_run0_eq : (box17503_14_gram2123_right.bind (run row17503Orientation.signs 8 0x93a8325454a14251a94151a454a1438195a853a851a884a1a381)) = box17503_14_gram2125_run0 := by decide +kernel

private def box17503_14_gram2125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2125_run0.bind (run row17503Orientation.signs 5 0x93a8325454a14251a941))).map Grid.toRows)
private def box17503_14_gram2125_run8 : Option (Grid 11) := box17503_14_gram2125_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2125_run8_eq : (box17503_14_gram2125_run0.bind (run row17503Orientation.signs 5 0x93a8325454a14251a941)) = box17503_14_gram2125_run8 := by decide +kernel

private theorem box17503_14_gram2125_run : box17503_14_gram2123_right.bind (run row17503Orientation.signs 13 0x93a8325454a14251a94151a454a1438195a853a851a884a1a381) = box17503_14_gram2125_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8325454a14251a94151a454a1438195a853a851a884a1a381 box17503_14_gram2125_run0_eq (box17503_14_gram2125_run8_eq)

private def box17503_14_gram2125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2125_run8 0 0 1 8 (170719635519247) false).map Grid.toRows)
private def box17503_14_gram2125_left : Option (Grid 11) := box17503_14_gram2125_leftRows.map Grid.ofRows
private theorem box17503_14_gram2125_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2125_run8 0 0 1 8 (170719635519247) false = box17503_14_gram2125_left := by decide +kernel

private def box17503_14_gram2125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2125_run8 0 0 1 8 (170719635519247) true).map Grid.toRows)
private def box17503_14_gram2125_right : Option (Grid 11) := box17503_14_gram2125_rightRows.map Grid.ofRows
private theorem box17503_14_gram2125_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2125_run8 0 0 1 8 (170719635519247) true = box17503_14_gram2125_right := by decide +kernel

private def box17503_14_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2125_left.bind (run row17503Orientation.signs 8 0x809490524081923132a0a250215050a89184954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2126_run0 : Option (Grid 11) := box17503_14_gram2126_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2126_run0_eq : (box17503_14_gram2125_left.bind (run row17503Orientation.signs 8 0x809490524081923132a0a250215050a89184954384a1a3814381a0818031)) = box17503_14_gram2126_run0 := by decide +kernel

private def box17503_14_gram2126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2126_run0.bind (run row17503Orientation.signs 7 0x809490524081923132a0a2502150))).map Grid.toRows)
private def box17503_14_gram2126_run8 : Option (Grid 11) := box17503_14_gram2126_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2126_run8_eq : (box17503_14_gram2126_run0.bind (run row17503Orientation.signs 7 0x809490524081923132a0a2502150)) = box17503_14_gram2126_run8 := by decide +kernel

private theorem box17503_14_gram2126_run : box17503_14_gram2125_left.bind (run row17503Orientation.signs 15 0x809490524081923132a0a250215050a89184954384a1a3814381a0818031) = box17503_14_gram2126_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490524081923132a0a250215050a89184954384a1a3814381a0818031 box17503_14_gram2126_run0_eq (box17503_14_gram2126_run8_eq)

def box17503_14_gram2126 : Tree 11 := .close 15 0x809490524081923132a0a250215050a89184954384a1a3814381a0818031
private theorem box17503_14_gram2126_checked : box17503_14_gram2126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2125_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2126_run (by decide +kernel)

private def box17503_14_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2125_right.bind (run row17503Orientation.signs 8 0x809440939052438192312150324093a851a890a850a89184a943954384a140a1a3814381a081425180312130))).map Grid.toRows)
private def box17503_14_gram2127_run0 : Option (Grid 11) := box17503_14_gram2127_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2127_run0_eq : (box17503_14_gram2125_right.bind (run row17503Orientation.signs 8 0x809440939052438192312150324093a851a890a850a89184a943954384a140a1a3814381a081425180312130)) = box17503_14_gram2127_run0 := by decide +kernel

private def box17503_14_gram2127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2127_run0.bind (run row17503Orientation.signs 8 0x809440939052438192312150324093a851a890a850a89184a9439543))).map Grid.toRows)
private def box17503_14_gram2127_run8 : Option (Grid 11) := box17503_14_gram2127_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2127_run8_eq : (box17503_14_gram2127_run0.bind (run row17503Orientation.signs 8 0x809440939052438192312150324093a851a890a850a89184a9439543)) = box17503_14_gram2127_run8 := by decide +kernel

private def box17503_14_gram2127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2127_run8.bind (run row17503Orientation.signs 6 0x809440939052438192312150))).map Grid.toRows)
private def box17503_14_gram2127_run16 : Option (Grid 11) := box17503_14_gram2127_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2127_run16_eq : (box17503_14_gram2127_run8.bind (run row17503Orientation.signs 6 0x809440939052438192312150)) = box17503_14_gram2127_run16 := by decide +kernel

private theorem box17503_14_gram2127_run : box17503_14_gram2125_right.bind (run row17503Orientation.signs 22 0x809440939052438192312150324093a851a890a850a89184a943954384a140a1a3814381a081425180312130) = box17503_14_gram2127_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809440939052438192312150324093a851a890a850a89184a943954384a140a1a3814381a081425180312130 box17503_14_gram2127_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809440939052438192312150324093a851a890a850a89184a9439543 box17503_14_gram2127_run8_eq (box17503_14_gram2127_run16_eq))

def box17503_14_gram2127 : Tree 11 := .close 22 0x809440939052438192312150324093a851a890a850a89184a943954384a140a1a3814381a081425180312130
private theorem box17503_14_gram2127_checked : box17503_14_gram2127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2125_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2127_run (by decide +kernel)

def box17503_14_gram2125 : Tree 11 := .split 13 0x93a8325454a14251a94151a454a1438195a853a851a884a1a381 1 8 (170719635519247) box17503_14_gram2126 box17503_14_gram2127
private theorem box17503_14_gram2125_checked : box17503_14_gram2125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2123_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2125_run box17503_14_gram2125_left_eq box17503_14_gram2125_right_eq box17503_14_gram2126_checked box17503_14_gram2127_checked

def box17503_14_gram2123 : Tree 11 := .split 3 0x9184918384a1 8 10 (-21905282244464) box17503_14_gram2124 box17503_14_gram2125
private theorem box17503_14_gram2123_checked : box17503_14_gram2123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2119_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2123_run box17503_14_gram2123_left_eq box17503_14_gram2123_right_eq box17503_14_gram2124_checked box17503_14_gram2125_checked

def box17503_14_gram2119 : Tree 11 := .split 2 0x93818031 1 10 (145188335813993) box17503_14_gram2120 box17503_14_gram2123
private theorem box17503_14_gram2119_checked : box17503_14_gram2119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2111_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2119_run box17503_14_gram2119_left_eq box17503_14_gram2119_right_eq box17503_14_gram2120_checked box17503_14_gram2123_checked

def box17503_14_gram2111 : Tree 11 := .split 0 0x0 1 8 (164730420639040) box17503_14_gram2112 box17503_14_gram2119
private theorem box17503_14_gram2111_checked : box17503_14_gram2111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2110_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2111_run box17503_14_gram2111_left_eq box17503_14_gram2111_right_eq box17503_14_gram2112_checked box17503_14_gram2119_checked

private def box17503_14_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2110_right.bind (run row17503Orientation.signs 8 0x3254425121303254425154a1438153a851a8a28584a1a381))).map Grid.toRows)
private def box17503_14_gram2128_run0 : Option (Grid 11) := box17503_14_gram2128_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2128_run0_eq : (box17503_14_gram2110_right.bind (run row17503Orientation.signs 8 0x3254425121303254425154a1438153a851a8a28584a1a381)) = box17503_14_gram2128_run0 := by decide +kernel

private def box17503_14_gram2128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2128_run0.bind (run row17503Orientation.signs 4 0x3254425121303254))).map Grid.toRows)
private def box17503_14_gram2128_run8 : Option (Grid 11) := box17503_14_gram2128_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2128_run8_eq : (box17503_14_gram2128_run0.bind (run row17503Orientation.signs 4 0x3254425121303254)) = box17503_14_gram2128_run8 := by decide +kernel

private theorem box17503_14_gram2128_run : box17503_14_gram2110_right.bind (run row17503Orientation.signs 12 0x3254425121303254425154a1438153a851a8a28584a1a381) = box17503_14_gram2128_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x3254425121303254425154a1438153a851a8a28584a1a381 box17503_14_gram2128_run0_eq (box17503_14_gram2128_run8_eq)

private def box17503_14_gram2128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2128_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2128_left : Option (Grid 11) := box17503_14_gram2128_leftRows.map Grid.ofRows
private theorem box17503_14_gram2128_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2128_run8 0 0 1 8 (164730420639040) false = box17503_14_gram2128_left := by decide +kernel

private def box17503_14_gram2128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2128_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2128_right : Option (Grid 11) := box17503_14_gram2128_rightRows.map Grid.ofRows
private theorem box17503_14_gram2128_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2128_run8 0 0 1 8 (164730420639040) true = box17503_14_gram2128_right := by decide +kernel

private def box17503_14_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2128_left.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3918384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2129_run0 : Option (Grid 11) := box17503_14_gram2129_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run0_eq : (box17503_14_gram2128_left.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3918384a140a1a38193814381a0818031)) = box17503_14_gram2129_run0 := by decide +kernel

private def box17503_14_gram2129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run0.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3))).map Grid.toRows)
private def box17503_14_gram2129_run8 : Option (Grid 11) := box17503_14_gram2129_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run8_eq : (box17503_14_gram2129_run0.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3)) = box17503_14_gram2129_run8 := by decide +kernel

private def box17503_14_gram2129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run8.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130))).map Grid.toRows)
private def box17503_14_gram2129_run16 : Option (Grid 11) := box17503_14_gram2129_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run16_eq : (box17503_14_gram2129_run8.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130)) = box17503_14_gram2129_run16 := by decide +kernel

private def box17503_14_gram2129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run16.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381))).map Grid.toRows)
private def box17503_14_gram2129_run24 : Option (Grid 11) := box17503_14_gram2129_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run24_eq : (box17503_14_gram2129_run16.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381)) = box17503_14_gram2129_run24 := by decide +kernel

private def box17503_14_gram2129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run24.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a8429686949184325443816571425192314031))).map Grid.toRows)
private def box17503_14_gram2129_run32 : Option (Grid 11) := box17503_14_gram2129_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run32_eq : (box17503_14_gram2129_run24.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a8429686949184325443816571425192314031)) = box17503_14_gram2129_run32 := by decide +kernel

private def box17503_14_gram2129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run32.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a84296))).map Grid.toRows)
private def box17503_14_gram2129_run40 : Option (Grid 11) := box17503_14_gram2129_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run40_eq : (box17503_14_gram2129_run32.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a84296)) = box17503_14_gram2129_run40 := by decide +kernel

private def box17503_14_gram2129_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run40.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a941))).map Grid.toRows)
private def box17503_14_gram2129_run48 : Option (Grid 11) := box17503_14_gram2129_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run48_eq : (box17503_14_gram2129_run40.bind (run row17503Orientation.signs 8 0x43104098906292313240213093a860a8429686944251a941)) = box17503_14_gram2129_run48 := by decide +kernel

private def box17503_14_gram2129_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2129_run48.bind (run row17503Orientation.signs 4 0x4310409890629231))).map Grid.toRows)
private def box17503_14_gram2129_run56 : Option (Grid 11) := box17503_14_gram2129_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2129_run56_eq : (box17503_14_gram2129_run48.bind (run row17503Orientation.signs 4 0x4310409890629231)) = box17503_14_gram2129_run56 := by decide +kernel

private theorem box17503_14_gram2129_run : box17503_14_gram2128_left.bind (run row17503Orientation.signs 60 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3918384a140a1a38193814381a0818031) = box17503_14_gram2129_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3918384a140a1a38193814381a0818031 box17503_14_gram2129_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3 box17503_14_gram2129_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130 box17503_14_gram2129_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381 box17503_14_gram2129_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a8429686949184325443816571425192314031 box17503_14_gram2129_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a84296 box17503_14_gram2129_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x43104098906292313240213093a860a8429686944251a941 box17503_14_gram2129_run48_eq (box17503_14_gram2129_run56_eq)))))))

def box17503_14_gram2129 : Tree 11 := .close 60 0x43104098906292313240213093a860a8429686944251a9419231403184a064503240213060a842968694918432544381657142519231403184a054a0645021306120325491839381438140816571425184a054a021a02130612075a853a851a850a89184325487a3918384a140a1a38193814381a0818031
private theorem box17503_14_gram2129_checked : box17503_14_gram2129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2128_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2129_run (by decide +kernel)

private def box17503_14_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2128_right.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a3918384a1a38193814381a081425180312130))).map Grid.toRows)
private def box17503_14_gram2130_run0 : Option (Grid 11) := box17503_14_gram2130_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run0_eq : (box17503_14_gram2128_right.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a3918384a1a38193814381a081425180312130)) = box17503_14_gram2130_run0 := by decide +kernel

private def box17503_14_gram2130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run0.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a39183))).map Grid.toRows)
private def box17503_14_gram2130_run8 : Option (Grid 11) := box17503_14_gram2130_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run8_eq : (box17503_14_gram2130_run0.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a39183)) = box17503_14_gram2130_run8 := by decide +kernel

private def box17503_14_gram2130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run8.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a94121306120))).map Grid.toRows)
private def box17503_14_gram2130_run16 : Option (Grid 11) := box17503_14_gram2130_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run16_eq : (box17503_14_gram2130_run8.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a94121306120)) = box17503_14_gram2130_run16 := by decide +kernel

private def box17503_14_gram2130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run16.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a56054))).map Grid.toRows)
private def box17503_14_gram2130_run24 : Option (Grid 11) := box17503_14_gram2130_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run24_eq : (box17503_14_gram2130_run16.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a56054)) = box17503_14_gram2130_run24 := by decide +kernel

private def box17503_14_gram2130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run24.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a980645032402130612042963254605491839062657142519231645032402130612042963254605465714251))).map Grid.toRows)
private def box17503_14_gram2130_run32 : Option (Grid 11) := box17503_14_gram2130_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run32_eq : (box17503_14_gram2130_run24.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a980645032402130612042963254605491839062657142519231645032402130612042963254605465714251)) = box17503_14_gram2130_run32 := by decide +kernel

private def box17503_14_gram2130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run32.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450))).map Grid.toRows)
private def box17503_14_gram2130_run40 : Option (Grid 11) := box17503_14_gram2130_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run40_eq : (box17503_14_gram2130_run32.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450)) = box17503_14_gram2130_run40 := by decide +kernel

private def box17503_14_gram2130_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run40.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a98064503240213061204296))).map Grid.toRows)
private def box17503_14_gram2130_run48 : Option (Grid 11) := box17503_14_gram2130_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run48_eq : (box17503_14_gram2130_run40.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a98064503240213061204296)) = box17503_14_gram2130_run48 := by decide +kernel

private def box17503_14_gram2130_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run48.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571))).map Grid.toRows)
private def box17503_14_gram2130_run56 : Option (Grid 11) := box17503_14_gram2130_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run56_eq : (box17503_14_gram2130_run48.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571)) = box17503_14_gram2130_run56 := by decide +kernel

private def box17503_14_gram2130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2130_run56.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a940))).map Grid.toRows)
private def box17503_14_gram2130_run64 : Option (Grid 11) := box17503_14_gram2130_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2130_run64_eq : (box17503_14_gram2130_run56.bind (run row17503Orientation.signs 8 0x8091918090a891a490629231a980a940)) = box17503_14_gram2130_run64 := by decide +kernel

private theorem box17503_14_gram2130_run : box17503_14_gram2128_right.bind (run row17503Orientation.signs 72 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a3918384a1a38193814381a081425180312130) = box17503_14_gram2130_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a3918384a1a38193814381a081425180312130 box17503_14_gram2130_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a39183 box17503_14_gram2130_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a94121306120 box17503_14_gram2130_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a56054 box17503_14_gram2130_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a980645032402130612042963254605491839062657142519231645032402130612042963254605465714251 box17503_14_gram2130_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450 box17503_14_gram2130_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a98064503240213061204296 box17503_14_gram2130_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571 box17503_14_gram2130_run56_eq (box17503_14_gram2130_run64_eq))))))))

def box17503_14_gram2130 : Tree 11 := .close 72 0x8091918090a891a490629231a980a9403240213090a8429691a4605490626571a9419231a9806450324021306120429632546054918390626571425192316450324021306120429632546054657142514051923164502130612093a832a5605454a1438140816571a251a9412130612075a853a851a850a89184325487a3918384a1a38193814381a081425180312130
private theorem box17503_14_gram2130_checked : box17503_14_gram2130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2128_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2130_run (by decide +kernel)

def box17503_14_gram2128 : Tree 11 := .split 12 0x3254425121303254425154a1438153a851a8a28584a1a381 1 8 (164730420639040) box17503_14_gram2129 box17503_14_gram2130
private theorem box17503_14_gram2128_checked : box17503_14_gram2128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2110_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2128_run box17503_14_gram2128_left_eq box17503_14_gram2128_right_eq box17503_14_gram2129_checked box17503_14_gram2130_checked

def box17503_14_gram2110 : Tree 11 := .split 2 0x51a4a041 8 10 (-15741129565987) box17503_14_gram2111 box17503_14_gram2128
theorem box17503_14_gram2110_checked : box17503_14_gram2110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2094_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2110_run box17503_14_gram2110_left_eq box17503_14_gram2110_right_eq box17503_14_gram2111_checked box17503_14_gram2128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
