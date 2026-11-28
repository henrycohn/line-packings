module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram357_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_9_gram358_run0 : Option (Grid 11) := box36647_9_gram358_run0Rows.map Grid.ofRows
private theorem box36647_9_gram358_run0_eq : (box36647_9_gram357_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_9_gram358_run0 := by decide +kernel

private theorem box36647_9_gram358_run : box36647_9_gram357_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_9_gram358_run0 :=
  box36647_9_gram358_run0_eq

private def box36647_9_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram358_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram358_left : Option (Grid 11) := box36647_9_gram358_leftRows.map Grid.ofRows
private theorem box36647_9_gram358_left_eq : splitChild? row36647Orientation.signs box36647_9_gram358_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram358_left := by decide +kernel

private def box36647_9_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram358_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram358_right : Option (Grid 11) := box36647_9_gram358_rightRows.map Grid.ofRows
private theorem box36647_9_gram358_right_eq : splitChild? row36647Orientation.signs box36647_9_gram358_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram358_right := by decide +kernel

private def box36647_9_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram358_left.bind (run row36647Orientation.signs 4 0x82a68694a9649864))).map Grid.toRows)
private def box36647_9_gram359_run0 : Option (Grid 11) := box36647_9_gram359_run0Rows.map Grid.ofRows
private theorem box36647_9_gram359_run0_eq : (box36647_9_gram358_left.bind (run row36647Orientation.signs 4 0x82a68694a9649864)) = box36647_9_gram359_run0 := by decide +kernel

private theorem box36647_9_gram359_run : box36647_9_gram358_left.bind (run row36647Orientation.signs 4 0x82a68694a9649864) = box36647_9_gram359_run0 :=
  box36647_9_gram359_run0_eq

private def box36647_9_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram359_run0 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram359_left : Option (Grid 11) := box36647_9_gram359_leftRows.map Grid.ofRows
private theorem box36647_9_gram359_left_eq : splitChild? row36647Orientation.signs box36647_9_gram359_run0 0 0 5 6 (160793880264098) false = box36647_9_gram359_left := by decide +kernel

private def box36647_9_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram359_run0 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram359_right : Option (Grid 11) := box36647_9_gram359_rightRows.map Grid.ofRows
private theorem box36647_9_gram359_right_eq : splitChild? row36647Orientation.signs box36647_9_gram359_run0 0 0 5 6 (160793880264098) true = box36647_9_gram359_right := by decide +kernel

private def box36647_9_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram359_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_9_gram360_run0 : Option (Grid 11) := box36647_9_gram360_run0Rows.map Grid.ofRows
private theorem box36647_9_gram360_run0_eq : (box36647_9_gram359_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_9_gram360_run0 := by decide +kernel

private theorem box36647_9_gram360_run : box36647_9_gram359_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_9_gram360_run0 :=
  box36647_9_gram360_run0_eq

private def box36647_9_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram360_run0 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram360_left : Option (Grid 11) := box36647_9_gram360_leftRows.map Grid.ofRows
private theorem box36647_9_gram360_left_eq : splitChild? row36647Orientation.signs box36647_9_gram360_run0 0 0 4 5 (9903862959273) false = box36647_9_gram360_left := by decide +kernel

private def box36647_9_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram360_run0 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram360_right : Option (Grid 11) := box36647_9_gram360_rightRows.map Grid.ofRows
private theorem box36647_9_gram360_right_eq : splitChild? row36647Orientation.signs box36647_9_gram360_run0 0 0 4 5 (9903862959273) true = box36647_9_gram360_right := by decide +kernel

private def box36647_9_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram360_left.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154a4654265619495649154506260525041))).map Grid.toRows)
private def box36647_9_gram361_run0 : Option (Grid 11) := box36647_9_gram361_run0Rows.map Grid.ofRows
private theorem box36647_9_gram361_run0_eq : (box36647_9_gram360_left.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154a4654265619495649154506260525041)) = box36647_9_gram361_run0 := by decide +kernel

private def box36647_9_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run0.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154))).map Grid.toRows)
private def box36647_9_gram361_run8 : Option (Grid 11) := box36647_9_gram361_run8Rows.map Grid.ofRows
private theorem box36647_9_gram361_run8_eq : (box36647_9_gram361_run0.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154)) = box36647_9_gram361_run8 := by decide +kernel

private def box36647_9_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run8.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a68654))).map Grid.toRows)
private def box36647_9_gram361_run16 : Option (Grid 11) := box36647_9_gram361_run16Rows.map Grid.ofRows
private theorem box36647_9_gram361_run16_eq : (box36647_9_gram361_run8.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a68654)) = box36647_9_gram361_run16 := by decide +kernel

private def box36647_9_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run16.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6))).map Grid.toRows)
private def box36647_9_gram361_run24 : Option (Grid 11) := box36647_9_gram361_run24Rows.map Grid.ofRows
private theorem box36647_9_gram361_run24_eq : (box36647_9_gram361_run16.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6)) = box36647_9_gram361_run24 := by decide +kernel

private def box36647_9_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run24.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542))).map Grid.toRows)
private def box36647_9_gram361_run32 : Option (Grid 11) := box36647_9_gram361_run32Rows.map Grid.ofRows
private theorem box36647_9_gram361_run32_eq : (box36647_9_gram361_run24.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542)) = box36647_9_gram361_run32 := by decide +kernel

private def box36647_9_gram361_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run32.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052))).map Grid.toRows)
private def box36647_9_gram361_run40 : Option (Grid 11) := box36647_9_gram361_run40Rows.map Grid.ofRows
private theorem box36647_9_gram361_run40_eq : (box36647_9_gram361_run32.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052)) = box36647_9_gram361_run40 := by decide +kernel

private def box36647_9_gram361_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run40.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a6))).map Grid.toRows)
private def box36647_9_gram361_run48 : Option (Grid 11) := box36647_9_gram361_run48Rows.map Grid.ofRows
private theorem box36647_9_gram361_run48_eq : (box36647_9_gram361_run40.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a6)) = box36647_9_gram361_run48 := by decide +kernel

private def box36647_9_gram361_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run48.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5))).map Grid.toRows)
private def box36647_9_gram361_run56 : Option (Grid 11) := box36647_9_gram361_run56Rows.map Grid.ofRows
private theorem box36647_9_gram361_run56_eq : (box36647_9_gram361_run48.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5)) = box36647_9_gram361_run56 := by decide +kernel

private def box36647_9_gram361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run56.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052))).map Grid.toRows)
private def box36647_9_gram361_run64 : Option (Grid 11) := box36647_9_gram361_run64Rows.map Grid.ofRows
private theorem box36647_9_gram361_run64_eq : (box36647_9_gram361_run56.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052)) = box36647_9_gram361_run64 := by decide +kernel

private def box36647_9_gram361_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run64.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384))).map Grid.toRows)
private def box36647_9_gram361_run72 : Option (Grid 11) := box36647_9_gram361_run72Rows.map Grid.ofRows
private theorem box36647_9_gram361_run72_eq : (box36647_9_gram361_run64.bind (run row36647Orientation.signs 8 0x823121a032808160316063208210a098a98686a580656384)) = box36647_9_gram361_run72 := by decide +kernel

private def box36647_9_gram361_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram361_run72.bind (run row36647Orientation.signs 4 0x823121a032808160))).map Grid.toRows)
private def box36647_9_gram361_run80 : Option (Grid 11) := box36647_9_gram361_run80Rows.map Grid.ofRows
private theorem box36647_9_gram361_run80_eq : (box36647_9_gram361_run72.bind (run row36647Orientation.signs 4 0x823121a032808160)) = box36647_9_gram361_run80 := by decide +kernel

private theorem box36647_9_gram361_run : box36647_9_gram360_left.bind (run row36647Orientation.signs 84 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154a4654265619495649154506260525041) = box36647_9_gram361_run80 :=
  run_from_eq row36647Orientation.signs 8 76 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154a4654265619495649154506260525041 box36647_9_gram361_run0_eq (run_from_eq row36647Orientation.signs 8 68 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154 box36647_9_gram361_run8_eq (run_from_eq row36647Orientation.signs 8 60 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a68654 box36647_9_gram361_run16_eq (run_from_eq row36647Orientation.signs 8 52 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6 box36647_9_gram361_run24_eq (run_from_eq row36647Orientation.signs 8 44 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542 box36647_9_gram361_run32_eq (run_from_eq row36647Orientation.signs 8 36 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052 box36647_9_gram361_run40_eq (run_from_eq row36647Orientation.signs 8 28 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a6 box36647_9_gram361_run48_eq (run_from_eq row36647Orientation.signs 8 20 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5 box36647_9_gram361_run56_eq (run_from_eq row36647Orientation.signs 8 12 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052 box36647_9_gram361_run64_eq (run_from_eq row36647Orientation.signs 8 4 0x823121a032808160316063208210a098a98686a580656384 box36647_9_gram361_run72_eq (box36647_9_gram361_run80_eq))))))))))

def box36647_9_gram361 : Tree 11 := .close 84 0x823121a032808160316063208210a098a98686a580656384a084985482548154215490545062a052605240528542904185a69586508686a5428580655062605285423180821085a650864285985486548154215450626052821085a6508642858065865481548542821085a68654815480548542821085a6865482548154805485a6865485a686546052405185a68065865485a686a42154a4654265619495649154506260525041
private theorem box36647_9_gram361_checked : box36647_9_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram360_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram361_run (by decide +kernel)

private def box36647_9_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram360_right.bind (run row36647Orientation.signs 3 0x915495648154))).map Grid.toRows)
private def box36647_9_gram362_run0 : Option (Grid 11) := box36647_9_gram362_run0Rows.map Grid.ofRows
private theorem box36647_9_gram362_run0_eq : (box36647_9_gram360_right.bind (run row36647Orientation.signs 3 0x915495648154)) = box36647_9_gram362_run0 := by decide +kernel

private theorem box36647_9_gram362_run : box36647_9_gram360_right.bind (run row36647Orientation.signs 3 0x915495648154) = box36647_9_gram362_run0 :=
  box36647_9_gram362_run0_eq

private def box36647_9_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram362_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram362_left : Option (Grid 11) := box36647_9_gram362_leftRows.map Grid.ofRows
private theorem box36647_9_gram362_left_eq : splitChild? row36647Orientation.signs box36647_9_gram362_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram362_left := by decide +kernel

private def box36647_9_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram362_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram362_right : Option (Grid 11) := box36647_9_gram362_rightRows.map Grid.ofRows
private theorem box36647_9_gram362_right_eq : splitChild? row36647Orientation.signs box36647_9_gram362_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram362_right := by decide +kernel

private def box36647_9_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram362_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68065865450626052506185a621a686a461949154a465869495646154))).map Grid.toRows)
private def box36647_9_gram363_run0 : Option (Grid 11) := box36647_9_gram363_run0Rows.map Grid.ofRows
private theorem box36647_9_gram363_run0_eq : (box36647_9_gram362_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68065865450626052506185a621a686a461949154a465869495646154)) = box36647_9_gram363_run0 := by decide +kernel

private def box36647_9_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram363_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68065865450626052506185a6))).map Grid.toRows)
private def box36647_9_gram363_run8 : Option (Grid 11) := box36647_9_gram363_run8Rows.map Grid.ofRows
private theorem box36647_9_gram363_run8_eq : (box36647_9_gram363_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68065865450626052506185a6)) = box36647_9_gram363_run8 := by decide +kernel

private def box36647_9_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram363_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_9_gram363_run16 : Option (Grid 11) := box36647_9_gram363_run16Rows.map Grid.ofRows
private theorem box36647_9_gram363_run16_eq : (box36647_9_gram363_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_9_gram363_run16 := by decide +kernel

private theorem box36647_9_gram363_run : box36647_9_gram362_left.bind (run row36647Orientation.signs 20 0x85a6865485a68654405185a68065865450626052506185a621a686a461949154a465869495646154) = box36647_9_gram363_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865485a68654405185a68065865450626052506185a621a686a461949154a465869495646154 box36647_9_gram363_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a68654405185a68065865450626052506185a6 box36647_9_gram363_run8_eq (box36647_9_gram363_run16_eq))

private def box36647_9_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram363_run16 0 0 4 5 (16190947013640) false).map Grid.toRows)
private def box36647_9_gram363_left : Option (Grid 11) := box36647_9_gram363_leftRows.map Grid.ofRows
private theorem box36647_9_gram363_left_eq : splitChild? row36647Orientation.signs box36647_9_gram363_run16 0 0 4 5 (16190947013640) false = box36647_9_gram363_left := by decide +kernel

private def box36647_9_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram363_run16 0 0 4 5 (16190947013640) true).map Grid.toRows)
private def box36647_9_gram363_right : Option (Grid 11) := box36647_9_gram363_rightRows.map Grid.ofRows
private theorem box36647_9_gram363_right_eq : splitChild? row36647Orientation.signs box36647_9_gram363_run16 0 0 4 5 (16190947013640) true = box36647_9_gram363_right := by decide +kernel

private def box36647_9_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram363_left.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a981a6a986426521659854865481548054))).map Grid.toRows)
private def box36647_9_gram364_run0 : Option (Grid 11) := box36647_9_gram364_run0Rows.map Grid.ofRows
private theorem box36647_9_gram364_run0_eq : (box36647_9_gram363_left.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a981a6a986426521659854865481548054)) = box36647_9_gram364_run0 := by decide +kernel

private def box36647_9_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram364_run0.bind (run row36647Orientation.signs 7 0x10545042408140518120821082a9))).map Grid.toRows)
private def box36647_9_gram364_run8 : Option (Grid 11) := box36647_9_gram364_run8Rows.map Grid.ofRows
private theorem box36647_9_gram364_run8_eq : (box36647_9_gram364_run0.bind (run row36647Orientation.signs 7 0x10545042408140518120821082a9)) = box36647_9_gram364_run8 := by decide +kernel

private theorem box36647_9_gram364_run : box36647_9_gram363_left.bind (run row36647Orientation.signs 15 0x10545042408140518120821082a981a6a986426521659854865481548054) = box36647_9_gram364_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x10545042408140518120821082a981a6a986426521659854865481548054 box36647_9_gram364_run0_eq (box36647_9_gram364_run8_eq)

def box36647_9_gram364 : Tree 11 := .close 15 0x10545042408140518120821082a981a6a986426521659854865481548054
private theorem box36647_9_gram364_checked : box36647_9_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram363_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram364_run (by decide +kernel)

private def box36647_9_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram363_right.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408150618120821082a981a985a6a9864265216561949854865491548154615480544251))).map Grid.toRows)
private def box36647_9_gram365_run0 : Option (Grid 11) := box36647_9_gram365_run0Rows.map Grid.ofRows
private theorem box36647_9_gram365_run0_eq : (box36647_9_gram363_right.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408150618120821082a981a985a6a9864265216561949854865491548154615480544251)) = box36647_9_gram365_run0 := by decide +kernel

private def box36647_9_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram365_run0.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408150618120821082a981a985a6a98642652165))).map Grid.toRows)
private def box36647_9_gram365_run8 : Option (Grid 11) := box36647_9_gram365_run8Rows.map Grid.ofRows
private theorem box36647_9_gram365_run8_eq : (box36647_9_gram365_run0.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408150618120821082a981a985a6a98642652165)) = box36647_9_gram365_run8 := by decide +kernel

private def box36647_9_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram365_run8.bind (run row36647Orientation.signs 8 0x4085406560845084865480546052504240815061))).map Grid.toRows)
private def box36647_9_gram365_run16 : Option (Grid 11) := box36647_9_gram365_run16Rows.map Grid.ofRows
private theorem box36647_9_gram365_run16_eq : (box36647_9_gram365_run8.bind (run row36647Orientation.signs 8 0x4085406560845084865480546052504240815061)) = box36647_9_gram365_run16 := by decide +kernel

private def box36647_9_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram365_run16.bind (run row36647Orientation.signs 2 0x40854065))).map Grid.toRows)
private def box36647_9_gram365_run24 : Option (Grid 11) := box36647_9_gram365_run24Rows.map Grid.ofRows
private theorem box36647_9_gram365_run24_eq : (box36647_9_gram365_run16.bind (run row36647Orientation.signs 2 0x40854065)) = box36647_9_gram365_run24 := by decide +kernel

private theorem box36647_9_gram365_run : box36647_9_gram363_right.bind (run row36647Orientation.signs 26 0x40854065608450848654805460525042408150618120821082a981a985a6a9864265216561949854865491548154615480544251) = box36647_9_gram365_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40854065608450848654805460525042408150618120821082a981a985a6a9864265216561949854865491548154615480544251 box36647_9_gram365_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40854065608450848654805460525042408150618120821082a981a985a6a98642652165 box36647_9_gram365_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x4085406560845084865480546052504240815061 box36647_9_gram365_run16_eq (box36647_9_gram365_run24_eq)))

def box36647_9_gram365 : Tree 11 := .close 26 0x40854065608450848654805460525042408150618120821082a981a985a6a9864265216561949854865491548154615480544251
private theorem box36647_9_gram365_checked : box36647_9_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram363_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram365_run (by decide +kernel)

def box36647_9_gram363 : Tree 11 := .split 20 0x85a6865485a68654405185a68065865450626052506185a621a686a461949154a465869495646154 4 5 (16190947013640) box36647_9_gram364 box36647_9_gram365
private theorem box36647_9_gram363_checked : box36647_9_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram362_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram363_run box36647_9_gram363_left_eq box36647_9_gram363_right_eq box36647_9_gram364_checked box36647_9_gram365_checked

private def box36647_9_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram362_right.bind (run row36647Orientation.signs 8 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a461949154425121a6a465426561949564))).map Grid.toRows)
private def box36647_9_gram366_run0 : Option (Grid 11) := box36647_9_gram366_run0Rows.map Grid.ofRows
private theorem box36647_9_gram366_run0_eq : (box36647_9_gram362_right.bind (run row36647Orientation.signs 8 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a461949154425121a6a465426561949564)) = box36647_9_gram366_run0 := by decide +kernel

private def box36647_9_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram366_run0.bind (run row36647Orientation.signs 8 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a4))).map Grid.toRows)
private def box36647_9_gram366_run8 : Option (Grid 11) := box36647_9_gram366_run8Rows.map Grid.ofRows
private theorem box36647_9_gram366_run8_eq : (box36647_9_gram366_run0.bind (run row36647Orientation.signs 8 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a4)) = box36647_9_gram366_run8 := by decide +kernel

private def box36647_9_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram366_run8.bind (run row36647Orientation.signs 8 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061))).map Grid.toRows)
private def box36647_9_gram366_run16 : Option (Grid 11) := box36647_9_gram366_run16Rows.map Grid.ofRows
private theorem box36647_9_gram366_run16_eq : (box36647_9_gram366_run8.bind (run row36647Orientation.signs 8 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061)) = box36647_9_gram366_run16 := by decide +kernel

private def box36647_9_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram366_run16.bind (run row36647Orientation.signs 8 0x504240818120508686a580658654825481546052854250618210))).map Grid.toRows)
private def box36647_9_gram366_run24 : Option (Grid 11) := box36647_9_gram366_run24Rows.map Grid.ofRows
private theorem box36647_9_gram366_run24_eq : (box36647_9_gram366_run16.bind (run row36647Orientation.signs 8 0x504240818120508686a580658654825481546052854250618210)) = box36647_9_gram366_run24 := by decide +kernel

private def box36647_9_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram366_run24.bind (run row36647Orientation.signs 5 0x504240818120508686a5))).map Grid.toRows)
private def box36647_9_gram366_run32 : Option (Grid 11) := box36647_9_gram366_run32Rows.map Grid.ofRows
private theorem box36647_9_gram366_run32_eq : (box36647_9_gram366_run24.bind (run row36647Orientation.signs 5 0x504240818120508686a5)) = box36647_9_gram366_run32 := by decide +kernel

private theorem box36647_9_gram366_run : box36647_9_gram362_right.bind (run row36647Orientation.signs 37 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a461949154425121a6a465426561949564) = box36647_9_gram366_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a461949154425121a6a465426561949564 box36647_9_gram366_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a4 box36647_9_gram366_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061 box36647_9_gram366_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x504240818120508686a580658654825481546052854250618210 box36647_9_gram366_run24_eq (box36647_9_gram366_run32_eq))))

def box36647_9_gram366 : Tree 11 := .close 37 0x504240818120508686a58065865482548154605285425061821085a681a6806586548254615260525061502185a686542154615285a6216586a461949154425121a6a465426561949564
private theorem box36647_9_gram366_checked : box36647_9_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram362_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram366_run (by decide +kernel)

def box36647_9_gram362 : Tree 11 := .split 3 0x915495648154 4 6 (-185942216481570) box36647_9_gram363 box36647_9_gram366
private theorem box36647_9_gram362_checked : box36647_9_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram360_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram362_run box36647_9_gram362_left_eq box36647_9_gram362_right_eq box36647_9_gram363_checked box36647_9_gram366_checked

def box36647_9_gram360 : Tree 11 := .split 2 0x42a6a265 4 5 (9903862959273) box36647_9_gram361 box36647_9_gram362
private theorem box36647_9_gram360_checked : box36647_9_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram359_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram360_run box36647_9_gram360_left_eq box36647_9_gram360_right_eq box36647_9_gram361_checked box36647_9_gram362_checked

private def box36647_9_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram359_right.bind (run row36647Orientation.signs 7 0x7496429676a5a75292a621a5a265))).map Grid.toRows)
private def box36647_9_gram367_run0 : Option (Grid 11) := box36647_9_gram367_run0Rows.map Grid.ofRows
private theorem box36647_9_gram367_run0_eq : (box36647_9_gram359_right.bind (run row36647Orientation.signs 7 0x7496429676a5a75292a621a5a265)) = box36647_9_gram367_run0 := by decide +kernel

private theorem box36647_9_gram367_run : box36647_9_gram359_right.bind (run row36647Orientation.signs 7 0x7496429676a5a75292a621a5a265) = box36647_9_gram367_run0 :=
  box36647_9_gram367_run0_eq

private def box36647_9_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram367_run0 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram367_left : Option (Grid 11) := box36647_9_gram367_leftRows.map Grid.ofRows
private theorem box36647_9_gram367_left_eq : splitChild? row36647Orientation.signs box36647_9_gram367_run0 0 0 4 5 (9903862959273) false = box36647_9_gram367_left := by decide +kernel

private def box36647_9_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram367_run0 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram367_right : Option (Grid 11) := box36647_9_gram367_rightRows.map Grid.ofRows
private theorem box36647_9_gram367_right_eq : splitChild? row36647Orientation.signs box36647_9_gram367_run0 0 0 4 5 (9903862959273) true = box36647_9_gram367_right := by decide +kernel

private def box36647_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram367_left.bind (run row36647Orientation.signs 8 0x405185a6a46595649154506260525041))).map Grid.toRows)
private def box36647_9_gram368_run0 : Option (Grid 11) := box36647_9_gram368_run0Rows.map Grid.ofRows
private theorem box36647_9_gram368_run0_eq : (box36647_9_gram367_left.bind (run row36647Orientation.signs 8 0x405185a6a46595649154506260525041)) = box36647_9_gram368_run0 := by decide +kernel

private theorem box36647_9_gram368_run : box36647_9_gram367_left.bind (run row36647Orientation.signs 8 0x405185a6a46595649154506260525041) = box36647_9_gram368_run0 :=
  box36647_9_gram368_run0_eq

private def box36647_9_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram368_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram368_left : Option (Grid 11) := box36647_9_gram368_leftRows.map Grid.ofRows
private theorem box36647_9_gram368_left_eq : splitChild? row36647Orientation.signs box36647_9_gram368_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram368_left := by decide +kernel

private def box36647_9_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram368_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram368_right : Option (Grid 11) := box36647_9_gram368_rightRows.map Grid.ofRows
private theorem box36647_9_gram368_right_eq : splitChild? row36647Orientation.signs box36647_9_gram368_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram368_right := by decide +kernel

private def box36647_9_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram368_left.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a64265716586a486946194a9649564985481546154))).map Grid.toRows)
private def box36647_9_gram369_run0 : Option (Grid 11) := box36647_9_gram369_run0Rows.map Grid.ofRows
private theorem box36647_9_gram369_run0_eq : (box36647_9_gram368_left.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a64265716586a486946194a9649564985481546154)) = box36647_9_gram369_run0 := by decide +kernel

private def box36647_9_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram369_run0.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a642657165))).map Grid.toRows)
private def box36647_9_gram369_run8 : Option (Grid 11) := box36647_9_gram369_run8Rows.map Grid.ofRows
private theorem box36647_9_gram369_run8_eq : (box36647_9_gram369_run0.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a642657165)) = box36647_9_gram369_run8 := by decide +kernel

private def box36647_9_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram369_run8.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a66194865491548054))).map Grid.toRows)
private def box36647_9_gram369_run16 : Option (Grid 11) := box36647_9_gram369_run16Rows.map Grid.ofRows
private theorem box36647_9_gram369_run16_eq : (box36647_9_gram369_run8.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a66194865491548054)) = box36647_9_gram369_run16 := by decide +kernel

private def box36647_9_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram369_run16.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a986985486548154805450626052))).map Grid.toRows)
private def box36647_9_gram369_run24 : Option (Grid 11) := box36647_9_gram369_run24Rows.map Grid.ofRows
private theorem box36647_9_gram369_run24_eq : (box36647_9_gram369_run16.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a881a6a986985486548154805450626052)) = box36647_9_gram369_run24 := by decide +kernel

private def box36647_9_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram369_run24.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a8))).map Grid.toRows)
private def box36647_9_gram369_run32 : Option (Grid 11) := box36647_9_gram369_run32Rows.map Grid.ofRows
private theorem box36647_9_gram369_run32_eq : (box36647_9_gram369_run24.bind (run row36647Orientation.signs 8 0xa25442a3a24343a2a482438232803270821082a942a8)) = box36647_9_gram369_run32 := by decide +kernel

private def box36647_9_gram369_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram369_run32.bind (run row36647Orientation.signs 3 0xa25442a3a243))).map Grid.toRows)
private def box36647_9_gram369_run40 : Option (Grid 11) := box36647_9_gram369_run40Rows.map Grid.ofRows
private theorem box36647_9_gram369_run40_eq : (box36647_9_gram369_run32.bind (run row36647Orientation.signs 3 0xa25442a3a243)) = box36647_9_gram369_run40 := by decide +kernel

private theorem box36647_9_gram369_run : box36647_9_gram368_left.bind (run row36647Orientation.signs 43 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a64265716586a486946194a9649564985481546154) = box36647_9_gram369_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a64265716586a486946194a9649564985481546154 box36647_9_gram369_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a642657165 box36647_9_gram369_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a66194865491548054 box36647_9_gram369_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa25442a3a24343a2a482438232803270821082a942a881a6a986985486548154805450626052 box36647_9_gram369_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa25442a3a24343a2a482438232803270821082a942a8 box36647_9_gram369_run32_eq (box36647_9_gram369_run40_eq)))))

def box36647_9_gram369 : Tree 11 := .close 43 0xa25442a3a24343a2a482438232803270821082a942a881a6a9869854865481548054506260528542821085a681a6619486549154805486727061804182a985a681a64265716586a486946194a9649564985481546154
private theorem box36647_9_gram369_checked : box36647_9_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram368_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram369_run (by decide +kernel)

private def box36647_9_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram368_right.bind (run row36647Orientation.signs 8 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6806586a4a96491542154a46542659564))).map Grid.toRows)
private def box36647_9_gram370_run0 : Option (Grid 11) := box36647_9_gram370_run0Rows.map Grid.ofRows
private theorem box36647_9_gram370_run0_eq : (box36647_9_gram368_right.bind (run row36647Orientation.signs 8 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6806586a4a96491542154a46542659564)) = box36647_9_gram370_run0 := by decide +kernel

private def box36647_9_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram370_run0.bind (run row36647Orientation.signs 8 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6))).map Grid.toRows)
private def box36647_9_gram370_run8 : Option (Grid 11) := box36647_9_gram370_run8Rows.map Grid.ofRows
private theorem box36647_9_gram370_run8_eq : (box36647_9_gram370_run0.bind (run row36647Orientation.signs 8 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6)) = box36647_9_gram370_run8 := by decide +kernel

private def box36647_9_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram370_run8.bind (run row36647Orientation.signs 8 0x908686a5608586a45084805485a2a4825062605240528542821082a9))).map Grid.toRows)
private def box36647_9_gram370_run16 : Option (Grid 11) := box36647_9_gram370_run16Rows.map Grid.ofRows
private theorem box36647_9_gram370_run16_eq : (box36647_9_gram370_run8.bind (run row36647Orientation.signs 8 0x908686a5608586a45084805485a2a4825062605240528542821082a9)) = box36647_9_gram370_run16 := by decide +kernel

private def box36647_9_gram370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram370_run16.bind (run row36647Orientation.signs 6 0x908686a5608586a450848054))).map Grid.toRows)
private def box36647_9_gram370_run24 : Option (Grid 11) := box36647_9_gram370_run24Rows.map Grid.ofRows
private theorem box36647_9_gram370_run24_eq : (box36647_9_gram370_run16.bind (run row36647Orientation.signs 6 0x908686a5608586a450848054)) = box36647_9_gram370_run24 := by decide +kernel

private theorem box36647_9_gram370_run : box36647_9_gram368_right.bind (run row36647Orientation.signs 30 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6806586a4a96491542154a46542659564) = box36647_9_gram370_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6806586a4a96491542154a46542659564 box36647_9_gram370_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6 box36647_9_gram370_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x908686a5608586a45084805485a2a4825062605240528542821082a9 box36647_9_gram370_run16_eq (box36647_9_gram370_run24_eq)))

def box36647_9_gram370 : Tree 11 := .close 30 0x908686a5608586a45084805485a2a4825062605240528542821082a9509885a69854865481548054904185a6806586a4a96491542154a46542659564
private theorem box36647_9_gram370_checked : box36647_9_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram368_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram370_run (by decide +kernel)

def box36647_9_gram368 : Tree 11 := .split 8 0x405185a6a46595649154506260525041 4 6 (-185942216481570) box36647_9_gram369 box36647_9_gram370
private theorem box36647_9_gram368_checked : box36647_9_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram367_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram368_run box36647_9_gram368_left_eq box36647_9_gram368_right_eq box36647_9_gram369_checked box36647_9_gram370_checked

private def box36647_9_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram367_right.bind (run row36647Orientation.signs 6 0xa4524265427674658154a062))).map Grid.toRows)
private def box36647_9_gram371_run0 : Option (Grid 11) := box36647_9_gram371_run0Rows.map Grid.ofRows
private theorem box36647_9_gram371_run0_eq : (box36647_9_gram367_right.bind (run row36647Orientation.signs 6 0xa4524265427674658154a062)) = box36647_9_gram371_run0 := by decide +kernel

private theorem box36647_9_gram371_run : box36647_9_gram367_right.bind (run row36647Orientation.signs 6 0xa4524265427674658154a062) = box36647_9_gram371_run0 :=
  box36647_9_gram371_run0_eq

private def box36647_9_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram371_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram371_left : Option (Grid 11) := box36647_9_gram371_leftRows.map Grid.ofRows
private theorem box36647_9_gram371_left_eq : splitChild? row36647Orientation.signs box36647_9_gram371_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram371_left := by decide +kernel

private def box36647_9_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram371_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram371_right : Option (Grid 11) := box36647_9_gram371_rightRows.map Grid.ofRows
private theorem box36647_9_gram371_right_eq : splitChild? row36647Orientation.signs box36647_9_gram371_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram371_right := by decide +kernel

private def box36647_9_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram371_left.bind (run row36647Orientation.signs 8 0x85a68095985486725062605290a1a0615061904182a985a686a56194a964985491546052506185a6a4658694619495646154))).map Grid.toRows)
private def box36647_9_gram372_run0 : Option (Grid 11) := box36647_9_gram372_run0Rows.map Grid.ofRows
private theorem box36647_9_gram372_run0_eq : (box36647_9_gram371_left.bind (run row36647Orientation.signs 8 0x85a68095985486725062605290a1a0615061904182a985a686a56194a964985491546052506185a6a4658694619495646154)) = box36647_9_gram372_run0 := by decide +kernel

private def box36647_9_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram372_run0.bind (run row36647Orientation.signs 8 0x85a68095985486725062605290a1a0615061904182a985a686a56194a96498549154))).map Grid.toRows)
private def box36647_9_gram372_run8 : Option (Grid 11) := box36647_9_gram372_run8Rows.map Grid.ofRows
private theorem box36647_9_gram372_run8_eq : (box36647_9_gram372_run0.bind (run row36647Orientation.signs 8 0x85a68095985486725062605290a1a0615061904182a985a686a56194a96498549154)) = box36647_9_gram372_run8 := by decide +kernel

private def box36647_9_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram372_run8.bind (run row36647Orientation.signs 8 0x85a68095985486725062605290a1a0615061))).map Grid.toRows)
private def box36647_9_gram372_run16 : Option (Grid 11) := box36647_9_gram372_run16Rows.map Grid.ofRows
private theorem box36647_9_gram372_run16_eq : (box36647_9_gram372_run8.bind (run row36647Orientation.signs 8 0x85a68095985486725062605290a1a0615061)) = box36647_9_gram372_run16 := by decide +kernel

private def box36647_9_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram372_run16.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_9_gram372_run24 : Option (Grid 11) := box36647_9_gram372_run24Rows.map Grid.ofRows
private theorem box36647_9_gram372_run24_eq : (box36647_9_gram372_run16.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_9_gram372_run24 := by decide +kernel

private theorem box36647_9_gram372_run : box36647_9_gram371_left.bind (run row36647Orientation.signs 25 0x85a68095985486725062605290a1a0615061904182a985a686a56194a964985491546052506185a6a4658694619495646154) = box36647_9_gram372_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a68095985486725062605290a1a0615061904182a985a686a56194a964985491546052506185a6a4658694619495646154 box36647_9_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a68095985486725062605290a1a0615061904182a985a686a56194a96498549154 box36647_9_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a68095985486725062605290a1a0615061 box36647_9_gram372_run16_eq (box36647_9_gram372_run24_eq)))

private def box36647_9_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram372_run24 0 0 5 6 (167080964318466) false).map Grid.toRows)
private def box36647_9_gram372_left : Option (Grid 11) := box36647_9_gram372_leftRows.map Grid.ofRows
private theorem box36647_9_gram372_left_eq : splitChild? row36647Orientation.signs box36647_9_gram372_run24 0 0 5 6 (167080964318466) false = box36647_9_gram372_left := by decide +kernel

private def box36647_9_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram372_run24 0 0 5 6 (167080964318466) true).map Grid.toRows)
private def box36647_9_gram372_right : Option (Grid 11) := box36647_9_gram372_rightRows.map Grid.ofRows
private theorem box36647_9_gram372_right_eq : splitChild? row36647Orientation.signs box36647_9_gram372_run24 0 0 5 6 (167080964318466) true = box36647_9_gram372_right := by decide +kernel

private def box36647_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram372_left.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a981a9a96498548054506260525061405185a6a465a2654265216586546154))).map Grid.toRows)
private def box36647_9_gram373_run0 : Option (Grid 11) := box36647_9_gram373_run0Rows.map Grid.ofRows
private theorem box36647_9_gram373_run0_eq : (box36647_9_gram372_left.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a981a9a96498548054506260525061405185a6a465a2654265216586546154)) = box36647_9_gram373_run0 := by decide +kernel

private def box36647_9_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram373_run0.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a981a9a96498548054506260525061))).map Grid.toRows)
private def box36647_9_gram373_run8 : Option (Grid 11) := box36647_9_gram373_run8Rows.map Grid.ofRows
private theorem box36647_9_gram373_run8_eq : (box36647_9_gram373_run0.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a981a9a96498548054506260525061)) = box36647_9_gram373_run8 := by decide +kernel

private def box36647_9_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram373_run8.bind (run row36647Orientation.signs 7 0x5084504240814051854181208210))).map Grid.toRows)
private def box36647_9_gram373_run16 : Option (Grid 11) := box36647_9_gram373_run16Rows.map Grid.ofRows
private theorem box36647_9_gram373_run16_eq : (box36647_9_gram373_run8.bind (run row36647Orientation.signs 7 0x5084504240814051854181208210)) = box36647_9_gram373_run16 := by decide +kernel

private theorem box36647_9_gram373_run : box36647_9_gram372_left.bind (run row36647Orientation.signs 23 0x508450424081405185418120821082a981a9a96498548054506260525061405185a6a465a2654265216586546154) = box36647_9_gram373_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x508450424081405185418120821082a981a9a96498548054506260525061405185a6a465a2654265216586546154 box36647_9_gram373_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x508450424081405185418120821082a981a9a96498548054506260525061 box36647_9_gram373_run8_eq (box36647_9_gram373_run16_eq))

def box36647_9_gram373 : Tree 11 := .close 23 0x508450424081405185418120821082a981a9a96498548054506260525061405185a6a465a2654265216586546154
private theorem box36647_9_gram373_checked : box36647_9_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram372_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram373_run (by decide +kernel)

private def box36647_9_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram372_right.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5a465a265426595646154506260525061))).map Grid.toRows)
private def box36647_9_gram374_run0 : Option (Grid 11) := box36647_9_gram374_run0Rows.map Grid.ofRows
private theorem box36647_9_gram374_run0_eq : (box36647_9_gram372_right.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5a465a265426595646154506260525061)) = box36647_9_gram374_run0 := by decide +kernel

private def box36647_9_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram374_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5))).map Grid.toRows)
private def box36647_9_gram374_run8 : Option (Grid 11) := box36647_9_gram374_run8Rows.map Grid.ofRows
private theorem box36647_9_gram374_run8_eq : (box36647_9_gram374_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5)) = box36647_9_gram374_run8 := by decide +kernel

private def box36647_9_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram374_run8.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296a96498549254))).map Grid.toRows)
private def box36647_9_gram374_run16 : Option (Grid 11) := box36647_9_gram374_run16Rows.map Grid.ofRows
private theorem box36647_9_gram374_run16_eq : (box36647_9_gram374_run8.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296a96498549254)) = box36647_9_gram374_run16 := by decide +kernel

private def box36647_9_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram374_run16.bind (run row36647Orientation.signs 5 0x80545042408140518541))).map Grid.toRows)
private def box36647_9_gram374_run24 : Option (Grid 11) := box36647_9_gram374_run24Rows.map Grid.ofRows
private theorem box36647_9_gram374_run24_eq : (box36647_9_gram374_run16.bind (run row36647Orientation.signs 5 0x80545042408140518541)) = box36647_9_gram374_run24 := by decide +kernel

private theorem box36647_9_gram374_run : box36647_9_gram372_right.bind (run row36647Orientation.signs 29 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5a465a265426595646154506260525061) = box36647_9_gram374_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5a465a265426595646154506260525061 box36647_9_gram374_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5 box36647_9_gram374_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x805450424081405185418120821082a981a94296a96498549254 box36647_9_gram374_run16_eq (box36647_9_gram374_run24_eq)))

def box36647_9_gram374 : Tree 11 := .close 29 0x805450424081405185418120821082a981a94296a964985492548054506260525061405185a686a521a5a465a265426595646154506260525061
private theorem box36647_9_gram374_checked : box36647_9_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram372_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram374_run (by decide +kernel)

def box36647_9_gram372 : Tree 11 := .split 25 0x85a68095985486725062605290a1a0615061904182a985a686a56194a964985491546052506185a6a4658694619495646154 5 6 (167080964318466) box36647_9_gram373 box36647_9_gram374
private theorem box36647_9_gram372_checked : box36647_9_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram371_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram372_run box36647_9_gram372_left_eq box36647_9_gram372_right_eq box36647_9_gram373_checked box36647_9_gram374_checked

private def box36647_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram371_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865463726152425185a6216586a46194915443a8a46595646154))).map Grid.toRows)
private def box36647_9_gram375_run0 : Option (Grid 11) := box36647_9_gram375_run0Rows.map Grid.ofRows
private theorem box36647_9_gram375_run0_eq : (box36647_9_gram371_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865463726152425185a6216586a46194915443a8a46595646154)) = box36647_9_gram375_run0 := by decide +kernel

private def box36647_9_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram375_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865463726152425185a6))).map Grid.toRows)
private def box36647_9_gram375_run8 : Option (Grid 11) := box36647_9_gram375_run8Rows.map Grid.ofRows
private theorem box36647_9_gram375_run8_eq : (box36647_9_gram375_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865463726152425185a6)) = box36647_9_gram375_run8 := by decide +kernel

private def box36647_9_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram375_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_9_gram375_run16 : Option (Grid 11) := box36647_9_gram375_run16Rows.map Grid.ofRows
private theorem box36647_9_gram375_run16_eq : (box36647_9_gram375_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_9_gram375_run16 := by decide +kernel

private theorem box36647_9_gram375_run : box36647_9_gram371_right.bind (run row36647Orientation.signs 20 0x85a6865485a6865485a6865485a6865463726152425185a6216586a46194915443a8a46595646154) = box36647_9_gram375_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865485a6865485a6865485a6865463726152425185a6216586a46194915443a8a46595646154 box36647_9_gram375_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a6865485a6865463726152425185a6 box36647_9_gram375_run8_eq (box36647_9_gram375_run16_eq))

private def box36647_9_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram375_run16 0 0 5 6 (167080964318466) false).map Grid.toRows)
private def box36647_9_gram375_left : Option (Grid 11) := box36647_9_gram375_leftRows.map Grid.ofRows
private theorem box36647_9_gram375_left_eq : splitChild? row36647Orientation.signs box36647_9_gram375_run16 0 0 5 6 (167080964318466) false = box36647_9_gram375_left := by decide +kernel

private def box36647_9_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram375_run16 0 0 5 6 (167080964318466) true).map Grid.toRows)
private def box36647_9_gram375_right : Option (Grid 11) := box36647_9_gram375_rightRows.map Grid.ofRows
private theorem box36647_9_gram375_right_eq : splitChild? row36647Orientation.signs box36647_9_gram375_run16 0 0 5 6 (167080964318466) true = box36647_9_gram375_right := by decide +kernel

private def box36647_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram375_left.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a26542652165956486545062615260525061))).map Grid.toRows)
private def box36647_9_gram376_run0 : Option (Grid 11) := box36647_9_gram376_run0Rows.map Grid.ofRows
private theorem box36647_9_gram376_run0_eq : (box36647_9_gram375_left.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a26542652165956486545062615260525061)) = box36647_9_gram376_run0 := by decide +kernel

private def box36647_9_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram376_run0.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a265))).map Grid.toRows)
private def box36647_9_gram376_run8 : Option (Grid 11) := box36647_9_gram376_run8Rows.map Grid.ofRows
private theorem box36647_9_gram376_run8_eq : (box36647_9_gram376_run0.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a265)) = box36647_9_gram376_run8 := by decide +kernel

private def box36647_9_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram376_run8.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a9648654))).map Grid.toRows)
private def box36647_9_gram376_run16 : Option (Grid 11) := box36647_9_gram376_run16Rows.map Grid.ofRows
private theorem box36647_9_gram376_run16_eq : (box36647_9_gram376_run8.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a9648654)) = box36647_9_gram376_run16 := by decide +kernel

private def box36647_9_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram376_run16.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a0215021))).map Grid.toRows)
private def box36647_9_gram376_run24 : Option (Grid 11) := box36647_9_gram376_run24Rows.map Grid.ofRows
private theorem box36647_9_gram376_run24_eq : (box36647_9_gram376_run16.bind (run row36647Orientation.signs 8 0x80418120821082a940a8819580655084985486548054a083605250614051a321a0215021)) = box36647_9_gram376_run24 := by decide +kernel

private def box36647_9_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram376_run24.bind (run row36647Orientation.signs 8 0x80418120821082a940a881958065508498548654))).map Grid.toRows)
private def box36647_9_gram376_run32 : Option (Grid 11) := box36647_9_gram376_run32Rows.map Grid.ofRows
private theorem box36647_9_gram376_run32_eq : (box36647_9_gram376_run24.bind (run row36647Orientation.signs 8 0x80418120821082a940a881958065508498548654)) = box36647_9_gram376_run32 := by decide +kernel

private def box36647_9_gram376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram376_run32.bind (run row36647Orientation.signs 2 0x80418120))).map Grid.toRows)
private def box36647_9_gram376_run40 : Option (Grid 11) := box36647_9_gram376_run40Rows.map Grid.ofRows
private theorem box36647_9_gram376_run40_eq : (box36647_9_gram376_run32.bind (run row36647Orientation.signs 2 0x80418120)) = box36647_9_gram376_run40 := by decide +kernel

private theorem box36647_9_gram376_run : box36647_9_gram375_left.bind (run row36647Orientation.signs 42 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a26542652165956486545062615260525061) = box36647_9_gram376_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a26542652165956486545062615260525061 box36647_9_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a265 box36647_9_gram376_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a9648654 box36647_9_gram376_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x80418120821082a940a8819580655084985486548054a083605250614051a321a0215021 box36647_9_gram376_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x80418120821082a940a881958065508498548654 box36647_9_gram376_run32_eq (box36647_9_gram376_run40_eq)))))

def box36647_9_gram376 : Tree 11 := .close 42 0x80418120821082a940a8819580655084985486548054a083605250614051a321a02150213160321085a6806561946384a964865491542154615260525061312085a6a26542652165956486545062615260525061
private theorem box36647_9_gram376_checked : box36647_9_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram375_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram376_run (by decide +kernel)

private def box36647_9_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram375_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276a2654265806595648654506260525061))).map Grid.toRows)
private def box36647_9_gram377_run0 : Option (Grid 11) := box36647_9_gram377_run0Rows.map Grid.ofRows
private theorem box36647_9_gram377_run0_eq : (box36647_9_gram375_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276a2654265806595648654506260525061)) = box36647_9_gram377_run0 := by decide +kernel

private def box36647_9_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram377_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276))).map Grid.toRows)
private def box36647_9_gram377_run8 : Option (Grid 11) := box36647_9_gram377_run8Rows.map Grid.ofRows
private theorem box36647_9_gram377_run8_eq : (box36647_9_gram377_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276)) = box36647_9_gram377_run8 := by decide +kernel

private def box36647_9_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram377_run8.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a9819598548054506260525061405185a686545062615260525061))).map Grid.toRows)
private def box36647_9_gram377_run16 : Option (Grid 11) := box36647_9_gram377_run16Rows.map Grid.ofRows
private theorem box36647_9_gram377_run16_eq : (box36647_9_gram377_run8.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a9819598548054506260525061405185a686545062615260525061)) = box36647_9_gram377_run16 := by decide +kernel

private def box36647_9_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram377_run16.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a981959854805450626052))).map Grid.toRows)
private def box36647_9_gram377_run24 : Option (Grid 11) := box36647_9_gram377_run24Rows.map Grid.ofRows
private theorem box36647_9_gram377_run24_eq : (box36647_9_gram377_run16.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a981959854805450626052)) = box36647_9_gram377_run24 := by decide +kernel

private def box36647_9_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram377_run24.bind (run row36647Orientation.signs 4 0x5084504240818541))).map Grid.toRows)
private def box36647_9_gram377_run32 : Option (Grid 11) := box36647_9_gram377_run32Rows.map Grid.ofRows
private theorem box36647_9_gram377_run32_eq : (box36647_9_gram377_run24.bind (run row36647Orientation.signs 4 0x5084504240818541)) = box36647_9_gram377_run32 := by decide +kernel

private theorem box36647_9_gram377_run : box36647_9_gram375_right.bind (run row36647Orientation.signs 36 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276a2654265806595648654506260525061) = box36647_9_gram377_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276a2654265806595648654506260525061 box36647_9_gram377_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276 box36647_9_gram377_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x50845042408185418120821082a9819598548054506260525061405185a686545062615260525061 box36647_9_gram377_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x50845042408185418120821082a981959854805450626052 box36647_9_gram377_run24_eq (box36647_9_gram377_run32_eq))))

def box36647_9_gram377 : Tree 11 := .close 36 0x50845042408185418120821082a9819598548054506260525061405185a68654506261526052506185a621656194a9648654915485a69276a2654265806595648654506260525061
private theorem box36647_9_gram377_checked : box36647_9_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram375_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram377_run (by decide +kernel)

def box36647_9_gram375 : Tree 11 := .split 20 0x85a6865485a6865485a6865485a6865463726152425185a6216586a46194915443a8a46595646154 5 6 (167080964318466) box36647_9_gram376 box36647_9_gram377
private theorem box36647_9_gram375_checked : box36647_9_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram371_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram375_run box36647_9_gram375_left_eq box36647_9_gram375_right_eq box36647_9_gram376_checked box36647_9_gram377_checked

def box36647_9_gram371 : Tree 11 := .split 6 0xa4524265427674658154a062 4 6 (-185942216481570) box36647_9_gram372 box36647_9_gram375
private theorem box36647_9_gram371_checked : box36647_9_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram367_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram371_run box36647_9_gram371_left_eq box36647_9_gram371_right_eq box36647_9_gram372_checked box36647_9_gram375_checked

def box36647_9_gram367 : Tree 11 := .split 7 0x7496429676a5a75292a621a5a265 4 5 (9903862959273) box36647_9_gram368 box36647_9_gram371
private theorem box36647_9_gram367_checked : box36647_9_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram359_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram367_run box36647_9_gram367_left_eq box36647_9_gram367_right_eq box36647_9_gram368_checked box36647_9_gram371_checked

def box36647_9_gram359 : Tree 11 := .split 4 0x82a68694a9649864 5 6 (160793880264098) box36647_9_gram360 box36647_9_gram367
private theorem box36647_9_gram359_checked : box36647_9_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram358_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram359_run box36647_9_gram359_left_eq box36647_9_gram359_right_eq box36647_9_gram360_checked box36647_9_gram367_checked

private def box36647_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram358_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_9_gram378_run0 : Option (Grid 11) := box36647_9_gram378_run0Rows.map Grid.ofRows
private theorem box36647_9_gram378_run0_eq : (box36647_9_gram358_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_9_gram378_run0 := by decide +kernel

private theorem box36647_9_gram378_run : box36647_9_gram358_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_9_gram378_run0 :=
  box36647_9_gram378_run0_eq

private def box36647_9_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram378_run0 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram378_left : Option (Grid 11) := box36647_9_gram378_leftRows.map Grid.ofRows
private theorem box36647_9_gram378_left_eq : splitChild? row36647Orientation.signs box36647_9_gram378_run0 0 0 4 6 (-160793880264100) false = box36647_9_gram378_left := by decide +kernel

private def box36647_9_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram378_run0 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram378_right : Option (Grid 11) := box36647_9_gram378_rightRows.map Grid.ofRows
private theorem box36647_9_gram378_right_eq : splitChild? row36647Orientation.signs box36647_9_gram378_run0 0 0 4 6 (-160793880264100) true = box36647_9_gram378_right := by decide +kernel

private def box36647_9_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram378_left.bind (run row36647Orientation.signs 3 0x82a686946194))).map Grid.toRows)
private def box36647_9_gram379_run0 : Option (Grid 11) := box36647_9_gram379_run0Rows.map Grid.ofRows
private theorem box36647_9_gram379_run0_eq : (box36647_9_gram378_left.bind (run row36647Orientation.signs 3 0x82a686946194)) = box36647_9_gram379_run0 := by decide +kernel

private theorem box36647_9_gram379_run : box36647_9_gram378_left.bind (run row36647Orientation.signs 3 0x82a686946194) = box36647_9_gram379_run0 :=
  box36647_9_gram379_run0_eq

private def box36647_9_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram379_run0 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram379_left : Option (Grid 11) := box36647_9_gram379_leftRows.map Grid.ofRows
private theorem box36647_9_gram379_left_eq : splitChild? row36647Orientation.signs box36647_9_gram379_run0 0 0 5 6 (160793880264098) false = box36647_9_gram379_left := by decide +kernel

private def box36647_9_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram379_run0 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram379_right : Option (Grid 11) := box36647_9_gram379_rightRows.map Grid.ofRows
private theorem box36647_9_gram379_right_eq : splitChild? row36647Orientation.signs box36647_9_gram379_run0 0 0 5 6 (160793880264098) true = box36647_9_gram379_right := by decide +kernel

private def box36647_9_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram379_left.bind (run row36647Orientation.signs 8 0x615285a6216586a46194915421a6a465a2659564))).map Grid.toRows)
private def box36647_9_gram380_run0 : Option (Grid 11) := box36647_9_gram380_run0Rows.map Grid.ofRows
private theorem box36647_9_gram380_run0_eq : (box36647_9_gram379_left.bind (run row36647Orientation.signs 8 0x615285a6216586a46194915421a6a465a2659564)) = box36647_9_gram380_run0 := by decide +kernel

private def box36647_9_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram380_run0.bind (run row36647Orientation.signs 2 0x615285a6))).map Grid.toRows)
private def box36647_9_gram380_run8 : Option (Grid 11) := box36647_9_gram380_run8Rows.map Grid.ofRows
private theorem box36647_9_gram380_run8_eq : (box36647_9_gram380_run0.bind (run row36647Orientation.signs 2 0x615285a6)) = box36647_9_gram380_run8 := by decide +kernel

private theorem box36647_9_gram380_run : box36647_9_gram379_left.bind (run row36647Orientation.signs 10 0x615285a6216586a46194915421a6a465a2659564) = box36647_9_gram380_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x615285a6216586a46194915421a6a465a2659564 box36647_9_gram380_run0_eq (box36647_9_gram380_run8_eq)

private def box36647_9_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram380_run8 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram380_left : Option (Grid 11) := box36647_9_gram380_leftRows.map Grid.ofRows
private theorem box36647_9_gram380_left_eq : splitChild? row36647Orientation.signs box36647_9_gram380_run8 0 0 4 5 (9903862959273) false = box36647_9_gram380_left := by decide +kernel

private def box36647_9_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram380_run8 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram380_right : Option (Grid 11) := box36647_9_gram380_rightRows.map Grid.ofRows
private theorem box36647_9_gram380_right_eq : splitChild? row36647Orientation.signs box36647_9_gram380_run8 0 0 4 5 (9903862959273) true = box36647_9_gram380_right := by decide +kernel

private def box36647_9_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram380_left.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a46542658065819495648564865491548154506260525041))).map Grid.toRows)
private def box36647_9_gram381_run0 : Option (Grid 11) := box36647_9_gram381_run0Rows.map Grid.ofRows
private theorem box36647_9_gram381_run0_eq : (box36647_9_gram380_left.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a46542658065819495648564865491548154506260525041)) = box36647_9_gram381_run0 := by decide +kernel

private def box36647_9_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram381_run0.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a465426580658194))).map Grid.toRows)
private def box36647_9_gram381_run8 : Option (Grid 11) := box36647_9_gram381_run8Rows.map Grid.ofRows
private theorem box36647_9_gram381_run8_eq : (box36647_9_gram381_run0.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a465426580658194)) = box36647_9_gram381_run8 := by decide +kernel

private def box36647_9_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram381_run8.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542))).map Grid.toRows)
private def box36647_9_gram381_run16 : Option (Grid 11) := box36647_9_gram381_run16Rows.map Grid.ofRows
private theorem box36647_9_gram381_run16_eq : (box36647_9_gram381_run8.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542)) = box36647_9_gram381_run16 := by decide +kernel

private def box36647_9_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram381_run16.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a964))).map Grid.toRows)
private def box36647_9_gram381_run24 : Option (Grid 11) := box36647_9_gram381_run24Rows.map Grid.ofRows
private theorem box36647_9_gram381_run24_eq : (box36647_9_gram381_run16.bind (run row36647Orientation.signs 8 0x827332708720821082a992a680658194a984a964)) = box36647_9_gram381_run24 := by decide +kernel

private def box36647_9_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram381_run24.bind (run row36647Orientation.signs 2 0x82733270))).map Grid.toRows)
private def box36647_9_gram381_run32 : Option (Grid 11) := box36647_9_gram381_run32Rows.map Grid.ofRows
private theorem box36647_9_gram381_run32_eq : (box36647_9_gram381_run24.bind (run row36647Orientation.signs 2 0x82733270)) = box36647_9_gram381_run32 := by decide +kernel

private theorem box36647_9_gram381_run : box36647_9_gram380_left.bind (run row36647Orientation.signs 34 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a46542658065819495648564865491548154506260525041) = box36647_9_gram381_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a46542658065819495648564865491548154506260525041 box36647_9_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a465426580658194 box36647_9_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542 box36647_9_gram381_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x827332708720821082a992a680658194a984a964 box36647_9_gram381_run24_eq (box36647_9_gram381_run32_eq))))

def box36647_9_gram381 : Tree 11 := .close 34 0x827332708720821082a992a680658194a984a96498548654925491548154708387428542821085a682a67495a46542658065819495648564865491548154506260525041
private theorem box36647_9_gram381_checked : box36647_9_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram380_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram381_run (by decide +kernel)

private def box36647_9_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram380_right.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a67495a16580658194a9649564916498548654925461542154645261526052405250425061426521656194956491544251))).map Grid.toRows)
private def box36647_9_gram382_run0 : Option (Grid 11) := box36647_9_gram382_run0Rows.map Grid.ofRows
private theorem box36647_9_gram382_run0_eq : (box36647_9_gram380_right.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a67495a16580658194a9649564916498548654925461542154645261526052405250425061426521656194956491544251)) = box36647_9_gram382_run0 := by decide +kernel

private def box36647_9_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram382_run0.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a67495a16580658194a96495649164985486549254615421546452615260524052))).map Grid.toRows)
private def box36647_9_gram382_run8 : Option (Grid 11) := box36647_9_gram382_run8Rows.map Grid.ofRows
private theorem box36647_9_gram382_run8_eq : (box36647_9_gram382_run0.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a67495a16580658194a96495649164985486549254615421546452615260524052)) = box36647_9_gram382_run8 := by decide +kernel

private def box36647_9_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram382_run8.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a67495a16580658194a964956491649854))).map Grid.toRows)
private def box36647_9_gram382_run16 : Option (Grid 11) := box36647_9_gram382_run16Rows.map Grid.ofRows
private theorem box36647_9_gram382_run16_eq : (box36647_9_gram382_run8.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a67495a16580658194a964956491649854)) = box36647_9_gram382_run16 := by decide +kernel

private def box36647_9_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram382_run16.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a6))).map Grid.toRows)
private def box36647_9_gram382_run24 : Option (Grid 11) := box36647_9_gram382_run24Rows.map Grid.ofRows
private theorem box36647_9_gram382_run24_eq : (box36647_9_gram382_run16.bind (run row36647Orientation.signs 8 0x8073874270424081804140218120821082a981a6)) = box36647_9_gram382_run24 := by decide +kernel

private def box36647_9_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram382_run24.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_9_gram382_run32 : Option (Grid 11) := box36647_9_gram382_run32Rows.map Grid.ofRows
private theorem box36647_9_gram382_run32_eq : (box36647_9_gram382_run24.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_9_gram382_run32 := by decide +kernel

private theorem box36647_9_gram382_run : box36647_9_gram380_right.bind (run row36647Orientation.signs 34 0x8073874270424081804140218120821082a981a67495a16580658194a9649564916498548654925461542154645261526052405250425061426521656194956491544251) = box36647_9_gram382_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8073874270424081804140218120821082a981a67495a16580658194a9649564916498548654925461542154645261526052405250425061426521656194956491544251 box36647_9_gram382_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8073874270424081804140218120821082a981a67495a16580658194a96495649164985486549254615421546452615260524052 box36647_9_gram382_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8073874270424081804140218120821082a981a67495a16580658194a964956491649854 box36647_9_gram382_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8073874270424081804140218120821082a981a6 box36647_9_gram382_run24_eq (box36647_9_gram382_run32_eq))))

def box36647_9_gram382 : Tree 11 := .close 34 0x8073874270424081804140218120821082a981a67495a16580658194a9649564916498548654925461542154645261526052405250425061426521656194956491544251
private theorem box36647_9_gram382_checked : box36647_9_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram380_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram382_run (by decide +kernel)

def box36647_9_gram380 : Tree 11 := .split 10 0x615285a6216586a46194915421a6a465a2659564 4 5 (9903862959273) box36647_9_gram381 box36647_9_gram382
private theorem box36647_9_gram380_checked : box36647_9_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram379_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram380_run box36647_9_gram380_left_eq box36647_9_gram380_right_eq box36647_9_gram381_checked box36647_9_gram382_checked

private def box36647_9_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram379_right.bind (run row36647Orientation.signs 6 0x85a686a421a5a465a2659564))).map Grid.toRows)
private def box36647_9_gram383_run0 : Option (Grid 11) := box36647_9_gram383_run0Rows.map Grid.ofRows
private theorem box36647_9_gram383_run0_eq : (box36647_9_gram379_right.bind (run row36647Orientation.signs 6 0x85a686a421a5a465a2659564)) = box36647_9_gram383_run0 := by decide +kernel

private theorem box36647_9_gram383_run : box36647_9_gram379_right.bind (run row36647Orientation.signs 6 0x85a686a421a5a465a2659564) = box36647_9_gram383_run0 :=
  box36647_9_gram383_run0_eq

private def box36647_9_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram383_run0 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram383_left : Option (Grid 11) := box36647_9_gram383_leftRows.map Grid.ofRows
private theorem box36647_9_gram383_left_eq : splitChild? row36647Orientation.signs box36647_9_gram383_run0 0 0 4 5 (9903862959273) false = box36647_9_gram383_left := by decide +kernel

private def box36647_9_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram383_run0 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram383_right : Option (Grid 11) := box36647_9_gram383_rightRows.map Grid.ofRows
private theorem box36647_9_gram383_right_eq : splitChild? row36647Orientation.signs box36647_9_gram383_run0 0 0 4 5 (9903862959273) true = box36647_9_gram383_right := by decide +kernel

private def box36647_9_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram383_left.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6a4654265806595648654605240515041))).map Grid.toRows)
private def box36647_9_gram384_run0 : Option (Grid 11) := box36647_9_gram384_run0Rows.map Grid.ofRows
private theorem box36647_9_gram384_run0_eq : (box36647_9_gram383_left.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6a4654265806595648654605240515041)) = box36647_9_gram384_run0 := by decide +kernel

private def box36647_9_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram384_run0.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6))).map Grid.toRows)
private def box36647_9_gram384_run8 : Option (Grid 11) := box36647_9_gram384_run8Rows.map Grid.ofRows
private theorem box36647_9_gram384_run8_eq : (box36647_9_gram384_run0.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6)) = box36647_9_gram384_run8 := by decide +kernel

private def box36647_9_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram384_run8.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a6))).map Grid.toRows)
private def box36647_9_gram384_run16 : Option (Grid 11) := box36647_9_gram384_run16Rows.map Grid.ofRows
private theorem box36647_9_gram384_run16_eq : (box36647_9_gram384_run8.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a6)) = box36647_9_gram384_run16 := by decide +kernel

private def box36647_9_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram384_run16.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a4828542821081548054))).map Grid.toRows)
private def box36647_9_gram384_run24 : Option (Grid 11) := box36647_9_gram384_run24Rows.map Grid.ofRows
private theorem box36647_9_gram384_run24_eq : (box36647_9_gram384_run16.bind (run row36647Orientation.signs 8 0x92a8a29882a6928686a5a984a9649854a4828542821081548054)) = box36647_9_gram384_run24 := by decide +kernel

private def box36647_9_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram384_run24.bind (run row36647Orientation.signs 5 0x92a8a29882a6928686a5))).map Grid.toRows)
private def box36647_9_gram384_run32 : Option (Grid 11) := box36647_9_gram384_run32Rows.map Grid.ofRows
private theorem box36647_9_gram384_run32_eq : (box36647_9_gram384_run24.bind (run row36647Orientation.signs 5 0x92a8a29882a6928686a5)) = box36647_9_gram384_run32 := by decide +kernel

private theorem box36647_9_gram384_run : box36647_9_gram383_left.bind (run row36647Orientation.signs 37 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6a4654265806595648654605240515041) = box36647_9_gram384_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6a4654265806595648654605240515041 box36647_9_gram384_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6 box36647_9_gram384_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a6 box36647_9_gram384_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x92a8a29882a6928686a5a984a9649854a4828542821081548054 box36647_9_gram384_run24_eq (box36647_9_gram384_run32_eq))))

def box36647_9_gram384 : Tree 11 := .close 37 0x92a8a29882a6928686a5a984a9649854a48285428210815480545062605240528542821082a985a692a686a4a9649854815421548054506285a6a4654265806595648654605240515041
private theorem box36647_9_gram384_checked : box36647_9_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram383_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram384_run (by decide +kernel)

private def box36647_9_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram383_right.bind (run row36647Orientation.signs 8 0xa651a120a083a342321043a880959054615240519041a321a02150213120321098542154312032102165619491544251312042652165619495649154a062))).map Grid.toRows)
private def box36647_9_gram385_run0 : Option (Grid 11) := box36647_9_gram385_run0Rows.map Grid.ofRows
private theorem box36647_9_gram385_run0_eq : (box36647_9_gram383_right.bind (run row36647Orientation.signs 8 0xa651a120a083a342321043a880959054615240519041a321a02150213120321098542154312032102165619491544251312042652165619495649154a062)) = box36647_9_gram385_run0 := by decide +kernel

private def box36647_9_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram385_run0.bind (run row36647Orientation.signs 8 0xa651a120a083a342321043a880959054615240519041a321a0215021312032109854215431203210216561949154))).map Grid.toRows)
private def box36647_9_gram385_run8 : Option (Grid 11) := box36647_9_gram385_run8Rows.map Grid.ofRows
private theorem box36647_9_gram385_run8_eq : (box36647_9_gram385_run0.bind (run row36647Orientation.signs 8 0xa651a120a083a342321043a880959054615240519041a321a0215021312032109854215431203210216561949154)) = box36647_9_gram385_run8 := by decide +kernel

private def box36647_9_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram385_run8.bind (run row36647Orientation.signs 8 0xa651a120a083a342321043a880959054615240519041a321a02150213120))).map Grid.toRows)
private def box36647_9_gram385_run16 : Option (Grid 11) := box36647_9_gram385_run16Rows.map Grid.ofRows
private theorem box36647_9_gram385_run16_eq : (box36647_9_gram385_run8.bind (run row36647Orientation.signs 8 0xa651a120a083a342321043a880959054615240519041a321a02150213120)) = box36647_9_gram385_run16 := by decide +kernel

private def box36647_9_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram385_run16.bind (run row36647Orientation.signs 7 0xa651a120a083a342321043a88095))).map Grid.toRows)
private def box36647_9_gram385_run24 : Option (Grid 11) := box36647_9_gram385_run24Rows.map Grid.ofRows
private theorem box36647_9_gram385_run24_eq : (box36647_9_gram385_run16.bind (run row36647Orientation.signs 7 0xa651a120a083a342321043a88095)) = box36647_9_gram385_run24 := by decide +kernel

private theorem box36647_9_gram385_run : box36647_9_gram383_right.bind (run row36647Orientation.signs 31 0xa651a120a083a342321043a880959054615240519041a321a02150213120321098542154312032102165619491544251312042652165619495649154a062) = box36647_9_gram385_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa651a120a083a342321043a880959054615240519041a321a02150213120321098542154312032102165619491544251312042652165619495649154a062 box36647_9_gram385_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa651a120a083a342321043a880959054615240519041a321a0215021312032109854215431203210216561949154 box36647_9_gram385_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa651a120a083a342321043a880959054615240519041a321a02150213120 box36647_9_gram385_run16_eq (box36647_9_gram385_run24_eq)))

def box36647_9_gram385 : Tree 11 := .close 31 0xa651a120a083a342321043a880959054615240519041a321a02150213120321098542154312032102165619491544251312042652165619495649154a062
private theorem box36647_9_gram385_checked : box36647_9_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram383_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram385_run (by decide +kernel)

def box36647_9_gram383 : Tree 11 := .split 6 0x85a686a421a5a465a2659564 4 5 (9903862959273) box36647_9_gram384 box36647_9_gram385
private theorem box36647_9_gram383_checked : box36647_9_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram379_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram383_run box36647_9_gram383_left_eq box36647_9_gram383_right_eq box36647_9_gram384_checked box36647_9_gram385_checked

def box36647_9_gram379 : Tree 11 := .split 3 0x82a686946194 5 6 (160793880264098) box36647_9_gram380 box36647_9_gram383
private theorem box36647_9_gram379_checked : box36647_9_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram378_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram379_run box36647_9_gram379_left_eq box36647_9_gram379_right_eq box36647_9_gram380_checked box36647_9_gram383_checked

private def box36647_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram378_right.bind (run row36647Orientation.signs 2 0x21544265))).map Grid.toRows)
private def box36647_9_gram386_run0 : Option (Grid 11) := box36647_9_gram386_run0Rows.map Grid.ofRows
private theorem box36647_9_gram386_run0_eq : (box36647_9_gram378_right.bind (run row36647Orientation.signs 2 0x21544265)) = box36647_9_gram386_run0 := by decide +kernel

private theorem box36647_9_gram386_run : box36647_9_gram378_right.bind (run row36647Orientation.signs 2 0x21544265) = box36647_9_gram386_run0 :=
  box36647_9_gram386_run0_eq

private def box36647_9_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram386_run0 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram386_left : Option (Grid 11) := box36647_9_gram386_leftRows.map Grid.ofRows
private theorem box36647_9_gram386_left_eq : splitChild? row36647Orientation.signs box36647_9_gram386_run0 0 0 5 6 (160793880264098) false = box36647_9_gram386_left := by decide +kernel

private def box36647_9_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram386_run0 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram386_right : Option (Grid 11) := box36647_9_gram386_rightRows.map Grid.ofRows
private theorem box36647_9_gram386_right_eq : splitChild? row36647Orientation.signs box36647_9_gram386_run0 0 0 5 6 (160793880264098) true = box36647_9_gram386_right := by decide +kernel

private def box36647_9_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram386_left.bind (run row36647Orientation.signs 8 0x90419864916461524051216586a4619491546152a46542659564))).map Grid.toRows)
private def box36647_9_gram387_run0 : Option (Grid 11) := box36647_9_gram387_run0Rows.map Grid.ofRows
private theorem box36647_9_gram387_run0_eq : (box36647_9_gram386_left.bind (run row36647Orientation.signs 8 0x90419864916461524051216586a4619491546152a46542659564)) = box36647_9_gram387_run0 := by decide +kernel

private def box36647_9_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram387_run0.bind (run row36647Orientation.signs 5 0x90419864916461524051))).map Grid.toRows)
private def box36647_9_gram387_run8 : Option (Grid 11) := box36647_9_gram387_run8Rows.map Grid.ofRows
private theorem box36647_9_gram387_run8_eq : (box36647_9_gram387_run0.bind (run row36647Orientation.signs 5 0x90419864916461524051)) = box36647_9_gram387_run8 := by decide +kernel

private theorem box36647_9_gram387_run : box36647_9_gram386_left.bind (run row36647Orientation.signs 13 0x90419864916461524051216586a4619491546152a46542659564) = box36647_9_gram387_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x90419864916461524051216586a4619491546152a46542659564 box36647_9_gram387_run0_eq (box36647_9_gram387_run8_eq)

private def box36647_9_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram387_run8 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram387_left : Option (Grid 11) := box36647_9_gram387_leftRows.map Grid.ofRows
private theorem box36647_9_gram387_left_eq : splitChild? row36647Orientation.signs box36647_9_gram387_run8 0 0 4 5 (9903862959273) false = box36647_9_gram387_left := by decide +kernel

private def box36647_9_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram387_run8 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram387_right : Option (Grid 11) := box36647_9_gram387_rightRows.map Grid.ofRows
private theorem box36647_9_gram387_right_eq : splitChild? row36647Orientation.signs box36647_9_gram387_run8 0 0 4 5 (9903862959273) true = box36647_9_gram387_right := by decide +kernel

private def box36647_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram387_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a9649054a05260525042406142108096a46542659564605240525041))).map Grid.toRows)
private def box36647_9_gram388_run0 : Option (Grid 11) := box36647_9_gram388_run0Rows.map Grid.ofRows
private theorem box36647_9_gram388_run0_eq : (box36647_9_gram387_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a9649054a05260525042406142108096a46542659564605240525041)) = box36647_9_gram388_run0 := by decide +kernel

private def box36647_9_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram388_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a9649054a052605250424061))).map Grid.toRows)
private def box36647_9_gram388_run8 : Option (Grid 11) := box36647_9_gram388_run8Rows.map Grid.ofRows
private theorem box36647_9_gram388_run8_eq : (box36647_9_gram388_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084a9649054a052605250424061)) = box36647_9_gram388_run8 := by decide +kernel

private def box36647_9_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram388_run8.bind (run row36647Orientation.signs 3 0x90a8a0988096))).map Grid.toRows)
private def box36647_9_gram388_run16 : Option (Grid 11) := box36647_9_gram388_run16Rows.map Grid.ofRows
private theorem box36647_9_gram388_run16_eq : (box36647_9_gram388_run8.bind (run row36647Orientation.signs 3 0x90a8a0988096)) = box36647_9_gram388_run16 := by decide +kernel

private theorem box36647_9_gram388_run : box36647_9_gram387_left.bind (run row36647Orientation.signs 19 0x90a8a0988096a065a084a9649054a05260525042406142108096a46542659564605240525041) = box36647_9_gram388_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x90a8a0988096a065a084a9649054a05260525042406142108096a46542659564605240525041 box36647_9_gram388_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x90a8a0988096a065a084a9649054a052605250424061 box36647_9_gram388_run8_eq (box36647_9_gram388_run16_eq))

def box36647_9_gram388 : Tree 11 := .close 19 0x90a8a0988096a065a084a9649054a05260525042406142108096a46542659564605240525041
private theorem box36647_9_gram388_checked : box36647_9_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram387_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram388_run (by decide +kernel)

private def box36647_9_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram387_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram389_run0 : Option (Grid 11) := box36647_9_gram389_run0Rows.map Grid.ofRows
private theorem box36647_9_gram389_run0_eq : (box36647_9_gram387_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram389_run0 := by decide +kernel

private theorem box36647_9_gram389_run : box36647_9_gram387_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram389_run0 :=
  box36647_9_gram389_run0_eq

def box36647_9_gram389 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram389_checked : box36647_9_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram387_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram389_run (by decide +kernel)

def box36647_9_gram387 : Tree 11 := .split 13 0x90419864916461524051216586a4619491546152a46542659564 4 5 (9903862959273) box36647_9_gram388 box36647_9_gram389
private theorem box36647_9_gram387_checked : box36647_9_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram386_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram387_run box36647_9_gram387_left_eq box36647_9_gram387_right_eq box36647_9_gram388_checked box36647_9_gram389_checked

private def box36647_9_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram386_right.bind (run row36647Orientation.signs 7 0x986485a686a4a964a465a2654265))).map Grid.toRows)
private def box36647_9_gram390_run0 : Option (Grid 11) := box36647_9_gram390_run0Rows.map Grid.ofRows
private theorem box36647_9_gram390_run0_eq : (box36647_9_gram386_right.bind (run row36647Orientation.signs 7 0x986485a686a4a964a465a2654265)) = box36647_9_gram390_run0 := by decide +kernel

private theorem box36647_9_gram390_run : box36647_9_gram386_right.bind (run row36647Orientation.signs 7 0x986485a686a4a964a465a2654265) = box36647_9_gram390_run0 :=
  box36647_9_gram390_run0_eq

private def box36647_9_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram390_run0 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram390_left : Option (Grid 11) := box36647_9_gram390_leftRows.map Grid.ofRows
private theorem box36647_9_gram390_left_eq : splitChild? row36647Orientation.signs box36647_9_gram390_run0 0 0 4 5 (9903862959273) false = box36647_9_gram390_left := by decide +kernel

private def box36647_9_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram390_run0 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram390_right : Option (Grid 11) := box36647_9_gram390_rightRows.map Grid.ofRows
private theorem box36647_9_gram390_right_eq : splitChild? row36647Orientation.signs box36647_9_gram390_run0 0 0 4 5 (9903862959273) true = box36647_9_gram390_right := by decide +kernel

private def box36647_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram390_left.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a465426580659564215450626052405240515041))).map Grid.toRows)
private def box36647_9_gram391_run0 : Option (Grid 11) := box36647_9_gram391_run0Rows.map Grid.ofRows
private theorem box36647_9_gram391_run0_eq : (box36647_9_gram390_left.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a465426580659564215450626052405240515041)) = box36647_9_gram391_run0 := by decide +kernel

private def box36647_9_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram391_run0.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a4654265))).map Grid.toRows)
private def box36647_9_gram391_run8 : Option (Grid 11) := box36647_9_gram391_run8Rows.map Grid.ofRows
private theorem box36647_9_gram391_run8_eq : (box36647_9_gram391_run0.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a4654265)) = box36647_9_gram391_run8 := by decide +kernel

private def box36647_9_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram391_run8.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a964985491549054))).map Grid.toRows)
private def box36647_9_gram391_run16 : Option (Grid 11) := box36647_9_gram391_run16Rows.map Grid.ofRows
private theorem box36647_9_gram391_run16_eq : (box36647_9_gram391_run8.bind (run row36647Orientation.signs 8 0xa120a0982165a0656194a084a964985491549054)) = box36647_9_gram391_run16 := by decide +kernel

private def box36647_9_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram391_run16.bind (run row36647Orientation.signs 2 0xa120a098))).map Grid.toRows)
private def box36647_9_gram391_run24 : Option (Grid 11) := box36647_9_gram391_run24Rows.map Grid.ofRows
private theorem box36647_9_gram391_run24_eq : (box36647_9_gram391_run16.bind (run row36647Orientation.signs 2 0xa120a098)) = box36647_9_gram391_run24 := by decide +kernel

private theorem box36647_9_gram391_run : box36647_9_gram390_left.bind (run row36647Orientation.signs 26 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a465426580659564215450626052405240515041) = box36647_9_gram391_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a465426580659564215450626052405240515041 box36647_9_gram391_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a4654265 box36647_9_gram391_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a0982165a0656194a084a964985491549054 box36647_9_gram391_run16_eq (box36647_9_gram391_run24_eq)))

def box36647_9_gram391 : Tree 11 := .close 26 0xa120a0982165a0656194a084a9649854915490548054405250429041421085a9a465426580659564215450626052405240515041
private theorem box36647_9_gram391_checked : box36647_9_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram390_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram391_run (by decide +kernel)

private def box36647_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram390_right.bind (run row36647Orientation.signs 3 0x526464524251))).map Grid.toRows)
private def box36647_9_gram392_run0 : Option (Grid 11) := box36647_9_gram392_run0Rows.map Grid.ofRows
private theorem box36647_9_gram392_run0_eq : (box36647_9_gram390_right.bind (run row36647Orientation.signs 3 0x526464524251)) = box36647_9_gram392_run0 := by decide +kernel

private theorem box36647_9_gram392_run : box36647_9_gram390_right.bind (run row36647Orientation.signs 3 0x526464524251) = box36647_9_gram392_run0 :=
  box36647_9_gram392_run0_eq

def box36647_9_gram392 : Tree 11 := .close 3 0x526464524251
private theorem box36647_9_gram392_checked : box36647_9_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram390_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram392_run (by decide +kernel)

def box36647_9_gram390 : Tree 11 := .split 7 0x986485a686a4a964a465a2654265 4 5 (9903862959273) box36647_9_gram391 box36647_9_gram392
private theorem box36647_9_gram390_checked : box36647_9_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram386_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram390_run box36647_9_gram390_left_eq box36647_9_gram390_right_eq box36647_9_gram391_checked box36647_9_gram392_checked

def box36647_9_gram386 : Tree 11 := .split 2 0x21544265 5 6 (160793880264098) box36647_9_gram387 box36647_9_gram390
private theorem box36647_9_gram386_checked : box36647_9_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram378_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram386_run box36647_9_gram386_left_eq box36647_9_gram386_right_eq box36647_9_gram387_checked box36647_9_gram390_checked

def box36647_9_gram378 : Tree 11 := .split 1 0x42a6 4 6 (-160793880264100) box36647_9_gram379 box36647_9_gram386
private theorem box36647_9_gram378_checked : box36647_9_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram358_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram378_run box36647_9_gram378_left_eq box36647_9_gram378_right_eq box36647_9_gram379_checked box36647_9_gram386_checked

def box36647_9_gram358 : Tree 11 := .split 2 0x9154a451 4 6 (-173368048372835) box36647_9_gram359 box36647_9_gram378
theorem box36647_9_gram358_checked : box36647_9_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram357_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram358_run box36647_9_gram358_left_eq box36647_9_gram358_right_eq box36647_9_gram359_checked box36647_9_gram378_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
