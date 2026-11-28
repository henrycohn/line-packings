module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1369_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_10_gram1381_run0 : Option (Grid 11) := box17503_10_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1381_run0_eq : (box17503_10_gram1369_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_10_gram1381_run0 := by decide +kernel

private theorem box17503_10_gram1381_run : box17503_10_gram1369_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_10_gram1381_run0 :=
  box17503_10_gram1381_run0_eq

private def box17503_10_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1381_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1381_left : Option (Grid 11) := box17503_10_gram1381_leftRows.map Grid.ofRows
private theorem box17503_10_gram1381_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1381_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1381_left := by decide +kernel

private def box17503_10_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1381_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1381_right : Option (Grid 11) := box17503_10_gram1381_rightRows.map Grid.ofRows
private theorem box17503_10_gram1381_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1381_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1381_right := by decide +kernel

private def box17503_10_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1381_left.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a25193a853a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1382_run0 : Option (Grid 11) := box17503_10_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1382_run0_eq : (box17503_10_gram1381_left.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a25193a853a851a850a884a1a381a0818031)) = box17503_10_gram1382_run0 := by decide +kernel

private def box17503_10_gram1382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1382_run0.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251))).map Grid.toRows)
private def box17503_10_gram1382_run8 : Option (Grid 11) := box17503_10_gram1382_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1382_run8_eq : (box17503_10_gram1382_run0.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251)) = box17503_10_gram1382_run8 := by decide +kernel

private def box17503_10_gram1382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1382_run8.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0))).map Grid.toRows)
private def box17503_10_gram1382_run16 : Option (Grid 11) := box17503_10_gram1382_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1382_run16_eq : (box17503_10_gram1382_run8.bind (run row17503Orientation.signs 8 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0)) = box17503_10_gram1382_run16 := by decide +kernel

private def box17503_10_gram1382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1382_run16.bind (run row17503Orientation.signs 7 0x9052928582a095a8a285a94382a0))).map Grid.toRows)
private def box17503_10_gram1382_run24 : Option (Grid 11) := box17503_10_gram1382_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1382_run24_eq : (box17503_10_gram1382_run16.bind (run row17503Orientation.signs 7 0x9052928582a095a8a285a94382a0)) = box17503_10_gram1382_run24 := by decide +kernel

private theorem box17503_10_gram1382_run : box17503_10_gram1381_left.bind (run row17503Orientation.signs 31 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a25193a853a851a850a884a1a381a0818031) = box17503_10_gram1382_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a25193a853a851a850a884a1a381a0818031 box17503_10_gram1382_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a251 box17503_10_gram1382_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a0 box17503_10_gram1382_run16_eq (box17503_10_gram1382_run24_eq)))

private def box17503_10_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1382_run24 0 0 8 10 (-54905025948750) false).map Grid.toRows)
private def box17503_10_gram1382_left : Option (Grid 11) := box17503_10_gram1382_leftRows.map Grid.ofRows
private theorem box17503_10_gram1382_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1382_run24 0 0 8 10 (-54905025948750) false = box17503_10_gram1382_left := by decide +kernel

private def box17503_10_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1382_run24 0 0 8 10 (-54905025948750) true).map Grid.toRows)
private def box17503_10_gram1382_right : Option (Grid 11) := box17503_10_gram1382_rightRows.map Grid.ofRows
private theorem box17503_10_gram1382_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1382_run24 0 0 8 10 (-54905025948750) true = box17503_10_gram1382_right := by decide +kernel

private def box17503_10_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1382_left.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a893a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1383_run0 : Option (Grid 11) := box17503_10_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run0_eq : (box17503_10_gram1382_left.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a893a851a850a8a94384a140a1a381a081)) = box17503_10_gram1383_run0 := by decide +kernel

private def box17503_10_gram1383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1383_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a8))).map Grid.toRows)
private def box17503_10_gram1383_run8 : Option (Grid 11) := box17503_10_gram1383_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run8_eq : (box17503_10_gram1383_run0.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a8)) = box17503_10_gram1383_run8 := by decide +kernel

private def box17503_10_gram1383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1383_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098))).map Grid.toRows)
private def box17503_10_gram1383_run16 : Option (Grid 11) := box17503_10_gram1383_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run16_eq : (box17503_10_gram1383_run8.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098)) = box17503_10_gram1383_run16 := by decide +kernel

private def box17503_10_gram1383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1383_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a1))).map Grid.toRows)
private def box17503_10_gram1383_run24 : Option (Grid 11) := box17503_10_gram1383_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run24_eq : (box17503_10_gram1383_run16.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a1)) = box17503_10_gram1383_run24 := by decide +kernel

private def box17503_10_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1383_run24.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a2984298))).map Grid.toRows)
private def box17503_10_gram1383_run32 : Option (Grid 11) := box17503_10_gram1383_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run32_eq : (box17503_10_gram1383_run24.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a2984298)) = box17503_10_gram1383_run32 := by decide +kernel

private def box17503_10_gram1383_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1383_run32.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a940324091402140))).map Grid.toRows)
private def box17503_10_gram1383_run40 : Option (Grid 11) := box17503_10_gram1383_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run40_eq : (box17503_10_gram1383_run32.bind (run row17503Orientation.signs 8 0x2054429350435092905292a1a940324091402140)) = box17503_10_gram1383_run40 := by decide +kernel

private def box17503_10_gram1383_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1383_run40.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_10_gram1383_run48 : Option (Grid 11) := box17503_10_gram1383_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1383_run48_eq : (box17503_10_gram1383_run40.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_10_gram1383_run48 := by decide +kernel

private theorem box17503_10_gram1383_run : box17503_10_gram1382_left.bind (run row17503Orientation.signs 50 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a893a851a850a8a94384a140a1a381a081) = box17503_10_gram1383_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a893a851a850a8a94384a140a1a381a081 box17503_10_gram1383_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a8 box17503_10_gram1383_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098 box17503_10_gram1383_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a1 box17503_10_gram1383_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a2984298 box17503_10_gram1383_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x2054429350435092905292a1a940324091402140 box17503_10_gram1383_run40_eq (box17503_10_gram1383_run48_eq))))))

def box17503_10_gram1383 : Tree 11 := .close 50 0x2054429350435092905292a1a94032409140214091309520431095a893a850a8a29842984098829592859184a9439043905240a143814251a04121a0849095a893a84098a2859285a943905254a1438182a095a893a851a850a8a94384a140a1a381a081
private theorem box17503_10_gram1383_checked : box17503_10_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1382_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1383_run (by decide +kernel)

private def box17503_10_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1382_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8a2859285904384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_10_gram1384_run0 : Option (Grid 11) := box17503_10_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1384_run0_eq : (box17503_10_gram1382_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8a2859285904384a140a1a381a08182a0)) = box17503_10_gram1384_run0 := by decide +kernel

private def box17503_10_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1384_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8))).map Grid.toRows)
private def box17503_10_gram1384_run8 : Option (Grid 11) := box17503_10_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1384_run8_eq : (box17503_10_gram1384_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8)) = box17503_10_gram1384_run8 := by decide +kernel

private def box17503_10_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1384_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a980918091304098))).map Grid.toRows)
private def box17503_10_gram1384_run16 : Option (Grid 11) := box17503_10_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1384_run16_eq : (box17503_10_gram1384_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a980918091304098)) = box17503_10_gram1384_run16 := by decide +kernel

private theorem box17503_10_gram1384_run : box17503_10_gram1382_right.bind (run row17503Orientation.signs 24 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8a2859285904384a140a1a381a08182a0) = box17503_10_gram1384_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8a2859285904384a140a1a381a08182a0 box17503_10_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8 box17503_10_gram1384_run8_eq (box17503_10_gram1384_run16_eq))

def box17503_10_gram1384 : Tree 11 := .close 24 0x90a290a1a941a041a980918091304098a28591849043905282a0849093a850a8a2859285904384a140a1a381a08182a0
private theorem box17503_10_gram1384_checked : box17503_10_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1382_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1384_run (by decide +kernel)

def box17503_10_gram1382 : Tree 11 := .split 31 0x9052928582a095a8a285a94382a093a8a285a94382a093a8a285a94382a093a8a28582a0a943954354a14381a25193a853a851a850a884a1a381a0818031 8 10 (-54905025948750) box17503_10_gram1383 box17503_10_gram1384
private theorem box17503_10_gram1382_checked : box17503_10_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1381_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1382_run box17503_10_gram1382_left_eq box17503_10_gram1382_right_eq box17503_10_gram1383_checked box17503_10_gram1384_checked

private def box17503_10_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1381_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8954354a193814381a94153a891a851a884a150a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1385_run0 : Option (Grid 11) := box17503_10_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1385_run0_eq : (box17503_10_gram1381_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8954354a193814381a94153a891a851a884a150a1a381a0818031)) = box17503_10_gram1385_run0 := by decide +kernel

private def box17503_10_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1385_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8954354a193814381a941))).map Grid.toRows)
private def box17503_10_gram1385_run8 : Option (Grid 11) := box17503_10_gram1385_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1385_run8_eq : (box17503_10_gram1385_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8954354a193814381a941)) = box17503_10_gram1385_run8 := by decide +kernel

private theorem box17503_10_gram1385_run : box17503_10_gram1381_right.bind (run row17503Orientation.signs 16 0x93a8a94393a8954354a193814381a94153a891a851a884a150a1a381a0818031) = box17503_10_gram1385_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a94393a8954354a193814381a94153a891a851a884a150a1a381a0818031 box17503_10_gram1385_run0_eq (box17503_10_gram1385_run8_eq)

private def box17503_10_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1385_run8 0 0 8 10 (-54905025948750) false).map Grid.toRows)
private def box17503_10_gram1385_left : Option (Grid 11) := box17503_10_gram1385_leftRows.map Grid.ofRows
private theorem box17503_10_gram1385_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1385_run8 0 0 8 10 (-54905025948750) false = box17503_10_gram1385_left := by decide +kernel

private def box17503_10_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1385_run8 0 0 8 10 (-54905025948750) true).map Grid.toRows)
private def box17503_10_gram1385_right : Option (Grid 11) := box17503_10_gram1385_rightRows.map Grid.ofRows
private theorem box17503_10_gram1385_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1385_run8 0 0 8 10 (-54905025948750) true = box17503_10_gram1385_right := by decide +kernel

private def box17503_10_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1385_left.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a251215093a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1386_run0 : Option (Grid 11) := box17503_10_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1386_run0_eq : (box17503_10_gram1385_left.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a251215093a851a850a8a94384a1a381a081)) = box17503_10_gram1386_run0 := by decide +kernel

private def box17503_10_gram1386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1386_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a251))).map Grid.toRows)
private def box17503_10_gram1386_run8 : Option (Grid 11) := box17503_10_gram1386_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1386_run8_eq : (box17503_10_gram1386_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a9434381a251)) = box17503_10_gram1386_run8 := by decide +kernel

private def box17503_10_gram1386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1386_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram1386_run16 : Option (Grid 11) := box17503_10_gram1386_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1386_run16_eq : (box17503_10_gram1386_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram1386_run16 := by decide +kernel

private theorem box17503_10_gram1386_run : box17503_10_gram1385_left.bind (run row17503Orientation.signs 17 0xa2858295928595a893a882a5a9434381a251215093a851a850a8a94384a1a381a081) = box17503_10_gram1386_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa2858295928595a893a882a5a9434381a251215093a851a850a8a94384a1a381a081 box17503_10_gram1386_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa2858295928595a893a882a5a9434381a251 box17503_10_gram1386_run8_eq (box17503_10_gram1386_run16_eq))

private def box17503_10_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1386_run16 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1386_left : Option (Grid 11) := box17503_10_gram1386_leftRows.map Grid.ofRows
private theorem box17503_10_gram1386_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1386_run16 0 0 1 10 (130056968752688) false = box17503_10_gram1386_left := by decide +kernel

private def box17503_10_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1386_run16 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1386_right : Option (Grid 11) := box17503_10_gram1386_rightRows.map Grid.ofRows
private theorem box17503_10_gram1386_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1386_run16 0 0 1 10 (130056968752688) true = box17503_10_gram1386_right := by decide +kernel

private def box17503_10_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1386_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8918487a3a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1387_run0 : Option (Grid 11) := box17503_10_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1387_run0_eq : (box17503_10_gram1386_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8918487a3a94384a140a1a381a081a251)) = box17503_10_gram1387_run0 := by decide +kernel

private def box17503_10_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1387_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1387_run8 : Option (Grid 11) := box17503_10_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1387_run8_eq : (box17503_10_gram1387_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8)) = box17503_10_gram1387_run8 := by decide +kernel

private def box17503_10_gram1387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1387_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381))).map Grid.toRows)
private def box17503_10_gram1387_run16 : Option (Grid 11) := box17503_10_gram1387_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1387_run16_eq : (box17503_10_gram1387_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381)) = box17503_10_gram1387_run16 := by decide +kernel

private def box17503_10_gram1387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1387_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8))).map Grid.toRows)
private def box17503_10_gram1387_run24 : Option (Grid 11) := box17503_10_gram1387_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1387_run24_eq : (box17503_10_gram1387_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8)) = box17503_10_gram1387_run24 := by decide +kernel

private def box17503_10_gram1387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1387_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251))).map Grid.toRows)
private def box17503_10_gram1387_run32 : Option (Grid 11) := box17503_10_gram1387_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1387_run32_eq : (box17503_10_gram1387_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927691849243a25172514251)) = box17503_10_gram1387_run32 := by decide +kernel

private def box17503_10_gram1387_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1387_run32.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_10_gram1387_run40 : Option (Grid 11) := box17503_10_gram1387_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1387_run40_eq : (box17503_10_gram1387_run32.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_10_gram1387_run40 := by decide +kernel

private theorem box17503_10_gram1387_run : box17503_10_gram1386_left.bind (run row17503Orientation.signs 43 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8918487a3a94384a140a1a381a081a251) = box17503_10_gram1387_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8918487a3a94384a140a1a381a081a251 box17503_10_gram1387_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8 box17503_10_gram1387_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381 box17503_10_gram1387_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8 box17503_10_gram1387_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a298927691849243a25172514251 box17503_10_gram1387_run32_eq (box17503_10_gram1387_run40_eq)))))

def box17503_10_gram1387 : Tree 11 := .close 43 0x321032a921a993a8a298927691849243a25172514251a94182a021a0849091809130321097a8a9439043905287a175a154a192a14381a251503121a095a893a853a851a850a8918487a3a94384a140a1a381a081a251
private theorem box17503_10_gram1387_checked : box17503_10_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1386_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1387_run (by decide +kernel)

private def box17503_10_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1386_right.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1388_run0 : Option (Grid 11) := box17503_10_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run0_eq : (box17503_10_gram1386_right.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a851a850a891a4a94384a140a1a381a081)) = box17503_10_gram1388_run0 := by decide +kernel

private def box17503_10_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1388_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a8))).map Grid.toRows)
private def box17503_10_gram1388_run8 : Option (Grid 11) := box17503_10_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run8_eq : (box17503_10_gram1388_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a8)) = box17503_10_gram1388_run8 := by decide +kernel

private def box17503_10_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1388_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a1))).map Grid.toRows)
private def box17503_10_gram1388_run16 : Option (Grid 11) := box17503_10_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run16_eq : (box17503_10_gram1388_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a1)) = box17503_10_gram1388_run16 := by decide +kernel

private def box17503_10_gram1388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1388_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a8))).map Grid.toRows)
private def box17503_10_gram1388_run24 : Option (Grid 11) := box17503_10_gram1388_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run24_eq : (box17503_10_gram1388_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a8)) = box17503_10_gram1388_run24 := by decide +kernel

private def box17503_10_gram1388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1388_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a941))).map Grid.toRows)
private def box17503_10_gram1388_run32 : Option (Grid 11) := box17503_10_gram1388_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run32_eq : (box17503_10_gram1388_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a941)) = box17503_10_gram1388_run32 := by decide +kernel

private def box17503_10_gram1388_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1388_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a098))).map Grid.toRows)
private def box17503_10_gram1388_run40 : Option (Grid 11) := box17503_10_gram1388_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run40_eq : (box17503_10_gram1388_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a28092809180a310321082a993a892a832a8a098)) = box17503_10_gram1388_run40 := by decide +kernel

private def box17503_10_gram1388_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1388_run40.bind (run row17503Orientation.signs 5 0xa932a9413290a2809280))).map Grid.toRows)
private def box17503_10_gram1388_run48 : Option (Grid 11) := box17503_10_gram1388_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1388_run48_eq : (box17503_10_gram1388_run40.bind (run row17503Orientation.signs 5 0xa932a9413290a2809280)) = box17503_10_gram1388_run48 := by decide +kernel

private theorem box17503_10_gram1388_run : box17503_10_gram1386_right.bind (run row17503Orientation.signs 53 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a851a850a891a4a94384a140a1a381a081) = box17503_10_gram1388_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a851a850a891a4a94384a140a1a381a081 box17503_10_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a8 box17503_10_gram1388_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a1 box17503_10_gram1388_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a8 box17503_10_gram1388_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a941 box17503_10_gram1388_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a9413290a28092809180a310321082a993a892a832a8a098 box17503_10_gram1388_run40_eq (box17503_10_gram1388_run48_eq))))))

def box17503_10_gram1388 : Tree 11 := .close 53 0xa932a9413290a28092809180a310321082a993a892a832a8a09882a582959043905292a14381a251a94150218490918091302130321095a893a832a8509882a58295a9439043905292a14381a251503121a095a893a853a891a851a850a891a4a94384a140a1a381a081
private theorem box17503_10_gram1388_checked : box17503_10_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1386_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1388_run (by decide +kernel)

def box17503_10_gram1386 : Tree 11 := .split 17 0xa2858295928595a893a882a5a9434381a251215093a851a850a8a94384a1a381a081 1 10 (130056968752688) box17503_10_gram1387 box17503_10_gram1388
private theorem box17503_10_gram1386_checked : box17503_10_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1385_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1386_run box17503_10_gram1386_left_eq box17503_10_gram1386_right_eq box17503_10_gram1387_checked box17503_10_gram1388_checked

private def box17503_10_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1385_right.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a251503193a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1389_run0 : Option (Grid 11) := box17503_10_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run0_eq : (box17503_10_gram1385_right.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a251503193a853a851a850a8a94384a1a381a081)) = box17503_10_gram1389_run0 := by decide +kernel

private def box17503_10_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run0.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a2515031))).map Grid.toRows)
private def box17503_10_gram1389_run8 : Option (Grid 11) := box17503_10_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run8_eq : (box17503_10_gram1389_run0.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a2515031)) = box17503_10_gram1389_run8 := by decide +kernel

private def box17503_10_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run8.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a251))).map Grid.toRows)
private def box17503_10_gram1389_run16 : Option (Grid 11) := box17503_10_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run16_eq : (box17503_10_gram1389_run8.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a251)) = box17503_10_gram1389_run16 := by decide +kernel

private def box17503_10_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run16.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a0))).map Grid.toRows)
private def box17503_10_gram1389_run24 : Option (Grid 11) := box17503_10_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run24_eq : (box17503_10_gram1389_run16.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a0)) = box17503_10_gram1389_run24 := by decide +kernel

private def box17503_10_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run24.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a04140988295))).map Grid.toRows)
private def box17503_10_gram1389_run32 : Option (Grid 11) := box17503_10_gram1389_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run32_eq : (box17503_10_gram1389_run24.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a04140988295)) = box17503_10_gram1389_run32 := by decide +kernel

private def box17503_10_gram1389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run32.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a041))).map Grid.toRows)
private def box17503_10_gram1389_run40 : Option (Grid 11) := box17503_10_gram1389_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run40_eq : (box17503_10_gram1389_run32.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a041)) = box17503_10_gram1389_run40 := by decide +kernel

private def box17503_10_gram1389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run40.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a041))).map Grid.toRows)
private def box17503_10_gram1389_run48 : Option (Grid 11) := box17503_10_gram1389_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run48_eq : (box17503_10_gram1389_run40.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a041)) = box17503_10_gram1389_run48 := by decide +kernel

private def box17503_10_gram1389_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run48.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0))).map Grid.toRows)
private def box17503_10_gram1389_run56 : Option (Grid 11) := box17503_10_gram1389_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run56_eq : (box17503_10_gram1389_run48.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0)) = box17503_10_gram1389_run56 := by decide +kernel

private def box17503_10_gram1389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run56.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a0))).map Grid.toRows)
private def box17503_10_gram1389_run64 : Option (Grid 11) := box17503_10_gram1389_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run64_eq : (box17503_10_gram1389_run56.bind (run row17503Orientation.signs 8 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a0)) = box17503_10_gram1389_run64 := by decide +kernel

private def box17503_10_gram1389_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_run64.bind (run row17503Orientation.signs 7 0x50a8409892859052a251a04182a0))).map Grid.toRows)
private def box17503_10_gram1389_run72 : Option (Grid 11) := box17503_10_gram1389_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1389_run72_eq : (box17503_10_gram1389_run64.bind (run row17503Orientation.signs 7 0x50a8409892859052a251a04182a0)) = box17503_10_gram1389_run72 := by decide +kernel

private theorem box17503_10_gram1389_run : box17503_10_gram1385_right.bind (run row17503Orientation.signs 79 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a251503193a853a851a850a8a94384a1a381a081) = box17503_10_gram1389_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a251503193a853a851a850a8a94384a1a381a081 box17503_10_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a2515031 box17503_10_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a251 box17503_10_gram1389_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a0 box17503_10_gram1389_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a04140988295 box17503_10_gram1389_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a041 box17503_10_gram1389_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a041 box17503_10_gram1389_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0 box17503_10_gram1389_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a0 box17503_10_gram1389_run64_eq (box17503_10_gram1389_run72_eq)))))))))

private def box17503_10_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1389_run72 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1389_left : Option (Grid 11) := box17503_10_gram1389_leftRows.map Grid.ofRows
private theorem box17503_10_gram1389_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1389_run72 0 0 1 10 (130056968752688) false = box17503_10_gram1389_left := by decide +kernel

private def box17503_10_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1389_run72 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1389_right : Option (Grid 11) := box17503_10_gram1389_rightRows.map Grid.ofRows
private theorem box17503_10_gram1389_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1389_run72 0 0 1 10 (130056968752688) true = box17503_10_gram1389_right := by decide +kernel

private def box17503_10_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_left.bind (run row17503Orientation.signs 8 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043905284a140a1a381a081a251a04121a0))).map Grid.toRows)
private def box17503_10_gram1390_run0 : Option (Grid 11) := box17503_10_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1390_run0_eq : (box17503_10_gram1389_left.bind (run row17503Orientation.signs 8 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043905284a140a1a381a081a251a04121a0)) = box17503_10_gram1390_run0 := by decide +kernel

private def box17503_10_gram1390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1390_run0.bind (run row17503Orientation.signs 8 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043))).map Grid.toRows)
private def box17503_10_gram1390_run8 : Option (Grid 11) := box17503_10_gram1390_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1390_run8_eq : (box17503_10_gram1390_run0.bind (run row17503Orientation.signs 8 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043)) = box17503_10_gram1390_run8 := by decide +kernel

private def box17503_10_gram1390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1390_run8.bind (run row17503Orientation.signs 8 0x40988094905292a150a1a251a941a041503121a084909130))).map Grid.toRows)
private def box17503_10_gram1390_run16 : Option (Grid 11) := box17503_10_gram1390_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1390_run16_eq : (box17503_10_gram1390_run8.bind (run row17503Orientation.signs 8 0x40988094905292a150a1a251a941a041503121a084909130)) = box17503_10_gram1390_run16 := by decide +kernel

private def box17503_10_gram1390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1390_run16.bind (run row17503Orientation.signs 4 0x40988094905292a1))).map Grid.toRows)
private def box17503_10_gram1390_run24 : Option (Grid 11) := box17503_10_gram1390_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1390_run24_eq : (box17503_10_gram1390_run16.bind (run row17503Orientation.signs 4 0x40988094905292a1)) = box17503_10_gram1390_run24 := by decide +kernel

private theorem box17503_10_gram1390_run : box17503_10_gram1389_left.bind (run row17503Orientation.signs 28 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043905284a140a1a381a081a251a04121a0) = box17503_10_gram1390_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043905284a140a1a381a081a251a04121a0 box17503_10_gram1390_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043 box17503_10_gram1390_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905292a150a1a251a941a041503121a084909130 box17503_10_gram1390_run16_eq (box17503_10_gram1390_run24_eq)))

def box17503_10_gram1390 : Tree 11 := .close 28 0x40988094905292a150a1a251a941a041503121a08490913095a893a853a851a840989184a9439043905284a140a1a381a081a251a04121a0
private theorem box17503_10_gram1390_checked : box17503_10_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1389_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1390_run (by decide +kernel)

private def box17503_10_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1389_right.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943905284a154a140a1a381a251a04121a0))).map Grid.toRows)
private def box17503_10_gram1391_run0 : Option (Grid 11) := box17503_10_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1391_run0_eq : (box17503_10_gram1389_right.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943905284a154a140a1a381a251a04121a0)) = box17503_10_gram1391_run0 := by decide +kernel

private def box17503_10_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1391_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943))).map Grid.toRows)
private def box17503_10_gram1391_run8 : Option (Grid 11) := box17503_10_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1391_run8_eq : (box17503_10_gram1391_run0.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943)) = box17503_10_gram1391_run8 := by decide +kernel

private def box17503_10_gram1391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1391_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0))).map Grid.toRows)
private def box17503_10_gram1391_run16 : Option (Grid 11) := box17503_10_gram1391_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1391_run16_eq : (box17503_10_gram1391_run8.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0)) = box17503_10_gram1391_run16 := by decide +kernel

private def box17503_10_gram1391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1391_run16.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a94390439052))).map Grid.toRows)
private def box17503_10_gram1391_run24 : Option (Grid 11) := box17503_10_gram1391_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1391_run24_eq : (box17503_10_gram1391_run16.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210a0985098409882959184a94390439052)) = box17503_10_gram1391_run24 := by decide +kernel

private def box17503_10_gram1391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1391_run24.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210))).map Grid.toRows)
private def box17503_10_gram1391_run32 : Option (Grid 11) := box17503_10_gram1391_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1391_run32_eq : (box17503_10_gram1391_run24.bind (run row17503Orientation.signs 8 0x20544293509292a1502121a0a280913043103210)) = box17503_10_gram1391_run32 := by decide +kernel

private def box17503_10_gram1391_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1391_run32.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_10_gram1391_run40 : Option (Grid 11) := box17503_10_gram1391_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1391_run40_eq : (box17503_10_gram1391_run32.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_10_gram1391_run40 := by decide +kernel

private theorem box17503_10_gram1391_run : box17503_10_gram1389_right.bind (run row17503Orientation.signs 42 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943905284a154a140a1a381a251a04121a0) = box17503_10_gram1391_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943905284a154a140a1a381a251a04121a0 box17503_10_gram1391_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943 box17503_10_gram1391_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0 box17503_10_gram1391_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x20544293509292a1502121a0a280913043103210a0985098409882959184a94390439052 box17503_10_gram1391_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x20544293509292a1502121a0a280913043103210 box17503_10_gram1391_run32_eq (box17503_10_gram1391_run40_eq)))))

def box17503_10_gram1391 : Tree 11 := .close 42 0x20544293509292a1502121a0a280913043103210a0985098409882959184a9439043905254a192a14381a2514251503182a021a0849095a893a853a891a851a89184a943905284a154a140a1a381a251a04121a0
private theorem box17503_10_gram1391_checked : box17503_10_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1389_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1391_run (by decide +kernel)

def box17503_10_gram1389 : Tree 11 := .split 79 0x50a8409892859052a251a04182a021a050a8409892859052a251a04182a021a050a8409892859052a251a04182a0215050a84098a28592859052a251a04182a0215050a8409892859052a251a04182a0215050a840989052a041409882959285905282a095a8a2859285a94382a08295a28595a893a882959285a943a25182a0215095a893a8a9434381a251503193a853a851a850a8a94384a1a381a081 1 10 (130056968752688) box17503_10_gram1390 box17503_10_gram1391
private theorem box17503_10_gram1389_checked : box17503_10_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1385_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1389_run box17503_10_gram1389_left_eq box17503_10_gram1389_right_eq box17503_10_gram1390_checked box17503_10_gram1391_checked

def box17503_10_gram1385 : Tree 11 := .split 16 0x93a8a94393a8954354a193814381a94153a891a851a884a150a1a381a0818031 8 10 (-54905025948750) box17503_10_gram1386 box17503_10_gram1389
private theorem box17503_10_gram1385_checked : box17503_10_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1381_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1385_run box17503_10_gram1385_left_eq box17503_10_gram1385_right_eq box17503_10_gram1386_checked box17503_10_gram1389_checked

def box17503_10_gram1381 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (186794272551659) box17503_10_gram1382 box17503_10_gram1385
theorem box17503_10_gram1381_checked : box17503_10_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1369_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1381_run box17503_10_gram1381_left_eq box17503_10_gram1381_right_eq box17503_10_gram1382_checked box17503_10_gram1385_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
