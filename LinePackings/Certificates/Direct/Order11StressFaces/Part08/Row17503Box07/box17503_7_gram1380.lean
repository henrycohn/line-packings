module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1380_run : box17503_7_gram1379_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1379_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1379_left

private def box17503_7_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1379_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1380_left : Option (Grid 11) := box17503_7_gram1380_leftRows.map Grid.ofRows
private theorem box17503_7_gram1380_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1379_left 0 0 1 8 (173097215861337) false = box17503_7_gram1380_left := by decide +kernel

private def box17503_7_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1379_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1380_right : Option (Grid 11) := box17503_7_gram1380_rightRows.map Grid.ofRows
private theorem box17503_7_gram1380_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1379_left 0 0 1 8 (173097215861337) true = box17503_7_gram1380_right := by decide +kernel

private def box17503_7_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1380_left.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
private def box17503_7_gram1381_run0 : Option (Grid 11) := box17503_7_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1381_run0_eq : (box17503_7_gram1380_left.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_7_gram1381_run0 := by decide +kernel

private theorem box17503_7_gram1381_run : box17503_7_gram1380_left.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_7_gram1381_run0 :=
  box17503_7_gram1381_run0_eq

private def box17503_7_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1381_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1381_left : Option (Grid 11) := box17503_7_gram1381_leftRows.map Grid.ofRows
private theorem box17503_7_gram1381_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1381_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1381_left := by decide +kernel

private def box17503_7_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1381_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1381_right : Option (Grid 11) := box17503_7_gram1381_rightRows.map Grid.ofRows
private theorem box17503_7_gram1381_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1381_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1381_right := by decide +kernel

private def box17503_7_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1381_left.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_7_gram1382_run0 : Option (Grid 11) := box17503_7_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1382_run0_eq : (box17503_7_gram1381_left.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_7_gram1382_run0 := by decide +kernel

private theorem box17503_7_gram1382_run : box17503_7_gram1381_left.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_7_gram1382_run0 :=
  box17503_7_gram1382_run0_eq

private def box17503_7_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1382_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1382_left : Option (Grid 11) := box17503_7_gram1382_leftRows.map Grid.ofRows
private theorem box17503_7_gram1382_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1382_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1382_left := by decide +kernel

private def box17503_7_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1382_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1382_right : Option (Grid 11) := box17503_7_gram1382_rightRows.map Grid.ofRows
private theorem box17503_7_gram1382_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1382_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1382_right := by decide +kernel

private def box17503_7_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1382_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_7_gram1383_run0 : Option (Grid 11) := box17503_7_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1383_run0_eq : (box17503_7_gram1382_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_7_gram1383_run0 := by decide +kernel

private theorem box17503_7_gram1383_run : box17503_7_gram1382_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_7_gram1383_run0 :=
  box17503_7_gram1383_run0_eq

private def box17503_7_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1383_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1383_left : Option (Grid 11) := box17503_7_gram1383_leftRows.map Grid.ofRows
private theorem box17503_7_gram1383_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1383_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1383_left := by decide +kernel

private def box17503_7_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1383_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1383_right : Option (Grid 11) := box17503_7_gram1383_rightRows.map Grid.ofRows
private theorem box17503_7_gram1383_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1383_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1383_right := by decide +kernel

private def box17503_7_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1383_left.bind (run row17503Orientation.signs 8 0x809490529285954382a054a1938143814081a251215053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1384_run0 : Option (Grid 11) := box17503_7_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1384_run0_eq : (box17503_7_gram1383_left.bind (run row17503Orientation.signs 8 0x809490529285954382a054a1938143814081a251215053a851a850a89184918384a1a381a0818031)) = box17503_7_gram1384_run0 := by decide +kernel

private def box17503_7_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1384_run0.bind (run row17503Orientation.signs 8 0x809490529285954382a054a1938143814081a251215053a8))).map Grid.toRows)
private def box17503_7_gram1384_run8 : Option (Grid 11) := box17503_7_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1384_run8_eq : (box17503_7_gram1384_run0.bind (run row17503Orientation.signs 8 0x809490529285954382a054a1938143814081a251215053a8)) = box17503_7_gram1384_run8 := by decide +kernel

private def box17503_7_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1384_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_7_gram1384_run16 : Option (Grid 11) := box17503_7_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1384_run16_eq : (box17503_7_gram1384_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_7_gram1384_run16 := by decide +kernel

private theorem box17503_7_gram1384_run : box17503_7_gram1383_left.bind (run row17503Orientation.signs 20 0x809490529285954382a054a1938143814081a251215053a851a850a89184918384a1a381a0818031) = box17503_7_gram1384_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490529285954382a054a1938143814081a251215053a851a850a89184918384a1a381a0818031 box17503_7_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529285954382a054a1938143814081a251215053a8 box17503_7_gram1384_run8_eq (box17503_7_gram1384_run16_eq))

def box17503_7_gram1384 : Tree 11 := .close 20 0x809490529285954382a054a1938143814081a251215053a851a850a89184918384a1a381a0818031
private theorem box17503_7_gram1384_checked : box17503_7_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1383_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1384_run (by decide +kernel)

private def box17503_7_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1383_right.bind (run row17503Orientation.signs 8 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1385_run0 : Option (Grid 11) := box17503_7_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1385_run0_eq : (box17503_7_gram1383_right.bind (run row17503Orientation.signs 8 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031)) = box17503_7_gram1385_run0 := by decide +kernel

private def box17503_7_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1385_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_7_gram1385_run8 : Option (Grid 11) := box17503_7_gram1385_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1385_run8_eq : (box17503_7_gram1385_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a8)) = box17503_7_gram1385_run8 := by decide +kernel

private def box17503_7_gram1385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1385_run8.bind (run row17503Orientation.signs 8 0x4098809490529285954382a093a8a285))).map Grid.toRows)
private def box17503_7_gram1385_run16 : Option (Grid 11) := box17503_7_gram1385_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1385_run16_eq : (box17503_7_gram1385_run8.bind (run row17503Orientation.signs 8 0x4098809490529285954382a093a8a285)) = box17503_7_gram1385_run16 := by decide +kernel

private theorem box17503_7_gram1385_run : box17503_7_gram1383_right.bind (run row17503Orientation.signs 24 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031) = box17503_7_gram1385_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031 box17503_7_gram1385_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a8 box17503_7_gram1385_run8_eq (box17503_7_gram1385_run16_eq))

def box17503_7_gram1385 : Tree 11 := .close 24 0x4098809490529285954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031
private theorem box17503_7_gram1385_checked : box17503_7_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1383_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1385_run (by decide +kernel)

def box17503_7_gram1383 : Tree 11 := .split 2 0xa25151a8 1 8 (160817496562848) box17503_7_gram1384 box17503_7_gram1385
private theorem box17503_7_gram1383_checked : box17503_7_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1382_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1383_run box17503_7_gram1383_left_eq box17503_7_gram1383_right_eq box17503_7_gram1384_checked box17503_7_gram1385_checked

private def box17503_7_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1382_right.bind (run row17503Orientation.signs 6 0x91839381a25151a8918484a1))).map Grid.toRows)
private def box17503_7_gram1386_run0 : Option (Grid 11) := box17503_7_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1386_run0_eq : (box17503_7_gram1382_right.bind (run row17503Orientation.signs 6 0x91839381a25151a8918484a1)) = box17503_7_gram1386_run0 := by decide +kernel

private theorem box17503_7_gram1386_run : box17503_7_gram1382_right.bind (run row17503Orientation.signs 6 0x91839381a25151a8918484a1) = box17503_7_gram1386_run0 :=
  box17503_7_gram1386_run0_eq

private def box17503_7_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1386_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1386_left : Option (Grid 11) := box17503_7_gram1386_leftRows.map Grid.ofRows
private theorem box17503_7_gram1386_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1386_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1386_left := by decide +kernel

private def box17503_7_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1386_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1386_right : Option (Grid 11) := box17503_7_gram1386_rightRows.map Grid.ofRows
private theorem box17503_7_gram1386_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1386_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1386_right := by decide +kernel

private def box17503_7_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1386_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a1438182a093a853a851a850a884a140a1a381a081a9418031))).map Grid.toRows)
private def box17503_7_gram1387_run0 : Option (Grid 11) := box17503_7_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1387_run0_eq : (box17503_7_gram1386_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a1438182a093a853a851a850a884a140a1a381a081a9418031)) = box17503_7_gram1387_run0 := by decide +kernel

private def box17503_7_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1387_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_7_gram1387_run8 : Option (Grid 11) := box17503_7_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1387_run8_eq : (box17503_7_gram1387_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a1438182a093a853a8)) = box17503_7_gram1387_run8 := by decide +kernel

private def box17503_7_gram1387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1387_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_7_gram1387_run16 : Option (Grid 11) := box17503_7_gram1387_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1387_run16_eq : (box17503_7_gram1387_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_7_gram1387_run16 := by decide +kernel

private theorem box17503_7_gram1387_run : box17503_7_gram1386_left.bind (run row17503Orientation.signs 19 0x80949052928582a0a285954354a1438182a093a853a851a850a884a140a1a381a081a9418031) = box17503_7_gram1387_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80949052928582a0a285954354a1438182a093a853a851a850a884a140a1a381a081a9418031 box17503_7_gram1387_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052928582a0a285954354a1438182a093a853a8 box17503_7_gram1387_run8_eq (box17503_7_gram1387_run16_eq))

def box17503_7_gram1387 : Tree 11 := .close 19 0x80949052928582a0a285954354a1438182a093a853a851a850a884a140a1a381a081a9418031
private theorem box17503_7_gram1387_checked : box17503_7_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1386_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1387_run (by decide +kernel)

private def box17503_7_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1386_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a850a8918484a140a1a381a081a9418031))).map Grid.toRows)
private def box17503_7_gram1388_run0 : Option (Grid 11) := box17503_7_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1388_run0_eq : (box17503_7_gram1386_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a850a8918484a140a1a381a081a9418031)) = box17503_7_gram1388_run0 := by decide +kernel

private def box17503_7_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1388_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a8))).map Grid.toRows)
private def box17503_7_gram1388_run8 : Option (Grid 11) := box17503_7_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1388_run8_eq : (box17503_7_gram1388_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a8)) = box17503_7_gram1388_run8 := by decide +kernel

private def box17503_7_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1388_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285))).map Grid.toRows)
private def box17503_7_gram1388_run16 : Option (Grid 11) := box17503_7_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1388_run16_eq : (box17503_7_gram1388_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285)) = box17503_7_gram1388_run16 := by decide +kernel

private def box17503_7_gram1388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1388_run16.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_7_gram1388_run24 : Option (Grid 11) := box17503_7_gram1388_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1388_run24_eq : (box17503_7_gram1388_run16.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_7_gram1388_run24 := by decide +kernel

private theorem box17503_7_gram1388_run : box17503_7_gram1386_right.bind (run row17503Orientation.signs 27 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a850a8918484a140a1a381a081a9418031) = box17503_7_gram1388_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a850a8918484a140a1a381a081a9418031 box17503_7_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a8 box17503_7_gram1388_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098905292a8a2859285a943954382a093a8a285 box17503_7_gram1388_run16_eq (box17503_7_gram1388_run24_eq)))

def box17503_7_gram1388 : Tree 11 := .close 27 0x84104098905292a8a2859285a943954382a093a8a285a94354a14381a94182a093a853a851a850a8918484a140a1a381a081a9418031
private theorem box17503_7_gram1388_checked : box17503_7_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1386_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1388_run (by decide +kernel)

def box17503_7_gram1386 : Tree 11 := .split 6 0x91839381a25151a8918484a1 1 8 (160817496562848) box17503_7_gram1387 box17503_7_gram1388
private theorem box17503_7_gram1386_checked : box17503_7_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1382_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1386_run box17503_7_gram1386_left_eq box17503_7_gram1386_right_eq box17503_7_gram1387_checked box17503_7_gram1388_checked

def box17503_7_gram1382 : Tree 11 := .split 3 0x9031938191a4 8 10 (-32928917759124) box17503_7_gram1383 box17503_7_gram1386
private theorem box17503_7_gram1382_checked : box17503_7_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1381_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1382_run box17503_7_gram1382_left_eq box17503_7_gram1382_right_eq box17503_7_gram1383_checked box17503_7_gram1386_checked

private def box17503_7_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1381_right.bind (run row17503Orientation.signs 8 0x91a4a94191a491839381a94191a491839381a94191a4918384a184a554a1))).map Grid.toRows)
private def box17503_7_gram1389_run0 : Option (Grid 11) := box17503_7_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1389_run0_eq : (box17503_7_gram1381_right.bind (run row17503Orientation.signs 8 0x91a4a94191a491839381a94191a491839381a94191a4918384a184a554a1)) = box17503_7_gram1389_run0 := by decide +kernel

private def box17503_7_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1389_run0.bind (run row17503Orientation.signs 7 0x91a4a94191a491839381a94191a4))).map Grid.toRows)
private def box17503_7_gram1389_run8 : Option (Grid 11) := box17503_7_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1389_run8_eq : (box17503_7_gram1389_run0.bind (run row17503Orientation.signs 7 0x91a4a94191a491839381a94191a4)) = box17503_7_gram1389_run8 := by decide +kernel

private theorem box17503_7_gram1389_run : box17503_7_gram1381_right.bind (run row17503Orientation.signs 15 0x91a4a94191a491839381a94191a491839381a94191a4918384a184a554a1) = box17503_7_gram1389_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a94191a491839381a94191a491839381a94191a4918384a184a554a1 box17503_7_gram1389_run0_eq (box17503_7_gram1389_run8_eq)

private def box17503_7_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1389_run8 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1389_left : Option (Grid 11) := box17503_7_gram1389_leftRows.map Grid.ofRows
private theorem box17503_7_gram1389_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1389_run8 0 0 8 10 (-32928917759124) false = box17503_7_gram1389_left := by decide +kernel

private def box17503_7_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1389_run8 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1389_right : Option (Grid 11) := box17503_7_gram1389_rightRows.map Grid.ofRows
private theorem box17503_7_gram1389_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1389_run8 0 0 8 10 (-32928917759124) true = box17503_7_gram1389_right := by decide +kernel

private def box17503_7_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1389_left.bind (run row17503Orientation.signs 7 0x51a454a1a25151a454a151a451a8))).map Grid.toRows)
private def box17503_7_gram1390_run0 : Option (Grid 11) := box17503_7_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1390_run0_eq : (box17503_7_gram1389_left.bind (run row17503Orientation.signs 7 0x51a454a1a25151a454a151a451a8)) = box17503_7_gram1390_run0 := by decide +kernel

private theorem box17503_7_gram1390_run : box17503_7_gram1389_left.bind (run row17503Orientation.signs 7 0x51a454a1a25151a454a151a451a8) = box17503_7_gram1390_run0 :=
  box17503_7_gram1390_run0_eq

private def box17503_7_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1390_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1390_left : Option (Grid 11) := box17503_7_gram1390_leftRows.map Grid.ofRows
private theorem box17503_7_gram1390_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1390_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1390_left := by decide +kernel

private def box17503_7_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1390_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1390_right : Option (Grid 11) := box17503_7_gram1390_rightRows.map Grid.ofRows
private theorem box17503_7_gram1390_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1390_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1390_right := by decide +kernel

private def box17503_7_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1390_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8918484a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1391_run0 : Option (Grid 11) := box17503_7_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1391_run0_eq : (box17503_7_gram1390_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8918484a150a140a1a3814381a0818031)) = box17503_7_gram1391_run0 := by decide +kernel

private def box17503_7_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1391_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8))).map Grid.toRows)
private def box17503_7_gram1391_run8 : Option (Grid 11) := box17503_7_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1391_run8_eq : (box17503_7_gram1391_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8)) = box17503_7_gram1391_run8 := by decide +kernel

private def box17503_7_gram1391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1391_run8.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_7_gram1391_run16 : Option (Grid 11) := box17503_7_gram1391_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1391_run16_eq : (box17503_7_gram1391_run8.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a0)) = box17503_7_gram1391_run16 := by decide +kernel

private theorem box17503_7_gram1391_run : box17503_7_gram1390_left.bind (run row17503Orientation.signs 24 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8918484a150a140a1a3814381a0818031) = box17503_7_gram1391_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8918484a150a140a1a3814381a0818031 box17503_7_gram1391_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8 box17503_7_gram1391_run8_eq (box17503_7_gram1391_run16_eq))

def box17503_7_gram1391 : Tree 11 := .close 24 0x8094905292a8a2859285a943954382a093a8a285a943a981938182a053a850a8918484a150a140a1a3814381a0818031
private theorem box17503_7_gram1391_checked : box17503_7_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1390_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1391_run (by decide +kernel)

private def box17503_7_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1390_right.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a150a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1392_run0 : Option (Grid 11) := box17503_7_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1392_run0_eq : (box17503_7_gram1390_right.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a150a140a1a981a38193814381a0818031)) = box17503_7_gram1392_run0 := by decide +kernel

private def box17503_7_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1392_run0.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a1))).map Grid.toRows)
private def box17503_7_gram1392_run8 : Option (Grid 11) := box17503_7_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1392_run8_eq : (box17503_7_gram1392_run0.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a1)) = box17503_7_gram1392_run8 := by decide +kernel

private def box17503_7_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1392_run8.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381))).map Grid.toRows)
private def box17503_7_gram1392_run16 : Option (Grid 11) := box17503_7_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1392_run16_eq : (box17503_7_gram1392_run8.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381)) = box17503_7_gram1392_run16 := by decide +kernel

private def box17503_7_gram1392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1392_run16.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a0))).map Grid.toRows)
private def box17503_7_gram1392_run24 : Option (Grid 11) := box17503_7_gram1392_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1392_run24_eq : (box17503_7_gram1392_run16.bind (run row17503Orientation.signs 8 0x4098905240818490952095a890a850989285a943905282a0)) = box17503_7_gram1392_run24 := by decide +kernel

private def box17503_7_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1392_run24.bind (run row17503Orientation.signs 4 0x4098905240818490))).map Grid.toRows)
private def box17503_7_gram1392_run32 : Option (Grid 11) := box17503_7_gram1392_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1392_run32_eq : (box17503_7_gram1392_run24.bind (run row17503Orientation.signs 4 0x4098905240818490)) = box17503_7_gram1392_run32 := by decide +kernel

private theorem box17503_7_gram1392_run : box17503_7_gram1390_right.bind (run row17503Orientation.signs 36 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a150a140a1a981a38193814381a0818031) = box17503_7_gram1392_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a150a140a1a981a38193814381a0818031 box17503_7_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a1 box17503_7_gram1392_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381 box17503_7_gram1392_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x4098905240818490952095a890a850989285a943905282a0 box17503_7_gram1392_run24_eq (box17503_7_gram1392_run32_eq))))

def box17503_7_gram1392 : Tree 11 := .close 36 0x4098905240818490952095a890a850989285a943905282a095a893a8a2859285a943954354a14381903182a093a853a851a850a8a94384a150a140a1a981a38193814381a0818031
private theorem box17503_7_gram1392_checked : box17503_7_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1390_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1392_run (by decide +kernel)

def box17503_7_gram1390 : Tree 11 := .split 7 0x51a454a1a25151a454a151a451a8 1 8 (160817496562848) box17503_7_gram1391 box17503_7_gram1392
private theorem box17503_7_gram1390_checked : box17503_7_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1389_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1390_run box17503_7_gram1390_left_eq box17503_7_gram1390_right_eq box17503_7_gram1391_checked box17503_7_gram1392_checked

private def box17503_7_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1389_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a451a89031))).map Grid.toRows)
private def box17503_7_gram1393_run0 : Option (Grid 11) := box17503_7_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1393_run0_eq : (box17503_7_gram1389_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a451a89031)) = box17503_7_gram1393_run0 := by decide +kernel

private theorem box17503_7_gram1393_run : box17503_7_gram1389_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a451a89031) = box17503_7_gram1393_run0 :=
  box17503_7_gram1393_run0_eq

private def box17503_7_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1393_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1393_left : Option (Grid 11) := box17503_7_gram1393_leftRows.map Grid.ofRows
private theorem box17503_7_gram1393_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1393_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1393_left := by decide +kernel

private def box17503_7_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1393_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1393_right : Option (Grid 11) := box17503_7_gram1393_rightRows.map Grid.ofRows
private theorem box17503_7_gram1393_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1393_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1393_right := by decide +kernel

private def box17503_7_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1393_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8918484a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1394_run0 : Option (Grid 11) := box17503_7_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1394_run0_eq : (box17503_7_gram1393_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8918484a140a1a3814381a08150818031)) = box17503_7_gram1394_run0 := by decide +kernel

private def box17503_7_gram1394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1394_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8))).map Grid.toRows)
private def box17503_7_gram1394_run8 : Option (Grid 11) := box17503_7_gram1394_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1394_run8_eq : (box17503_7_gram1394_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8)) = box17503_7_gram1394_run8 := by decide +kernel

private def box17503_7_gram1394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1394_run8.bind (run row17503Orientation.signs 6 0x8094905292a8a2859285a943))).map Grid.toRows)
private def box17503_7_gram1394_run16 : Option (Grid 11) := box17503_7_gram1394_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1394_run16_eq : (box17503_7_gram1394_run8.bind (run row17503Orientation.signs 6 0x8094905292a8a2859285a943)) = box17503_7_gram1394_run16 := by decide +kernel

private theorem box17503_7_gram1394_run : box17503_7_gram1393_left.bind (run row17503Orientation.signs 22 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8918484a140a1a3814381a08150818031) = box17503_7_gram1394_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8918484a140a1a3814381a08150818031 box17503_7_gram1394_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8 box17503_7_gram1394_run8_eq (box17503_7_gram1394_run16_eq))

def box17503_7_gram1394 : Tree 11 := .close 22 0x8094905292a8a2859285a943954382a093a8a285a94182a053a850a8918484a140a1a3814381a08150818031
private theorem box17503_7_gram1394_checked : box17503_7_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1393_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1394_run (by decide +kernel)

private def box17503_7_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1393_right.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a850a8918484a140a1a381a08150818031))).map Grid.toRows)
private def box17503_7_gram1395_run0 : Option (Grid 11) := box17503_7_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1395_run0_eq : (box17503_7_gram1393_right.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a850a8918484a140a1a381a08150818031)) = box17503_7_gram1395_run0 := by decide +kernel

private def box17503_7_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1395_run0.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a8))).map Grid.toRows)
private def box17503_7_gram1395_run8 : Option (Grid 11) := box17503_7_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1395_run8_eq : (box17503_7_gram1395_run0.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a8)) = box17503_7_gram1395_run8 := by decide +kernel

private def box17503_7_gram1395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1395_run8.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8))).map Grid.toRows)
private def box17503_7_gram1395_run16 : Option (Grid 11) := box17503_7_gram1395_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1395_run16_eq : (box17503_7_gram1395_run8.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8)) = box17503_7_gram1395_run16 := by decide +kernel

private def box17503_7_gram1395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1395_run16.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a0))).map Grid.toRows)
private def box17503_7_gram1395_run24 : Option (Grid 11) := box17503_7_gram1395_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1395_run24_eq : (box17503_7_gram1395_run16.bind (run row17503Orientation.signs 8 0x4310409880944093905292a8a285928582a0)) = box17503_7_gram1395_run24 := by decide +kernel

private def box17503_7_gram1395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1395_run24.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_7_gram1395_run32 : Option (Grid 11) := box17503_7_gram1395_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1395_run32_eq : (box17503_7_gram1395_run24.bind (run row17503Orientation.signs 1 0x4310)) = box17503_7_gram1395_run32 := by decide +kernel

private theorem box17503_7_gram1395_run : box17503_7_gram1393_right.bind (run row17503Orientation.signs 33 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a850a8918484a140a1a381a08150818031) = box17503_7_gram1395_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a850a8918484a140a1a381a08150818031 box17503_7_gram1395_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a8 box17503_7_gram1395_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8 box17503_7_gram1395_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4310409880944093905292a8a285928582a0 box17503_7_gram1395_run24_eq (box17503_7_gram1395_run32_eq))))

def box17503_7_gram1395 : Tree 11 := .close 33 0x4310409880944093905292a8a285928582a093a890a8a285a943954354a182a093a8a285a9434381a94182a093a853a851a850a8918484a140a1a381a08150818031
private theorem box17503_7_gram1395_checked : box17503_7_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1393_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1395_run (by decide +kernel)

def box17503_7_gram1393 : Tree 11 := .split 8 0xa25151a454a151a454a151a451a89031 1 8 (160817496562848) box17503_7_gram1394 box17503_7_gram1395
private theorem box17503_7_gram1393_checked : box17503_7_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1389_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1393_run box17503_7_gram1393_left_eq box17503_7_gram1393_right_eq box17503_7_gram1394_checked box17503_7_gram1395_checked

def box17503_7_gram1389 : Tree 11 := .split 15 0x91a4a94191a491839381a94191a491839381a94191a4918384a184a554a1 8 10 (-32928917759124) box17503_7_gram1390 box17503_7_gram1393
private theorem box17503_7_gram1389_checked : box17503_7_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1381_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1389_run box17503_7_gram1389_left_eq box17503_7_gram1389_right_eq box17503_7_gram1390_checked box17503_7_gram1393_checked

def box17503_7_gram1381 : Tree 11 := .split 4 0x84a554a151a451a8 1 10 (159642561373885) box17503_7_gram1382 box17503_7_gram1389
private theorem box17503_7_gram1381_checked : box17503_7_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1380_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1381_run box17503_7_gram1381_left_eq box17503_7_gram1381_right_eq box17503_7_gram1382_checked box17503_7_gram1389_checked

private def box17503_7_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1380_right.bind (run row17503Orientation.signs 3 0x938191a491a8))).map Grid.toRows)
private def box17503_7_gram1396_run0 : Option (Grid 11) := box17503_7_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1396_run0_eq : (box17503_7_gram1380_right.bind (run row17503Orientation.signs 3 0x938191a491a8)) = box17503_7_gram1396_run0 := by decide +kernel

private theorem box17503_7_gram1396_run : box17503_7_gram1380_right.bind (run row17503Orientation.signs 3 0x938191a491a8) = box17503_7_gram1396_run0 :=
  box17503_7_gram1396_run0_eq

private def box17503_7_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1396_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1396_left : Option (Grid 11) := box17503_7_gram1396_leftRows.map Grid.ofRows
private theorem box17503_7_gram1396_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1396_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1396_left := by decide +kernel

private def box17503_7_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1396_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1396_right : Option (Grid 11) := box17503_7_gram1396_rightRows.map Grid.ofRows
private theorem box17503_7_gram1396_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1396_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1396_right := by decide +kernel

private def box17503_7_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1396_left.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a371))).map Grid.toRows)
private def box17503_7_gram1397_run0 : Option (Grid 11) := box17503_7_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1397_run0_eq : (box17503_7_gram1396_left.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a371)) = box17503_7_gram1397_run0 := by decide +kernel

private theorem box17503_7_gram1397_run : box17503_7_gram1396_left.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a371) = box17503_7_gram1397_run0 :=
  box17503_7_gram1397_run0_eq

private def box17503_7_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1397_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1397_left : Option (Grid 11) := box17503_7_gram1397_leftRows.map Grid.ofRows
private theorem box17503_7_gram1397_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1397_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1397_left := by decide +kernel

private def box17503_7_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1397_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1397_right : Option (Grid 11) := box17503_7_gram1397_rightRows.map Grid.ofRows
private theorem box17503_7_gram1397_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1397_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1397_right := by decide +kernel

private def box17503_7_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1397_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a4918354a193a851a4a94153a851a891a4918384a1))).map Grid.toRows)
private def box17503_7_gram1398_run0 : Option (Grid 11) := box17503_7_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1398_run0_eq : (box17503_7_gram1397_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a4918354a193a851a4a94153a851a891a4918384a1)) = box17503_7_gram1398_run0 := by decide +kernel

private def box17503_7_gram1398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1398_run0.bind (run row17503Orientation.signs 6 0x93a8a251a94191a4918354a1))).map Grid.toRows)
private def box17503_7_gram1398_run8 : Option (Grid 11) := box17503_7_gram1398_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1398_run8_eq : (box17503_7_gram1398_run0.bind (run row17503Orientation.signs 6 0x93a8a251a94191a4918354a1)) = box17503_7_gram1398_run8 := by decide +kernel

private theorem box17503_7_gram1398_run : box17503_7_gram1397_left.bind (run row17503Orientation.signs 14 0x93a8a251a94191a4918354a193a851a4a94153a851a891a4918384a1) = box17503_7_gram1398_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a251a94191a4918354a193a851a4a94153a851a891a4918384a1 box17503_7_gram1398_run0_eq (box17503_7_gram1398_run8_eq)

private def box17503_7_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1398_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1398_left : Option (Grid 11) := box17503_7_gram1398_leftRows.map Grid.ofRows
private theorem box17503_7_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1398_run8 0 0 1 8 (185376935159826) false = box17503_7_gram1398_left := by decide +kernel

private def box17503_7_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1398_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1398_right : Option (Grid 11) := box17503_7_gram1398_rightRows.map Grid.ofRows
private theorem box17503_7_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1398_run8 0 0 1 8 (185376935159826) true = box17503_7_gram1398_right := by decide +kernel

private def box17503_7_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1398_left.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_7_gram1399_run0 : Option (Grid 11) := box17503_7_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1399_run0_eq : (box17503_7_gram1398_left.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031)) = box17503_7_gram1399_run0 := by decide +kernel

private def box17503_7_gram1399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1399_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a9439543))).map Grid.toRows)
private def box17503_7_gram1399_run8 : Option (Grid 11) := box17503_7_gram1399_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1399_run8_eq : (box17503_7_gram1399_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a9439543)) = box17503_7_gram1399_run8 := by decide +kernel

private def box17503_7_gram1399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1399_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285))).map Grid.toRows)
private def box17503_7_gram1399_run16 : Option (Grid 11) := box17503_7_gram1399_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1399_run16_eq : (box17503_7_gram1399_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285)) = box17503_7_gram1399_run16 := by decide +kernel

private def box17503_7_gram1399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1399_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a04184905098))).map Grid.toRows)
private def box17503_7_gram1399_run24 : Option (Grid 11) := box17503_7_gram1399_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1399_run24_eq : (box17503_7_gram1399_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a04184905098)) = box17503_7_gram1399_run24 := by decide +kernel

private def box17503_7_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1399_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098))).map Grid.toRows)
private def box17503_7_gram1399_run32 : Option (Grid 11) := box17503_7_gram1399_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1399_run32_eq : (box17503_7_gram1399_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098)) = box17503_7_gram1399_run32 := by decide +kernel

private def box17503_7_gram1399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1399_run32.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a298a285))).map Grid.toRows)
private def box17503_7_gram1399_run40 : Option (Grid 11) := box17503_7_gram1399_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1399_run40_eq : (box17503_7_gram1399_run32.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a298a285)) = box17503_7_gram1399_run40 := by decide +kernel

private theorem box17503_7_gram1399_run : box17503_7_gram1398_left.bind (run row17503Orientation.signs 47 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031) = box17503_7_gram1399_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031 box17503_7_gram1399_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a9439543 box17503_7_gram1399_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285 box17503_7_gram1399_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a04184905098 box17503_7_gram1399_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098 box17503_7_gram1399_run32_eq (box17503_7_gram1399_run40_eq)))))

def box17503_7_gram1399 : Tree 11 := .close 47 0x321032a921a993a891a8a298a2859285a943438182a021a08490a310a098a285a943905240a14381a041849050984098829592859043905295a893a89285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031
private theorem box17503_7_gram1399_checked : box17503_7_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1398_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1399_run (by decide +kernel)

private def box17503_7_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1398_right.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1400_run0 : Option (Grid 11) := box17503_7_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run0_eq : (box17503_7_gram1398_right.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031)) = box17503_7_gram1400_run0 := by decide +kernel

private def box17503_7_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1400_run0.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083))).map Grid.toRows)
private def box17503_7_gram1400_run8 : Option (Grid 11) := box17503_7_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run8_eq : (box17503_7_gram1400_run0.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083)) = box17503_7_gram1400_run8 := by decide +kernel

private def box17503_7_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1400_run8.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a1))).map Grid.toRows)
private def box17503_7_gram1400_run16 : Option (Grid 11) := box17503_7_gram1400_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run16_eq : (box17503_7_gram1400_run8.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a1)) = box17503_7_gram1400_run16 := by decide +kernel

private def box17503_7_gram1400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1400_run16.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a8))).map Grid.toRows)
private def box17503_7_gram1400_run24 : Option (Grid 11) := box17503_7_gram1400_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run24_eq : (box17503_7_gram1400_run16.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a8)) = box17503_7_gram1400_run24 := by decide +kernel

private def box17503_7_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1400_run24.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a8))).map Grid.toRows)
private def box17503_7_gram1400_run32 : Option (Grid 11) := box17503_7_gram1400_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run32_eq : (box17503_7_gram1400_run24.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a8)) = box17503_7_gram1400_run32 := by decide +kernel

private def box17503_7_gram1400_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1400_run32.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a5))).map Grid.toRows)
private def box17503_7_gram1400_run40 : Option (Grid 11) := box17503_7_gram1400_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run40_eq : (box17503_7_gram1400_run32.bind (run row17503Orientation.signs 8 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a5)) = box17503_7_gram1400_run40 := by decide +kernel

private def box17503_7_gram1400_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1400_run40.bind (run row17503Orientation.signs 7 0xa932a2919251a921a28091802130))).map Grid.toRows)
private def box17503_7_gram1400_run48 : Option (Grid 11) := box17503_7_gram1400_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1400_run48_eq : (box17503_7_gram1400_run40.bind (run row17503Orientation.signs 7 0xa932a2919251a921a28091802130)) = box17503_7_gram1400_run48 := by decide +kernel

private theorem box17503_7_gram1400_run : box17503_7_gram1398_right.bind (run row17503Orientation.signs 55 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031) = box17503_7_gram1400_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031 box17503_7_gram1400_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083 box17503_7_gram1400_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a1 box17503_7_gram1400_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a8 box17503_7_gram1400_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a8 box17503_7_gram1400_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a5 box17503_7_gram1400_run40_eq (box17503_7_gram1400_run48_eq))))))

def box17503_7_gram1400 : Tree 11 := .close 55 0xa932a2919251a921a28091802130321082a932a995a893a892a8a29882a591a49052a251a94191802150913092a85098829590529031503195a893a892a882a5829591a451a492a39183a94354a14381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031
private theorem box17503_7_gram1400_checked : box17503_7_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1398_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1400_run (by decide +kernel)

def box17503_7_gram1398 : Tree 11 := .split 14 0x93a8a251a94191a4918354a193a851a4a94153a851a891a4918384a1 1 8 (185376935159826) box17503_7_gram1399 box17503_7_gram1400
private theorem box17503_7_gram1398_checked : box17503_7_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1397_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1398_run box17503_7_gram1398_left_eq box17503_7_gram1398_right_eq box17503_7_gram1399_checked box17503_7_gram1400_checked

private def box17503_7_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1397_right.bind (run row17503Orientation.signs 8 0x93a882a5a251a94191a451a4918354a1a94151a451a8))).map Grid.toRows)
private def box17503_7_gram1401_run0 : Option (Grid 11) := box17503_7_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1401_run0_eq : (box17503_7_gram1397_right.bind (run row17503Orientation.signs 8 0x93a882a5a251a94191a451a4918354a1a94151a451a8)) = box17503_7_gram1401_run0 := by decide +kernel

private def box17503_7_gram1401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1401_run0.bind (run row17503Orientation.signs 3 0x93a882a5a251))).map Grid.toRows)
private def box17503_7_gram1401_run8 : Option (Grid 11) := box17503_7_gram1401_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1401_run8_eq : (box17503_7_gram1401_run0.bind (run row17503Orientation.signs 3 0x93a882a5a251)) = box17503_7_gram1401_run8 := by decide +kernel

private theorem box17503_7_gram1401_run : box17503_7_gram1397_right.bind (run row17503Orientation.signs 11 0x93a882a5a251a94191a451a4918354a1a94151a451a8) = box17503_7_gram1401_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a882a5a251a94191a451a4918354a1a94151a451a8 box17503_7_gram1401_run0_eq (box17503_7_gram1401_run8_eq)

private def box17503_7_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1401_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1401_left : Option (Grid 11) := box17503_7_gram1401_leftRows.map Grid.ofRows
private theorem box17503_7_gram1401_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1401_run8 0 0 1 8 (185376935159826) false = box17503_7_gram1401_left := by decide +kernel

private def box17503_7_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1401_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1401_right : Option (Grid 11) := box17503_7_gram1401_rightRows.map Grid.ofRows
private theorem box17503_7_gram1401_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1401_run8 0 0 1 8 (185376935159826) true = box17503_7_gram1401_right := by decide +kernel

private def box17503_7_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1401_left.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_7_gram1402_run0 : Option (Grid 11) := box17503_7_gram1402_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1402_run0_eq : (box17503_7_gram1401_left.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8a94384a1a3814381a081508190318031)) = box17503_7_gram1402_run0 := by decide +kernel

private def box17503_7_gram1402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1402_run0.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8))).map Grid.toRows)
private def box17503_7_gram1402_run8 : Option (Grid 11) := box17503_7_gram1402_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1402_run8_eq : (box17503_7_gram1402_run0.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8)) = box17503_7_gram1402_run8 := by decide +kernel

private def box17503_7_gram1402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1402_run8.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1402_run16 : Option (Grid 11) := box17503_7_gram1402_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1402_run16_eq : (box17503_7_gram1402_run8.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0)) = box17503_7_gram1402_run16 := by decide +kernel

private def box17503_7_gram1402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1402_run16.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1402_run24 : Option (Grid 11) := box17503_7_gram1402_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1402_run24_eq : (box17503_7_gram1402_run16.bind (run row17503Orientation.signs 8 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_7_gram1402_run24 := by decide +kernel

private def box17503_7_gram1402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1402_run24.bind (run row17503Orientation.signs 7 0x40989285905282a0a285928582a0))).map Grid.toRows)
private def box17503_7_gram1402_run32 : Option (Grid 11) := box17503_7_gram1402_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1402_run32_eq : (box17503_7_gram1402_run24.bind (run row17503Orientation.signs 7 0x40989285905282a0a285928582a0)) = box17503_7_gram1402_run32 := by decide +kernel

private theorem box17503_7_gram1402_run : box17503_7_gram1401_left.bind (run row17503Orientation.signs 39 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8a94384a1a3814381a081508190318031) = box17503_7_gram1402_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8a94384a1a3814381a081508190318031 box17503_7_gram1402_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8 box17503_7_gram1402_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0 box17503_7_gram1402_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0 box17503_7_gram1402_run24_eq (box17503_7_gram1402_run32_eq))))

private def box17503_7_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1402_run32 0 0 8 10 (-26593235578386) false).map Grid.toRows)
private def box17503_7_gram1402_left : Option (Grid 11) := box17503_7_gram1402_leftRows.map Grid.ofRows
private theorem box17503_7_gram1402_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1402_run32 0 0 8 10 (-26593235578386) false = box17503_7_gram1402_left := by decide +kernel

private def box17503_7_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1402_run32 0 0 8 10 (-26593235578386) true).map Grid.toRows)
private def box17503_7_gram1402_right : Option (Grid 11) := box17503_7_gram1402_rightRows.map Grid.ofRows
private theorem box17503_7_gram1402_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1402_run32 0 0 8 10 (-26593235578386) true = box17503_7_gram1402_right := by decide +kernel

private def box17503_7_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1402_left.bind (run row17503Orientation.signs 8 0x905292a1a9419031a98091802150913093a890a850a8a28591a4a9439052a381a041a980))).map Grid.toRows)
private def box17503_7_gram1403_run0 : Option (Grid 11) := box17503_7_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1403_run0_eq : (box17503_7_gram1402_left.bind (run row17503Orientation.signs 8 0x905292a1a9419031a98091802150913093a890a850a8a28591a4a9439052a381a041a980)) = box17503_7_gram1403_run0 := by decide +kernel

private def box17503_7_gram1403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1403_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419031a98091802150913093a890a8))).map Grid.toRows)
private def box17503_7_gram1403_run8 : Option (Grid 11) := box17503_7_gram1403_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1403_run8_eq : (box17503_7_gram1403_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419031a98091802150913093a890a8)) = box17503_7_gram1403_run8 := by decide +kernel

private def box17503_7_gram1403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1403_run8.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_7_gram1403_run16 : Option (Grid 11) := box17503_7_gram1403_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1403_run16_eq : (box17503_7_gram1403_run8.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_7_gram1403_run16 := by decide +kernel

private theorem box17503_7_gram1403_run : box17503_7_gram1402_left.bind (run row17503Orientation.signs 18 0x905292a1a9419031a98091802150913093a890a850a8a28591a4a9439052a381a041a980) = box17503_7_gram1403_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a1a9419031a98091802150913093a890a850a8a28591a4a9439052a381a041a980 box17503_7_gram1403_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a9419031a98091802150913093a890a8 box17503_7_gram1403_run8_eq (box17503_7_gram1403_run16_eq))

def box17503_7_gram1403 : Tree 11 := .close 18 0x905292a1a9419031a98091802150913093a890a850a8a28591a4a9439052a381a041a980
private theorem box17503_7_gram1403_checked : box17503_7_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1402_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1403_run (by decide +kernel)

private def box17503_7_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1402_right.bind (run row17503Orientation.signs 8 0xa091a941a041a9809180913093a890a8409891a4a943905284a1a980))).map Grid.toRows)
private def box17503_7_gram1404_run0 : Option (Grid 11) := box17503_7_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1404_run0_eq : (box17503_7_gram1402_right.bind (run row17503Orientation.signs 8 0xa091a941a041a9809180913093a890a8409891a4a943905284a1a980)) = box17503_7_gram1404_run0 := by decide +kernel

private def box17503_7_gram1404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1404_run0.bind (run row17503Orientation.signs 6 0xa091a941a041a98091809130))).map Grid.toRows)
private def box17503_7_gram1404_run8 : Option (Grid 11) := box17503_7_gram1404_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1404_run8_eq : (box17503_7_gram1404_run0.bind (run row17503Orientation.signs 6 0xa091a941a041a98091809130)) = box17503_7_gram1404_run8 := by decide +kernel

private theorem box17503_7_gram1404_run : box17503_7_gram1402_right.bind (run row17503Orientation.signs 14 0xa091a941a041a9809180913093a890a8409891a4a943905284a1a980) = box17503_7_gram1404_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa091a941a041a9809180913093a890a8409891a4a943905284a1a980 box17503_7_gram1404_run0_eq (box17503_7_gram1404_run8_eq)

def box17503_7_gram1404 : Tree 11 := .close 14 0xa091a941a041a9809180913093a890a8409891a4a943905284a1a980
private theorem box17503_7_gram1404_checked : box17503_7_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1402_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1404_run (by decide +kernel)

def box17503_7_gram1402 : Tree 11 := .split 39 0x40989285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a28582a0a28582a0a28582a093a853a851a850a8a94384a1a3814381a081508190318031 8 10 (-26593235578386) box17503_7_gram1403 box17503_7_gram1404
private theorem box17503_7_gram1402_checked : box17503_7_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1401_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1402_run box17503_7_gram1402_left_eq box17503_7_gram1402_right_eq box17503_7_gram1403_checked box17503_7_gram1404_checked

private def box17503_7_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1401_right.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_7_gram1405_run0 : Option (Grid 11) := box17503_7_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run0_eq : (box17503_7_gram1401_right.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a94384a140a1a3814381a081508190318031)) = box17503_7_gram1405_run0 := by decide +kernel

private def box17503_7_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a943))).map Grid.toRows)
private def box17503_7_gram1405_run8 : Option (Grid 11) := box17503_7_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run8_eq : (box17503_7_gram1405_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a943)) = box17503_7_gram1405_run8 := by decide +kernel

private def box17503_7_gram1405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a1))).map Grid.toRows)
private def box17503_7_gram1405_run16 : Option (Grid 11) := box17503_7_gram1405_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run16_eq : (box17503_7_gram1405_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a1)) = box17503_7_gram1405_run16 := by decide +kernel

private def box17503_7_gram1405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a8))).map Grid.toRows)
private def box17503_7_gram1405_run24 : Option (Grid 11) := box17503_7_gram1405_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run24_eq : (box17503_7_gram1405_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a8)) = box17503_7_gram1405_run24 := by decide +kernel

private def box17503_7_gram1405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a85098))).map Grid.toRows)
private def box17503_7_gram1405_run32 : Option (Grid 11) := box17503_7_gram1405_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run32_eq : (box17503_7_gram1405_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a85098)) = box17503_7_gram1405_run32 := by decide +kernel

private def box17503_7_gram1405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a8))).map Grid.toRows)
private def box17503_7_gram1405_run40 : Option (Grid 11) := box17503_7_gram1405_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run40_eq : (box17503_7_gram1405_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a8)) = box17503_7_gram1405_run40 := by decide +kernel

private def box17503_7_gram1405_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381))).map Grid.toRows)
private def box17503_7_gram1405_run48 : Option (Grid 11) := box17503_7_gram1405_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run48_eq : (box17503_7_gram1405_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a29882a58295a384a94392434381)) = box17503_7_gram1405_run48 := by decide +kernel

private def box17503_7_gram1405_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1405_run48.bind (run row17503Orientation.signs 5 0x312032a921a993a892a8))).map Grid.toRows)
private def box17503_7_gram1405_run56 : Option (Grid 11) := box17503_7_gram1405_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1405_run56_eq : (box17503_7_gram1405_run48.bind (run row17503Orientation.signs 5 0x312032a921a993a892a8)) = box17503_7_gram1405_run56 := by decide +kernel

private theorem box17503_7_gram1405_run : box17503_7_gram1401_right.bind (run row17503Orientation.signs 61 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a94384a140a1a3814381a081508190318031) = box17503_7_gram1405_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a94384a140a1a3814381a081508190318031 box17503_7_gram1405_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a943 box17503_7_gram1405_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a1 box17503_7_gram1405_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a8 box17503_7_gram1405_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a85098 box17503_7_gram1405_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a8 box17503_7_gram1405_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a892a891a8a29882a58295a384a94392434381 box17503_7_gram1405_run48_eq (box17503_7_gram1405_run56_eq)))))))

def box17503_7_gram1405 : Tree 11 := .close 61 0x312032a921a993a892a891a8a29882a58295a384a94392434381a2514251849021509130a310421095a893a8a098509840989052a94195a850989285918390439052a941503195a893a882a5928591a451a49183a943954354a14381a251215093a853a851a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_7_gram1405_checked : box17503_7_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1401_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1405_run (by decide +kernel)

def box17503_7_gram1401 : Tree 11 := .split 11 0x93a882a5a251a94191a451a4918354a1a94151a451a8 1 8 (185376935159826) box17503_7_gram1402 box17503_7_gram1405
private theorem box17503_7_gram1401_checked : box17503_7_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1397_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1401_run box17503_7_gram1401_left_eq box17503_7_gram1401_right_eq box17503_7_gram1402_checked box17503_7_gram1405_checked

def box17503_7_gram1397 : Tree 11 := .split 5 0x84a554a151a851a4a371 8 10 (-32928917759124) box17503_7_gram1398 box17503_7_gram1401
private theorem box17503_7_gram1397_checked : box17503_7_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1396_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1397_run box17503_7_gram1397_left_eq box17503_7_gram1397_right_eq box17503_7_gram1398_checked box17503_7_gram1401_checked

private def box17503_7_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1396_right.bind (run row17503Orientation.signs 8 0x84a591a451a454a151a4918354a151a8a371a941))).map Grid.toRows)
private def box17503_7_gram1406_run0 : Option (Grid 11) := box17503_7_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1406_run0_eq : (box17503_7_gram1396_right.bind (run row17503Orientation.signs 8 0x84a591a451a454a151a4918354a151a8a371a941)) = box17503_7_gram1406_run0 := by decide +kernel

private def box17503_7_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1406_run0.bind (run row17503Orientation.signs 2 0x84a591a4))).map Grid.toRows)
private def box17503_7_gram1406_run8 : Option (Grid 11) := box17503_7_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1406_run8_eq : (box17503_7_gram1406_run0.bind (run row17503Orientation.signs 2 0x84a591a4)) = box17503_7_gram1406_run8 := by decide +kernel

private theorem box17503_7_gram1406_run : box17503_7_gram1396_right.bind (run row17503Orientation.signs 10 0x84a591a451a454a151a4918354a151a8a371a941) = box17503_7_gram1406_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a591a451a454a151a4918354a151a8a371a941 box17503_7_gram1406_run0_eq (box17503_7_gram1406_run8_eq)

private def box17503_7_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1406_run8 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1406_left : Option (Grid 11) := box17503_7_gram1406_leftRows.map Grid.ofRows
private theorem box17503_7_gram1406_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1406_run8 0 0 8 10 (-32928917759124) false = box17503_7_gram1406_left := by decide +kernel

private def box17503_7_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1406_run8 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1406_right : Option (Grid 11) := box17503_7_gram1406_rightRows.map Grid.ofRows
private theorem box17503_7_gram1406_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1406_run8 0 0 8 10 (-32928917759124) true = box17503_7_gram1406_right := by decide +kernel

private def box17503_7_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1406_left.bind (run row17503Orientation.signs 8 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941))).map Grid.toRows)
private def box17503_7_gram1407_run0 : Option (Grid 11) := box17503_7_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1407_run0_eq : (box17503_7_gram1406_left.bind (run row17503Orientation.signs 8 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941)) = box17503_7_gram1407_run0 := by decide +kernel

private def box17503_7_gram1407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1407_run0.bind (run row17503Orientation.signs 8 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a1))).map Grid.toRows)
private def box17503_7_gram1407_run8 : Option (Grid 11) := box17503_7_gram1407_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1407_run8_eq : (box17503_7_gram1407_run0.bind (run row17503Orientation.signs 8 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a1)) = box17503_7_gram1407_run8 := by decide +kernel

private def box17503_7_gram1407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1407_run8.bind (run row17503Orientation.signs 6 0x8295928551a454a195a893a8))).map Grid.toRows)
private def box17503_7_gram1407_run16 : Option (Grid 11) := box17503_7_gram1407_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1407_run16_eq : (box17503_7_gram1407_run8.bind (run row17503Orientation.signs 6 0x8295928551a454a195a893a8)) = box17503_7_gram1407_run16 := by decide +kernel

private theorem box17503_7_gram1407_run : box17503_7_gram1406_left.bind (run row17503Orientation.signs 22 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941) = box17503_7_gram1407_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941 box17503_7_gram1407_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a1 box17503_7_gram1407_run8_eq (box17503_7_gram1407_run16_eq))

private def box17503_7_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1407_run16 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1407_left : Option (Grid 11) := box17503_7_gram1407_leftRows.map Grid.ofRows
private theorem box17503_7_gram1407_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1407_run16 0 0 1 8 (185376935159826) false = box17503_7_gram1407_left := by decide +kernel

private def box17503_7_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1407_run16 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1407_right : Option (Grid 11) := box17503_7_gram1407_rightRows.map Grid.ofRows
private theorem box17503_7_gram1407_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1407_run16 0 0 1 8 (185376935159826) true = box17503_7_gram1407_right := by decide +kernel

private def box17503_7_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1407_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1408_run0 : Option (Grid 11) := box17503_7_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1408_run0_eq : (box17503_7_gram1407_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4a083a94384a1a3814381a08150818031)) = box17503_7_gram1408_run0 := by decide +kernel

private def box17503_7_gram1408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1408_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4))).map Grid.toRows)
private def box17503_7_gram1408_run8 : Option (Grid 11) := box17503_7_gram1408_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1408_run8_eq : (box17503_7_gram1408_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4)) = box17503_7_gram1408_run8 := by decide +kernel

private def box17503_7_gram1408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1408_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a251))).map Grid.toRows)
private def box17503_7_gram1408_run16 : Option (Grid 11) := box17503_7_gram1408_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1408_run16_eq : (box17503_7_gram1408_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a251)) = box17503_7_gram1408_run16 := by decide +kernel

private def box17503_7_gram1408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1408_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a58295))).map Grid.toRows)
private def box17503_7_gram1408_run24 : Option (Grid 11) := box17503_7_gram1408_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1408_run24_eq : (box17503_7_gram1408_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a58295)) = box17503_7_gram1408_run24 := by decide +kernel

private def box17503_7_gram1408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1408_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251))).map Grid.toRows)
private def box17503_7_gram1408_run32 : Option (Grid 11) := box17503_7_gram1408_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1408_run32_eq : (box17503_7_gram1408_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251)) = box17503_7_gram1408_run32 := by decide +kernel

private def box17503_7_gram1408_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1408_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram1408_run40 : Option (Grid 11) := box17503_7_gram1408_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1408_run40_eq : (box17503_7_gram1408_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram1408_run40 := by decide +kernel

private theorem box17503_7_gram1408_run : box17503_7_gram1407_left.bind (run row17503Orientation.signs 41 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4a083a94384a1a3814381a08150818031) = box17503_7_gram1408_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4a083a94384a1a3814381a08150818031 box17503_7_gram1408_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4 box17503_7_gram1408_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a251 box17503_7_gram1408_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a58295 box17503_7_gram1408_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a892a8a29882a591a4a251 box17503_7_gram1408_run32_eq (box17503_7_gram1408_run40_eq)))))

def box17503_7_gram1408 : Tree 11 := .close 41 0x321032a921a993a892a8a29882a591a4a251a941918091302130321032a882a5829591a451a4a293a943905254a14381a2519031215095a893a892a851a850a891a4a083a94384a1a3814381a08150818031
private theorem box17503_7_gram1408_checked : box17503_7_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1407_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1408_run (by decide +kernel)

private def box17503_7_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1407_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_7_gram1409_run0 : Option (Grid 11) := box17503_7_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1409_run0_eq : (box17503_7_gram1407_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_7_gram1409_run0 := by decide +kernel

private theorem box17503_7_gram1409_run : box17503_7_gram1407_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_7_gram1409_run0 :=
  box17503_7_gram1409_run0_eq

def box17503_7_gram1409 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_7_gram1409_checked : box17503_7_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1407_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1409_run (by decide +kernel)

def box17503_7_gram1407 : Tree 11 := .split 22 0x8295928551a454a195a893a884a582a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941 1 8 (185376935159826) box17503_7_gram1408 box17503_7_gram1409
private theorem box17503_7_gram1407_checked : box17503_7_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1406_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1407_run box17503_7_gram1407_left_eq box17503_7_gram1407_right_eq box17503_7_gram1408_checked box17503_7_gram1409_checked

private def box17503_7_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1406_right.bind (run row17503Orientation.signs 6 0x51a454a151a454a1a25151a8))).map Grid.toRows)
private def box17503_7_gram1410_run0 : Option (Grid 11) := box17503_7_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1410_run0_eq : (box17503_7_gram1406_right.bind (run row17503Orientation.signs 6 0x51a454a151a454a1a25151a8)) = box17503_7_gram1410_run0 := by decide +kernel

private theorem box17503_7_gram1410_run : box17503_7_gram1406_right.bind (run row17503Orientation.signs 6 0x51a454a151a454a1a25151a8) = box17503_7_gram1410_run0 :=
  box17503_7_gram1410_run0_eq

private def box17503_7_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1410_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1410_left : Option (Grid 11) := box17503_7_gram1410_leftRows.map Grid.ofRows
private theorem box17503_7_gram1410_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1410_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1410_left := by decide +kernel

private def box17503_7_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1410_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1410_right : Option (Grid 11) := box17503_7_gram1410_rightRows.map Grid.ofRows
private theorem box17503_7_gram1410_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1410_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1410_right := by decide +kernel

private def box17503_7_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1410_left.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a140a1a3814381a0815081a94190318031))).map Grid.toRows)
private def box17503_7_gram1411_run0 : Option (Grid 11) := box17503_7_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1411_run0_eq : (box17503_7_gram1410_left.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a140a1a3814381a0815081a94190318031)) = box17503_7_gram1411_run0 := by decide +kernel

private def box17503_7_gram1411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1411_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a1))).map Grid.toRows)
private def box17503_7_gram1411_run8 : Option (Grid 11) := box17503_7_gram1411_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1411_run8_eq : (box17503_7_gram1411_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a1)) = box17503_7_gram1411_run8 := by decide +kernel

private def box17503_7_gram1411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1411_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381))).map Grid.toRows)
private def box17503_7_gram1411_run16 : Option (Grid 11) := box17503_7_gram1411_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1411_run16_eq : (box17503_7_gram1411_run8.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381)) = box17503_7_gram1411_run16 := by decide +kernel

private def box17503_7_gram1411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1411_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a251849021505098829592859052))).map Grid.toRows)
private def box17503_7_gram1411_run24 : Option (Grid 11) := box17503_7_gram1411_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1411_run24_eq : (box17503_7_gram1411_run16.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a94390524381a251849021505098829592859052)) = box17503_7_gram1411_run24 := by decide +kernel

private def box17503_7_gram1411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1411_run24.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a9439052))).map Grid.toRows)
private def box17503_7_gram1411_run32 : Option (Grid 11) := box17503_7_gram1411_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1411_run32_eq : (box17503_7_gram1411_run24.bind (run row17503Orientation.signs 8 0x9320321032a993a892a890a8a298a9439052)) = box17503_7_gram1411_run32 := by decide +kernel

private def box17503_7_gram1411_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1411_run32.bind (run row17503Orientation.signs 1 0x9320))).map Grid.toRows)
private def box17503_7_gram1411_run40 : Option (Grid 11) := box17503_7_gram1411_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1411_run40_eq : (box17503_7_gram1411_run32.bind (run row17503Orientation.signs 1 0x9320)) = box17503_7_gram1411_run40 := by decide +kernel

private theorem box17503_7_gram1411_run : box17503_7_gram1410_left.bind (run row17503Orientation.signs 41 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a140a1a3814381a0815081a94190318031) = box17503_7_gram1411_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a140a1a3814381a0815081a94190318031 box17503_7_gram1411_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a1 box17503_7_gram1411_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381 box17503_7_gram1411_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9320321032a993a892a890a8a298a94390524381a251849021505098829592859052 box17503_7_gram1411_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9320321032a993a892a890a8a298a9439052 box17503_7_gram1411_run32_eq (box17503_7_gram1411_run40_eq)))))

def box17503_7_gram1411 : Tree 11 := .close 41 0x9320321032a993a892a890a8a298a94390524381a25184902150509882959285905295a893a890a89285a943954354a14381503182a093a853a851a850a8a94384a140a1a3814381a0815081a94190318031
private theorem box17503_7_gram1411_checked : box17503_7_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1410_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1411_run (by decide +kernel)

private def box17503_7_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1410_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_7_gram1412_run0 : Option (Grid 11) := box17503_7_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1412_run0_eq : (box17503_7_gram1410_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_7_gram1412_run0 := by decide +kernel

private theorem box17503_7_gram1412_run : box17503_7_gram1410_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_7_gram1412_run0 :=
  box17503_7_gram1412_run0_eq

def box17503_7_gram1412 : Tree 11 := .close 1 0x8051
private theorem box17503_7_gram1412_checked : box17503_7_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1410_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1412_run (by decide +kernel)

def box17503_7_gram1410 : Tree 11 := .split 6 0x51a454a151a454a1a25151a8 1 8 (185376935159826) box17503_7_gram1411 box17503_7_gram1412
private theorem box17503_7_gram1410_checked : box17503_7_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1406_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1410_run box17503_7_gram1410_left_eq box17503_7_gram1410_right_eq box17503_7_gram1411_checked box17503_7_gram1412_checked

def box17503_7_gram1406 : Tree 11 := .split 10 0x84a591a451a454a151a4918354a151a8a371a941 8 10 (-32928917759124) box17503_7_gram1407 box17503_7_gram1410
private theorem box17503_7_gram1406_checked : box17503_7_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1396_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1406_run box17503_7_gram1406_left_eq box17503_7_gram1406_right_eq box17503_7_gram1407_checked box17503_7_gram1410_checked

def box17503_7_gram1396 : Tree 11 := .split 3 0x938191a491a8 1 10 (159642561373885) box17503_7_gram1397 box17503_7_gram1406
private theorem box17503_7_gram1396_checked : box17503_7_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1380_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1396_run box17503_7_gram1396_left_eq box17503_7_gram1396_right_eq box17503_7_gram1397_checked box17503_7_gram1406_checked

def box17503_7_gram1380 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram1381 box17503_7_gram1396
theorem box17503_7_gram1380_checked : box17503_7_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1379_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1380_run box17503_7_gram1380_left_eq box17503_7_gram1380_right_eq box17503_7_gram1381_checked box17503_7_gram1396_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
