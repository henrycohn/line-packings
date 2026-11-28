module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1402_run : box17503_8_gram1384_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1384_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1384_right

private def box17503_8_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1384_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1402_left : Option (Grid 11) := box17503_8_gram1402_leftRows.map Grid.ofRows
private theorem box17503_8_gram1402_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1384_right 0 0 1 8 (173611780115567) false = box17503_8_gram1402_left := by decide +kernel

private def box17503_8_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1384_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1402_right : Option (Grid 11) := box17503_8_gram1402_rightRows.map Grid.ofRows
private theorem box17503_8_gram1402_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1384_right 0 0 1 8 (173611780115567) true = box17503_8_gram1402_right := by decide +kernel

private theorem box17503_8_gram1403_run : box17503_8_gram1402_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1402_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1402_left

private def box17503_8_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1402_left 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1403_left : Option (Grid 11) := box17503_8_gram1403_leftRows.map Grid.ofRows
private theorem box17503_8_gram1403_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1402_left 0 0 8 10 (-59235188271883) false = box17503_8_gram1403_left := by decide +kernel

private def box17503_8_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1402_left 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1403_right : Option (Grid 11) := box17503_8_gram1403_rightRows.map Grid.ofRows
private theorem box17503_8_gram1403_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1402_left 0 0 8 10 (-59235188271883) true = box17503_8_gram1403_right := by decide +kernel

private def box17503_8_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1403_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_8_gram1404_run0 : Option (Grid 11) := box17503_8_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1404_run0_eq : (box17503_8_gram1403_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_8_gram1404_run0 := by decide +kernel

private theorem box17503_8_gram1404_run : box17503_8_gram1403_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_8_gram1404_run0 :=
  box17503_8_gram1404_run0_eq

private def box17503_8_gram1404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1404_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1404_left : Option (Grid 11) := box17503_8_gram1404_leftRows.map Grid.ofRows
private theorem box17503_8_gram1404_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1404_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1404_left := by decide +kernel

private def box17503_8_gram1404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1404_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1404_right : Option (Grid 11) := box17503_8_gram1404_rightRows.map Grid.ofRows
private theorem box17503_8_gram1404_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1404_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1404_right := by decide +kernel

private def box17503_8_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1404_left.bind (run row17503Orientation.signs 7 0xa251a94151a454a151a891a451a4))).map Grid.toRows)
private def box17503_8_gram1405_run0 : Option (Grid 11) := box17503_8_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1405_run0_eq : (box17503_8_gram1404_left.bind (run row17503Orientation.signs 7 0xa251a94151a454a151a891a451a4)) = box17503_8_gram1405_run0 := by decide +kernel

private theorem box17503_8_gram1405_run : box17503_8_gram1404_left.bind (run row17503Orientation.signs 7 0xa251a94151a454a151a891a451a4) = box17503_8_gram1405_run0 :=
  box17503_8_gram1405_run0_eq

private def box17503_8_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1405_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1405_left : Option (Grid 11) := box17503_8_gram1405_leftRows.map Grid.ofRows
private theorem box17503_8_gram1405_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1405_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1405_left := by decide +kernel

private def box17503_8_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1405_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1405_right : Option (Grid 11) := box17503_8_gram1405_rightRows.map Grid.ofRows
private theorem box17503_8_gram1405_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1405_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1405_right := by decide +kernel

private def box17503_8_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1405_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a94395434381408182a053a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1406_run0 : Option (Grid 11) := box17503_8_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1406_run0_eq : (box17503_8_gram1405_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a94395434381408182a053a850a884a1a3819381a0818031)) = box17503_8_gram1406_run0 := by decide +kernel

private def box17503_8_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1406_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954343814081))).map Grid.toRows)
private def box17503_8_gram1406_run8 : Option (Grid 11) := box17503_8_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1406_run8_eq : (box17503_8_gram1406_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954343814081)) = box17503_8_gram1406_run8 := by decide +kernel

private def box17503_8_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1406_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_8_gram1406_run16 : Option (Grid 11) := box17503_8_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1406_run16_eq : (box17503_8_gram1406_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_8_gram1406_run16 := by decide +kernel

private theorem box17503_8_gram1406_run : box17503_8_gram1405_left.bind (run row17503Orientation.signs 19 0x841040989052928582a095a8a285a94395434381408182a053a850a884a1a3819381a0818031) = box17503_8_gram1406_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x841040989052928582a095a8a285a94395434381408182a053a850a884a1a3819381a0818031 box17503_8_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x841040989052928582a095a8a285a943954343814081 box17503_8_gram1406_run8_eq (box17503_8_gram1406_run16_eq))

def box17503_8_gram1406 : Tree 11 := .close 19 0x841040989052928582a095a8a285a94395434381408182a053a850a884a1a3819381a0818031
private theorem box17503_8_gram1406_checked : box17503_8_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1405_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1406_run (by decide +kernel)

private def box17503_8_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1405_right.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a94384a150a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_8_gram1407_run0 : Option (Grid 11) := box17503_8_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run0_eq : (box17503_8_gram1405_right.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a94384a150a1a38193814381a08184318031)) = box17503_8_gram1407_run0 := by decide +kernel

private def box17503_8_gram1407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a943))).map Grid.toRows)
private def box17503_8_gram1407_run8 : Option (Grid 11) := box17503_8_gram1407_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run8_eq : (box17503_8_gram1407_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a943)) = box17503_8_gram1407_run8 := by decide +kernel

private def box17503_8_gram1407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381))).map Grid.toRows)
private def box17503_8_gram1407_run16 : Option (Grid 11) := box17503_8_gram1407_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run16_eq : (box17503_8_gram1407_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381)) = box17503_8_gram1407_run16 := by decide +kernel

private def box17503_8_gram1407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a8))).map Grid.toRows)
private def box17503_8_gram1407_run24 : Option (Grid 11) := box17503_8_gram1407_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run24_eq : (box17503_8_gram1407_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a8)) = box17503_8_gram1407_run24 := by decide +kernel

private def box17503_8_gram1407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a8))).map Grid.toRows)
private def box17503_8_gram1407_run32 : Option (Grid 11) := box17503_8_gram1407_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run32_eq : (box17503_8_gram1407_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a8)) = box17503_8_gram1407_run32 := by decide +kernel

private def box17503_8_gram1407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run32.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a021503210))).map Grid.toRows)
private def box17503_8_gram1407_run40 : Option (Grid 11) := box17503_8_gram1407_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run40_eq : (box17503_8_gram1407_run32.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a021503210)) = box17503_8_gram1407_run40 := by decide +kernel

private def box17503_8_gram1407_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run40.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a8))).map Grid.toRows)
private def box17503_8_gram1407_run48 : Option (Grid 11) := box17503_8_gram1407_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run48_eq : (box17503_8_gram1407_run40.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a8)) = box17503_8_gram1407_run48 := by decide +kernel

private def box17503_8_gram1407_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run48.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a941918021303210))).map Grid.toRows)
private def box17503_8_gram1407_run56 : Option (Grid 11) := box17503_8_gram1407_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run56_eq : (box17503_8_gram1407_run48.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a941918021303210)) = box17503_8_gram1407_run56 := by decide +kernel

private def box17503_8_gram1407_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1407_run56.bind (run row17503Orientation.signs 7 0x9320321032a921a993a8a28591a4))).map Grid.toRows)
private def box17503_8_gram1407_run64 : Option (Grid 11) := box17503_8_gram1407_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1407_run64_eq : (box17503_8_gram1407_run56.bind (run row17503Orientation.signs 7 0x9320321032a921a993a8a28591a4)) = box17503_8_gram1407_run64 := by decide +kernel

private theorem box17503_8_gram1407_run : box17503_8_gram1405_right.bind (run row17503Orientation.signs 71 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a94384a150a1a38193814381a08184318031) = box17503_8_gram1407_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a94384a150a1a38193814381a08184318031 box17503_8_gram1407_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a943 box17503_8_gram1407_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381 box17503_8_gram1407_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a8 box17503_8_gram1407_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a8 box17503_8_gram1407_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a021503210 box17503_8_gram1407_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a8 box17503_8_gram1407_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x9320321032a921a993a8a28591a4905292a19081a251a941918021303210 box17503_8_gram1407_run56_eq (box17503_8_gram1407_run64_eq))))))))

def box17503_8_gram1407 : Tree 11 := .close 71 0x9320321032a921a993a8a28591a4905292a19081a251a94191802130321032a8905292a19081a25182a0213032a88295a285928591a4a25182a02150321095a88295a285928551a4a94395a893a88295a94354a192a1a25182a0215095a893a891a451a4a943954354a193814381a251903153a891a851a850a891a4a94384a150a1a38193814381a08184318031
private theorem box17503_8_gram1407_checked : box17503_8_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1405_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1407_run (by decide +kernel)

def box17503_8_gram1405 : Tree 11 := .split 7 0xa251a94151a454a151a891a451a4 1 8 (161374410411196) box17503_8_gram1406 box17503_8_gram1407
private theorem box17503_8_gram1405_checked : box17503_8_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1404_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1405_run box17503_8_gram1405_left_eq box17503_8_gram1405_right_eq box17503_8_gram1406_checked box17503_8_gram1407_checked

private def box17503_8_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1404_right.bind (run row17503Orientation.signs 8 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a941503153a891a851a891a451a484a1a381a031))).map Grid.toRows)
private def box17503_8_gram1408_run0 : Option (Grid 11) := box17503_8_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1408_run0_eq : (box17503_8_gram1404_right.bind (run row17503Orientation.signs 8 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a941503153a891a851a891a451a484a1a381a031)) = box17503_8_gram1408_run0 := by decide +kernel

private def box17503_8_gram1408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1408_run0.bind (run row17503Orientation.signs 8 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a9415031))).map Grid.toRows)
private def box17503_8_gram1408_run8 : Option (Grid 11) := box17503_8_gram1408_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1408_run8_eq : (box17503_8_gram1408_run0.bind (run row17503Orientation.signs 8 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a9415031)) = box17503_8_gram1408_run8 := by decide +kernel

private def box17503_8_gram1408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1408_run8.bind (run row17503Orientation.signs 8 0x93a884a5a25151a454a1a941903191a451a4954354a14381))).map Grid.toRows)
private def box17503_8_gram1408_run16 : Option (Grid 11) := box17503_8_gram1408_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1408_run16_eq : (box17503_8_gram1408_run8.bind (run row17503Orientation.signs 8 0x93a884a5a25151a454a1a941903191a451a4954354a14381)) = box17503_8_gram1408_run16 := by decide +kernel

private def box17503_8_gram1408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1408_run16.bind (run row17503Orientation.signs 4 0x93a884a5a25151a4))).map Grid.toRows)
private def box17503_8_gram1408_run24 : Option (Grid 11) := box17503_8_gram1408_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1408_run24_eq : (box17503_8_gram1408_run16.bind (run row17503Orientation.signs 4 0x93a884a5a25151a4)) = box17503_8_gram1408_run24 := by decide +kernel

private theorem box17503_8_gram1408_run : box17503_8_gram1404_right.bind (run row17503Orientation.signs 28 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a941503153a891a851a891a451a484a1a381a031) = box17503_8_gram1408_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a941503153a891a851a891a451a484a1a381a031 box17503_8_gram1408_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a9415031 box17503_8_gram1408_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a884a5a25151a454a1a941903191a451a4954354a14381 box17503_8_gram1408_run16_eq (box17503_8_gram1408_run24_eq)))

private def box17503_8_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1408_run24 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1408_left : Option (Grid 11) := box17503_8_gram1408_leftRows.map Grid.ofRows
private theorem box17503_8_gram1408_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1408_run24 0 0 1 8 (161374410411196) false = box17503_8_gram1408_left := by decide +kernel

private def box17503_8_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1408_run24 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1408_right : Option (Grid 11) := box17503_8_gram1408_rightRows.map Grid.ofRows
private theorem box17503_8_gram1408_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1408_run24 0 0 1 8 (161374410411196) true = box17503_8_gram1408_right := by decide +kernel

private def box17503_8_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1408_left.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a851a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1409_run0 : Option (Grid 11) := box17503_8_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1409_run0_eq : (box17503_8_gram1408_left.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a851a850a8a94384a1a3814381a0818031)) = box17503_8_gram1409_run0 := by decide +kernel

private def box17503_8_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1409_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_8_gram1409_run8 : Option (Grid 11) := box17503_8_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1409_run8_eq : (box17503_8_gram1409_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a8)) = box17503_8_gram1409_run8 := by decide +kernel

private def box17503_8_gram1409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1409_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a943))).map Grid.toRows)
private def box17503_8_gram1409_run16 : Option (Grid 11) := box17503_8_gram1409_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1409_run16_eq : (box17503_8_gram1409_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a943)) = box17503_8_gram1409_run16 := by decide +kernel

private def box17503_8_gram1409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1409_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943))).map Grid.toRows)
private def box17503_8_gram1409_run24 : Option (Grid 11) := box17503_8_gram1409_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1409_run24_eq : (box17503_8_gram1409_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943)) = box17503_8_gram1409_run24 := by decide +kernel

private def box17503_8_gram1409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1409_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a941918021802130))).map Grid.toRows)
private def box17503_8_gram1409_run32 : Option (Grid 11) := box17503_8_gram1409_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1409_run32_eq : (box17503_8_gram1409_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a8a28591a4905292a19081a251a941918021802130)) = box17503_8_gram1409_run32 := by decide +kernel

private def box17503_8_gram1409_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1409_run32.bind (run row17503Orientation.signs 7 0x9320321032a921a993a8a28591a4))).map Grid.toRows)
private def box17503_8_gram1409_run40 : Option (Grid 11) := box17503_8_gram1409_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1409_run40_eq : (box17503_8_gram1409_run32.bind (run row17503Orientation.signs 7 0x9320321032a921a993a8a28591a4)) = box17503_8_gram1409_run40 := by decide +kernel

private theorem box17503_8_gram1409_run : box17503_8_gram1408_left.bind (run row17503Orientation.signs 47 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a851a850a8a94384a1a3814381a0818031) = box17503_8_gram1409_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a851a850a8a94384a1a3814381a0818031 box17503_8_gram1409_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a8 box17503_8_gram1409_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a943 box17503_8_gram1409_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943 box17503_8_gram1409_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x9320321032a921a993a8a28591a4905292a19081a251a941918021802130 box17503_8_gram1409_run32_eq (box17503_8_gram1409_run40_eq)))))

def box17503_8_gram1409 : Tree 11 := .close 47 0x9320321032a921a993a8a28591a4905292a19081a251a94191802180213095a882953295928591a451a4a293a943905254a182a0321095a893a89285a94343819081a25182a0215095a893a853a851a850a8a94384a1a3814381a0818031
private theorem box17503_8_gram1409_checked : box17503_8_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1408_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1409_run (by decide +kernel)

private def box17503_8_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1408_right.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a484a3a94384a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram1410_run0 : Option (Grid 11) := box17503_8_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1410_run0_eq : (box17503_8_gram1408_right.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a484a3a94384a1a3814381a08184318031)) = box17503_8_gram1410_run0 := by decide +kernel

private def box17503_8_gram1410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1410_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a4))).map Grid.toRows)
private def box17503_8_gram1410_run8 : Option (Grid 11) := box17503_8_gram1410_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1410_run8_eq : (box17503_8_gram1410_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a4)) = box17503_8_gram1410_run8 := by decide +kernel

private def box17503_8_gram1410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1410_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081))).map Grid.toRows)
private def box17503_8_gram1410_run16 : Option (Grid 11) := box17503_8_gram1410_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1410_run16_eq : (box17503_8_gram1410_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081)) = box17503_8_gram1410_run16 := by decide +kernel

private def box17503_8_gram1410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1410_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a8))).map Grid.toRows)
private def box17503_8_gram1410_run24 : Option (Grid 11) := box17503_8_gram1410_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1410_run24_eq : (box17503_8_gram1410_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a8)) = box17503_8_gram1410_run24 := by decide +kernel

private def box17503_8_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1410_run24.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1))).map Grid.toRows)
private def box17503_8_gram1410_run32 : Option (Grid 11) := box17503_8_gram1410_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1410_run32_eq : (box17503_8_gram1410_run24.bind (run row17503Orientation.signs 8 0xa291a251a921a2809180213032a88295a293905292a1)) = box17503_8_gram1410_run32 := by decide +kernel

private def box17503_8_gram1410_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1410_run32.bind (run row17503Orientation.signs 3 0xa291a251a921))).map Grid.toRows)
private def box17503_8_gram1410_run40 : Option (Grid 11) := box17503_8_gram1410_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1410_run40_eq : (box17503_8_gram1410_run32.bind (run row17503Orientation.signs 3 0xa291a251a921)) = box17503_8_gram1410_run40 := by decide +kernel

private theorem box17503_8_gram1410_run : box17503_8_gram1408_right.bind (run row17503Orientation.signs 43 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a484a3a94384a1a3814381a08184318031) = box17503_8_gram1410_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a484a3a94384a1a3814381a08184318031 box17503_8_gram1410_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a4 box17503_8_gram1410_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081 box17503_8_gram1410_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a8 box17503_8_gram1410_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a251a921a2809180213032a88295a293905292a1 box17503_8_gram1410_run32_eq (box17503_8_gram1410_run40_eq)))))

def box17503_8_gram1410 : Tree 11 := .close 43 0xa291a251a921a2809180213032a88295a293905292a1a251a94191802130321095a893a832a882a5829591a4a943905292a143819081a251215095a893a891a851a850a891a484a3a94384a1a3814381a08184318031
private theorem box17503_8_gram1410_checked : box17503_8_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1408_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1410_run (by decide +kernel)

def box17503_8_gram1408 : Tree 11 := .split 28 0x93a884a5a25151a454a1a941903191a451a4954354a14381a94193a891a451a454a19381a941503153a891a851a891a451a484a1a381a031 1 8 (161374410411196) box17503_8_gram1409 box17503_8_gram1410
private theorem box17503_8_gram1408_checked : box17503_8_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1404_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1408_run box17503_8_gram1408_left_eq box17503_8_gram1408_right_eq box17503_8_gram1409_checked box17503_8_gram1410_checked

def box17503_8_gram1404 : Tree 11 := .split 1 0x91a8 1 10 (160217974637284) box17503_8_gram1405 box17503_8_gram1408
private theorem box17503_8_gram1404_checked : box17503_8_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1403_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1404_run box17503_8_gram1404_left_eq box17503_8_gram1404_right_eq box17503_8_gram1405_checked box17503_8_gram1408_checked

private def box17503_8_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1403_right.bind (run row17503Orientation.signs 2 0x51a491a8))).map Grid.toRows)
private def box17503_8_gram1411_run0 : Option (Grid 11) := box17503_8_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1411_run0_eq : (box17503_8_gram1403_right.bind (run row17503Orientation.signs 2 0x51a491a8)) = box17503_8_gram1411_run0 := by decide +kernel

private theorem box17503_8_gram1411_run : box17503_8_gram1403_right.bind (run row17503Orientation.signs 2 0x51a491a8) = box17503_8_gram1411_run0 :=
  box17503_8_gram1411_run0_eq

private def box17503_8_gram1411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1411_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1411_left : Option (Grid 11) := box17503_8_gram1411_leftRows.map Grid.ofRows
private theorem box17503_8_gram1411_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1411_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1411_left := by decide +kernel

private def box17503_8_gram1411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1411_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1411_right : Option (Grid 11) := box17503_8_gram1411_rightRows.map Grid.ofRows
private theorem box17503_8_gram1411_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1411_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1411_right := by decide +kernel

private def box17503_8_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1411_left.bind (run row17503Orientation.signs 8 0x903191a4a9819381a25151a891a484a1))).map Grid.toRows)
private def box17503_8_gram1412_run0 : Option (Grid 11) := box17503_8_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1412_run0_eq : (box17503_8_gram1411_left.bind (run row17503Orientation.signs 8 0x903191a4a9819381a25151a891a484a1)) = box17503_8_gram1412_run0 := by decide +kernel

private theorem box17503_8_gram1412_run : box17503_8_gram1411_left.bind (run row17503Orientation.signs 8 0x903191a4a9819381a25151a891a484a1) = box17503_8_gram1412_run0 :=
  box17503_8_gram1412_run0_eq

private def box17503_8_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1412_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1412_left : Option (Grid 11) := box17503_8_gram1412_leftRows.map Grid.ofRows
private theorem box17503_8_gram1412_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1412_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1412_left := by decide +kernel

private def box17503_8_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1412_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1412_right : Option (Grid 11) := box17503_8_gram1412_rightRows.map Grid.ofRows
private theorem box17503_8_gram1412_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1412_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1412_right := by decide +kernel

private def box17503_8_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1412_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_8_gram1413_run0 : Option (Grid 11) := box17503_8_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1413_run0_eq : (box17503_8_gram1412_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031)) = box17503_8_gram1413_run0 := by decide +kernel

private def box17503_8_gram1413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1413_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_8_gram1413_run8 : Option (Grid 11) := box17503_8_gram1413_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1413_run8_eq : (box17503_8_gram1413_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1a9819381438182a053a8)) = box17503_8_gram1413_run8 := by decide +kernel

private def box17503_8_gram1413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1413_run8.bind (run row17503Orientation.signs 6 0x80949052928582a095a8a285))).map Grid.toRows)
private def box17503_8_gram1413_run16 : Option (Grid 11) := box17503_8_gram1413_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1413_run16_eq : (box17503_8_gram1413_run8.bind (run row17503Orientation.signs 6 0x80949052928582a095a8a285)) = box17503_8_gram1413_run16 := by decide +kernel

private theorem box17503_8_gram1413_run : box17503_8_gram1412_left.bind (run row17503Orientation.signs 22 0x80949052928582a095a8a285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031) = box17503_8_gram1413_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80949052928582a095a8a285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031 box17503_8_gram1413_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80949052928582a095a8a285a943954354a1a9819381438182a053a8 box17503_8_gram1413_run8_eq (box17503_8_gram1413_run16_eq))

def box17503_8_gram1413 : Tree 11 := .close 22 0x80949052928582a095a8a285a943954354a1a9819381438182a053a851a850a8918484a1a381a08140818031
private theorem box17503_8_gram1413_checked : box17503_8_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1412_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1413_run (by decide +kernel)

private def box17503_8_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1412_right.bind (run row17503Orientation.signs 8 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a1a981a38193814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1414_run0 : Option (Grid 11) := box17503_8_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1414_run0_eq : (box17503_8_gram1412_right.bind (run row17503Orientation.signs 8 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a1a981a38193814381a08150818031)) = box17503_8_gram1414_run0 := by decide +kernel

private def box17503_8_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1414_run0.bind (run row17503Orientation.signs 8 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a943))).map Grid.toRows)
private def box17503_8_gram1414_run8 : Option (Grid 11) := box17503_8_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1414_run8_eq : (box17503_8_gram1414_run0.bind (run row17503Orientation.signs 8 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a943)) = box17503_8_gram1414_run8 := by decide +kernel

private def box17503_8_gram1414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1414_run8.bind (run row17503Orientation.signs 8 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943))).map Grid.toRows)
private def box17503_8_gram1414_run16 : Option (Grid 11) := box17503_8_gram1414_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1414_run16_eq : (box17503_8_gram1414_run8.bind (run row17503Orientation.signs 8 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943)) = box17503_8_gram1414_run16 := by decide +kernel

private def box17503_8_gram1414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1414_run16.bind (run row17503Orientation.signs 6 0xa194a98091809130905295a8))).map Grid.toRows)
private def box17503_8_gram1414_run24 : Option (Grid 11) := box17503_8_gram1414_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1414_run24_eq : (box17503_8_gram1414_run16.bind (run row17503Orientation.signs 6 0xa194a98091809130905295a8)) = box17503_8_gram1414_run24 := by decide +kernel

private theorem box17503_8_gram1414_run : box17503_8_gram1412_right.bind (run row17503Orientation.signs 30 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a1a981a38193814381a08150818031) = box17503_8_gram1414_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a1a981a38193814381a08150818031 box17503_8_gram1414_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a943 box17503_8_gram1414_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943 box17503_8_gram1414_run16_eq (box17503_8_gram1414_run24_eq)))

def box17503_8_gram1414 : Tree 11 := .close 30 0xa194a98091809130905295a890a89285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a1a981a38193814381a08150818031
private theorem box17503_8_gram1414_checked : box17503_8_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1412_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1414_run (by decide +kernel)

def box17503_8_gram1412 : Tree 11 := .split 8 0x903191a4a9819381a25151a891a484a1 1 8 (161374410411196) box17503_8_gram1413 box17503_8_gram1414
private theorem box17503_8_gram1412_checked : box17503_8_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1411_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1412_run box17503_8_gram1412_left_eq box17503_8_gram1412_right_eq box17503_8_gram1413_checked box17503_8_gram1414_checked

private def box17503_8_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1411_right.bind (run row17503Orientation.signs 8 0x903193a854a1a251a94184a591a451a454a19381a94153a891a851a851a484a154a1a381))).map Grid.toRows)
private def box17503_8_gram1415_run0 : Option (Grid 11) := box17503_8_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1415_run0_eq : (box17503_8_gram1411_right.bind (run row17503Orientation.signs 8 0x903193a854a1a251a94184a591a451a454a19381a94153a891a851a851a484a154a1a381)) = box17503_8_gram1415_run0 := by decide +kernel

private def box17503_8_gram1415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1415_run0.bind (run row17503Orientation.signs 8 0x903193a854a1a251a94184a591a451a454a19381))).map Grid.toRows)
private def box17503_8_gram1415_run8 : Option (Grid 11) := box17503_8_gram1415_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1415_run8_eq : (box17503_8_gram1415_run0.bind (run row17503Orientation.signs 8 0x903193a854a1a251a94184a591a451a454a19381)) = box17503_8_gram1415_run8 := by decide +kernel

private def box17503_8_gram1415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1415_run8.bind (run row17503Orientation.signs 2 0x903193a8))).map Grid.toRows)
private def box17503_8_gram1415_run16 : Option (Grid 11) := box17503_8_gram1415_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1415_run16_eq : (box17503_8_gram1415_run8.bind (run row17503Orientation.signs 2 0x903193a8)) = box17503_8_gram1415_run16 := by decide +kernel

private theorem box17503_8_gram1415_run : box17503_8_gram1411_right.bind (run row17503Orientation.signs 18 0x903193a854a1a251a94184a591a451a454a19381a94153a891a851a851a484a154a1a381) = box17503_8_gram1415_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x903193a854a1a251a94184a591a451a454a19381a94153a891a851a851a484a154a1a381 box17503_8_gram1415_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x903193a854a1a251a94184a591a451a454a19381 box17503_8_gram1415_run8_eq (box17503_8_gram1415_run16_eq))

private def box17503_8_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1415_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1415_left : Option (Grid 11) := box17503_8_gram1415_leftRows.map Grid.ofRows
private theorem box17503_8_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1415_run16 0 0 1 8 (161374410411196) false = box17503_8_gram1415_left := by decide +kernel

private def box17503_8_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1415_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1415_right : Option (Grid 11) := box17503_8_gram1415_rightRows.map Grid.ofRows
private theorem box17503_8_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1415_run16 0 0 1 8 (161374410411196) true = box17503_8_gram1415_right := by decide +kernel

private def box17503_8_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1415_left.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8a943504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1416_run0 : Option (Grid 11) := box17503_8_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1416_run0_eq : (box17503_8_gram1415_left.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8a943504384a140a1a3814381a0818031)) = box17503_8_gram1416_run0 := by decide +kernel

private def box17503_8_gram1416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1416_run0.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8))).map Grid.toRows)
private def box17503_8_gram1416_run8 : Option (Grid 11) := box17503_8_gram1416_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1416_run8_eq : (box17503_8_gram1416_run0.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8)) = box17503_8_gram1416_run8 := by decide +kernel

private def box17503_8_gram1416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1416_run8.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943))).map Grid.toRows)
private def box17503_8_gram1416_run16 : Option (Grid 11) := box17503_8_gram1416_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1416_run16_eq : (box17503_8_gram1416_run8.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943)) = box17503_8_gram1416_run16 := by decide +kernel

private def box17503_8_gram1416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1416_run16.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a943))).map Grid.toRows)
private def box17503_8_gram1416_run24 : Option (Grid 11) := box17503_8_gram1416_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1416_run24_eq : (box17503_8_gram1416_run16.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a943)) = box17503_8_gram1416_run24 := by decide +kernel

private def box17503_8_gram1416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1416_run24.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9))).map Grid.toRows)
private def box17503_8_gram1416_run32 : Option (Grid 11) := box17503_8_gram1416_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1416_run32_eq : (box17503_8_gram1416_run24.bind (run row17503Orientation.signs 8 0xa921a2802180824042302130841082a932a9)) = box17503_8_gram1416_run32 := by decide +kernel

private def box17503_8_gram1416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1416_run32.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_8_gram1416_run40 : Option (Grid 11) := box17503_8_gram1416_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1416_run40_eq : (box17503_8_gram1416_run32.bind (run row17503Orientation.signs 1 0xa921)) = box17503_8_gram1416_run40 := by decide +kernel

private theorem box17503_8_gram1416_run : box17503_8_gram1415_left.bind (run row17503Orientation.signs 41 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8a943504384a140a1a3814381a0818031) = box17503_8_gram1416_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8a943504384a140a1a3814381a0818031 box17503_8_gram1416_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8 box17503_8_gram1416_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943 box17503_8_gram1416_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a943 box17503_8_gram1416_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa921a2802180824042302130841082a932a9 box17503_8_gram1416_run32_eq (box17503_8_gram1416_run40_eq)))))

def box17503_8_gram1416 : Tree 11 := .close 41 0xa921a2802180824042302130841082a932a9a298429840988295a285928591a4a9439052425182a095a893a8a2859285a943954354a1438182a093a853a851a850a8a943504384a140a1a3814381a0818031
private theorem box17503_8_gram1416_checked : box17503_8_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1415_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1416_run (by decide +kernel)

private def box17503_8_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1415_right.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1417_run0 : Option (Grid 11) := box17503_8_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run0_eq : (box17503_8_gram1415_right.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a150a1a3814381a0818031)) = box17503_8_gram1417_run0 := by decide +kernel

private def box17503_8_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1417_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8))).map Grid.toRows)
private def box17503_8_gram1417_run8 : Option (Grid 11) := box17503_8_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run8_eq : (box17503_8_gram1417_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8)) = box17503_8_gram1417_run8 := by decide +kernel

private def box17503_8_gram1417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1417_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3))).map Grid.toRows)
private def box17503_8_gram1417_run16 : Option (Grid 11) := box17503_8_gram1417_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run16_eq : (box17503_8_gram1417_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3)) = box17503_8_gram1417_run16 := by decide +kernel

private def box17503_8_gram1417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1417_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a251))).map Grid.toRows)
private def box17503_8_gram1417_run24 : Option (Grid 11) := box17503_8_gram1417_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run24_eq : (box17503_8_gram1417_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a251)) = box17503_8_gram1417_run24 := by decide +kernel

private def box17503_8_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1417_run24.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a58295))).map Grid.toRows)
private def box17503_8_gram1417_run32 : Option (Grid 11) := box17503_8_gram1417_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run32_eq : (box17503_8_gram1417_run24.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a58295)) = box17503_8_gram1417_run32 := by decide +kernel

private def box17503_8_gram1417_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1417_run32.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941))).map Grid.toRows)
private def box17503_8_gram1417_run40 : Option (Grid 11) := box17503_8_gram1417_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run40_eq : (box17503_8_gram1417_run32.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5829591a4a251a941)) = box17503_8_gram1417_run40 := by decide +kernel

private def box17503_8_gram1417_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1417_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_8_gram1417_run48 : Option (Grid 11) := box17503_8_gram1417_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1417_run48_eq : (box17503_8_gram1417_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_8_gram1417_run48 := by decide +kernel

private theorem box17503_8_gram1417_run : box17503_8_gram1415_right.bind (run row17503Orientation.signs 49 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a150a1a3814381a0818031) = box17503_8_gram1417_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a150a1a3814381a0818031 box17503_8_gram1417_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8 box17503_8_gram1417_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3 box17503_8_gram1417_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a251 box17503_8_gram1417_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a58295 box17503_8_gram1417_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a993a8219882a5829591a4a251a941 box17503_8_gram1417_run40_eq (box17503_8_gram1417_run48_eq))))))

def box17503_8_gram1417 : Tree 11 := .close 49 0x321032a993a8219882a5829591a4a251a941918091302130321095a832a882a5829591a451a492a3a293a943905254a1a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a150a1a3814381a0818031
private theorem box17503_8_gram1417_checked : box17503_8_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1415_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1417_run (by decide +kernel)

def box17503_8_gram1415 : Tree 11 := .split 18 0x903193a854a1a251a94184a591a451a454a19381a94153a891a851a851a484a154a1a381 1 8 (161374410411196) box17503_8_gram1416 box17503_8_gram1417
private theorem box17503_8_gram1415_checked : box17503_8_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1411_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1415_run box17503_8_gram1415_left_eq box17503_8_gram1415_right_eq box17503_8_gram1416_checked box17503_8_gram1417_checked

def box17503_8_gram1411 : Tree 11 := .split 2 0x51a491a8 1 10 (160217974637284) box17503_8_gram1412 box17503_8_gram1415
private theorem box17503_8_gram1411_checked : box17503_8_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1403_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1411_run box17503_8_gram1411_left_eq box17503_8_gram1411_right_eq box17503_8_gram1412_checked box17503_8_gram1415_checked

def box17503_8_gram1403 : Tree 11 := .split 0 0x0 8 10 (-59235188271883) box17503_8_gram1404 box17503_8_gram1411
private theorem box17503_8_gram1403_checked : box17503_8_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1402_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1403_run box17503_8_gram1403_left_eq box17503_8_gram1403_right_eq box17503_8_gram1404_checked box17503_8_gram1411_checked

private def box17503_8_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1402_right.bind (run row17503Orientation.signs 8 0x51a454a1a941519891a451a49381a941a31091a8a08184318031))).map Grid.toRows)
private def box17503_8_gram1418_run0 : Option (Grid 11) := box17503_8_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1418_run0_eq : (box17503_8_gram1402_right.bind (run row17503Orientation.signs 8 0x51a454a1a941519891a451a49381a941a31091a8a08184318031)) = box17503_8_gram1418_run0 := by decide +kernel

private def box17503_8_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1418_run0.bind (run row17503Orientation.signs 5 0x51a454a1a941519891a4))).map Grid.toRows)
private def box17503_8_gram1418_run8 : Option (Grid 11) := box17503_8_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1418_run8_eq : (box17503_8_gram1418_run0.bind (run row17503Orientation.signs 5 0x51a454a1a941519891a4)) = box17503_8_gram1418_run8 := by decide +kernel

private theorem box17503_8_gram1418_run : box17503_8_gram1402_right.bind (run row17503Orientation.signs 13 0x51a454a1a941519891a451a49381a941a31091a8a08184318031) = box17503_8_gram1418_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x51a454a1a941519891a451a49381a941a31091a8a08184318031 box17503_8_gram1418_run0_eq (box17503_8_gram1418_run8_eq)

private def box17503_8_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1418_run8 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1418_left : Option (Grid 11) := box17503_8_gram1418_leftRows.map Grid.ofRows
private theorem box17503_8_gram1418_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1418_run8 0 0 8 10 (-59235188271883) false = box17503_8_gram1418_left := by decide +kernel

private def box17503_8_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1418_run8 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1418_right : Option (Grid 11) := box17503_8_gram1418_rightRows.map Grid.ofRows
private theorem box17503_8_gram1418_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1418_run8 0 0 8 10 (-59235188271883) true = box17503_8_gram1418_right := by decide +kernel

private def box17503_8_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1418_left.bind (run row17503Orientation.signs 8 0x50a8954354a143815031a31093a853a891a851a884a1a081))).map Grid.toRows)
private def box17503_8_gram1419_run0 : Option (Grid 11) := box17503_8_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1419_run0_eq : (box17503_8_gram1418_left.bind (run row17503Orientation.signs 8 0x50a8954354a143815031a31093a853a891a851a884a1a081)) = box17503_8_gram1419_run0 := by decide +kernel

private def box17503_8_gram1419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1419_run0.bind (run row17503Orientation.signs 4 0x50a8954354a14381))).map Grid.toRows)
private def box17503_8_gram1419_run8 : Option (Grid 11) := box17503_8_gram1419_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1419_run8_eq : (box17503_8_gram1419_run0.bind (run row17503Orientation.signs 4 0x50a8954354a14381)) = box17503_8_gram1419_run8 := by decide +kernel

private theorem box17503_8_gram1419_run : box17503_8_gram1418_left.bind (run row17503Orientation.signs 12 0x50a8954354a143815031a31093a853a891a851a884a1a081) = box17503_8_gram1419_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x50a8954354a143815031a31093a853a891a851a884a1a081 box17503_8_gram1419_run0_eq (box17503_8_gram1419_run8_eq)

private def box17503_8_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1419_run8 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1419_left : Option (Grid 11) := box17503_8_gram1419_leftRows.map Grid.ofRows
private theorem box17503_8_gram1419_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1419_run8 0 0 1 10 (160217974637284) false = box17503_8_gram1419_left := by decide +kernel

private def box17503_8_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1419_run8 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1419_right : Option (Grid 11) := box17503_8_gram1419_rightRows.map Grid.ofRows
private theorem box17503_8_gram1419_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1419_run8 0 0 1 10 (160217974637284) true = box17503_8_gram1419_right := by decide +kernel

private def box17503_8_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1419_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251a941215095a851a891a451a454a1a941))).map Grid.toRows)
private def box17503_8_gram1420_run0 : Option (Grid 11) := box17503_8_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run0_eq : (box17503_8_gram1419_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251a941215095a851a891a451a454a1a941)) = box17503_8_gram1420_run0 := by decide +kernel

private def box17503_8_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251))).map Grid.toRows)
private def box17503_8_gram1420_run8 : Option (Grid 11) := box17503_8_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run8_eq : (box17503_8_gram1420_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251)) = box17503_8_gram1420_run8 := by decide +kernel

private def box17503_8_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a2859285))).map Grid.toRows)
private def box17503_8_gram1420_run16 : Option (Grid 11) := box17503_8_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run16_eq : (box17503_8_gram1420_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a2859285)) = box17503_8_gram1420_run16 := by decide +kernel

private def box17503_8_gram1420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285))).map Grid.toRows)
private def box17503_8_gram1420_run24 : Option (Grid 11) := box17503_8_gram1420_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run24_eq : (box17503_8_gram1420_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285)) = box17503_8_gram1420_run24 := by decide +kernel

private def box17503_8_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a2512150))).map Grid.toRows)
private def box17503_8_gram1420_run32 : Option (Grid 11) := box17503_8_gram1420_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run32_eq : (box17503_8_gram1420_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a2512150)) = box17503_8_gram1420_run32 := by decide +kernel

private def box17503_8_gram1420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a251))).map Grid.toRows)
private def box17503_8_gram1420_run40 : Option (Grid 11) := box17503_8_gram1420_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run40_eq : (box17503_8_gram1420_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a251)) = box17503_8_gram1420_run40 := by decide +kernel

private def box17503_8_gram1420_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5))).map Grid.toRows)
private def box17503_8_gram1420_run48 : Option (Grid 11) := box17503_8_gram1420_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run48_eq : (box17503_8_gram1420_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a251a941a32191302130321032a882a5)) = box17503_8_gram1420_run48 := by decide +kernel

private def box17503_8_gram1420_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1420_run48.bind (run row17503Orientation.signs 5 0x312032a921a993a891a4))).map Grid.toRows)
private def box17503_8_gram1420_run56 : Option (Grid 11) := box17503_8_gram1420_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1420_run56_eq : (box17503_8_gram1420_run48.bind (run row17503Orientation.signs 5 0x312032a921a993a891a4)) = box17503_8_gram1420_run56 := by decide +kernel

private theorem box17503_8_gram1420_run : box17503_8_gram1419_left.bind (run row17503Orientation.signs 61 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251a941215095a851a891a451a454a1a941) = box17503_8_gram1420_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251a941215095a851a891a451a454a1a941 box17503_8_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251 box17503_8_gram1420_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a2859285 box17503_8_gram1420_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285 box17503_8_gram1420_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a2512150 box17503_8_gram1420_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a251 box17503_8_gram1420_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a891a4a251a941a32191302130321032a882a5 box17503_8_gram1420_run48_eq (box17503_8_gram1420_run56_eq)))))))

def box17503_8_gram1420 : Tree 11 := .close 61 0x312032a921a993a891a4a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a58295a285a251215095a850988295905292a882a58295a285a251a941903193a892a88295a285928591a451a454a195a882a5829592a1a251a941215095a851a891a451a454a1a941
private theorem box17503_8_gram1420_checked : box17503_8_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1419_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1420_run (by decide +kernel)

private def box17503_8_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1419_right.bind (run row17503Orientation.signs 8 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a851a850a891a451a4a381a081a941a031))).map Grid.toRows)
private def box17503_8_gram1421_run0 : Option (Grid 11) := box17503_8_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1421_run0_eq : (box17503_8_gram1419_right.bind (run row17503Orientation.signs 8 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a851a850a891a451a4a381a081a941a031)) = box17503_8_gram1421_run0 := by decide +kernel

private def box17503_8_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1421_run0.bind (run row17503Orientation.signs 8 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a8))).map Grid.toRows)
private def box17503_8_gram1421_run8 : Option (Grid 11) := box17503_8_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1421_run8_eq : (box17503_8_gram1421_run0.bind (run row17503Orientation.signs 8 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a8)) = box17503_8_gram1421_run8 := by decide +kernel

private def box17503_8_gram1421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1421_run8.bind (run row17503Orientation.signs 6 0xa291a25192312130321032a9))).map Grid.toRows)
private def box17503_8_gram1421_run16 : Option (Grid 11) := box17503_8_gram1421_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1421_run16_eq : (box17503_8_gram1421_run8.bind (run row17503Orientation.signs 6 0xa291a25192312130321032a9)) = box17503_8_gram1421_run16 := by decide +kernel

private theorem box17503_8_gram1421_run : box17503_8_gram1419_right.bind (run row17503Orientation.signs 22 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a851a850a891a451a4a381a081a941a031) = box17503_8_gram1421_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a851a850a891a451a4a381a081a941a031 box17503_8_gram1421_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a8 box17503_8_gram1421_run8_eq (box17503_8_gram1421_run16_eq))

def box17503_8_gram1421 : Tree 11 := .close 22 0xa291a25192312130321032a993a8a293a251a9412150a31093a891a851a850a891a451a4a381a081a941a031
private theorem box17503_8_gram1421_checked : box17503_8_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1419_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1421_run (by decide +kernel)

def box17503_8_gram1419 : Tree 11 := .split 12 0x50a8954354a143815031a31093a853a891a851a884a1a081 1 10 (160217974637284) box17503_8_gram1420 box17503_8_gram1421
private theorem box17503_8_gram1419_checked : box17503_8_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1418_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1419_run box17503_8_gram1419_left_eq box17503_8_gram1419_right_eq box17503_8_gram1420_checked box17503_8_gram1421_checked

private def box17503_8_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1418_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_8_gram1422_run0 : Option (Grid 11) := box17503_8_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1422_run0_eq : (box17503_8_gram1418_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_8_gram1422_run0 := by decide +kernel

private theorem box17503_8_gram1422_run : box17503_8_gram1418_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_8_gram1422_run0 :=
  box17503_8_gram1422_run0_eq

private def box17503_8_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1422_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1422_left : Option (Grid 11) := box17503_8_gram1422_leftRows.map Grid.ofRows
private theorem box17503_8_gram1422_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1422_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1422_left := by decide +kernel

private def box17503_8_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1422_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1422_right : Option (Grid 11) := box17503_8_gram1422_rightRows.map Grid.ofRows
private theorem box17503_8_gram1422_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1422_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1422_right := by decide +kernel

private def box17503_8_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1422_left.bind (run row17503Orientation.signs 8 0x93a884a582a5a251a94151a4954354a1438193a851a851a484a154a1))).map Grid.toRows)
private def box17503_8_gram1423_run0 : Option (Grid 11) := box17503_8_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1423_run0_eq : (box17503_8_gram1422_left.bind (run row17503Orientation.signs 8 0x93a884a582a5a251a94151a4954354a1438193a851a851a484a154a1)) = box17503_8_gram1423_run0 := by decide +kernel

private def box17503_8_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1423_run0.bind (run row17503Orientation.signs 6 0x93a884a582a5a251a94151a4))).map Grid.toRows)
private def box17503_8_gram1423_run8 : Option (Grid 11) := box17503_8_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1423_run8_eq : (box17503_8_gram1423_run0.bind (run row17503Orientation.signs 6 0x93a884a582a5a251a94151a4)) = box17503_8_gram1423_run8 := by decide +kernel

private theorem box17503_8_gram1423_run : box17503_8_gram1422_left.bind (run row17503Orientation.signs 14 0x93a884a582a5a251a94151a4954354a1438193a851a851a484a154a1) = box17503_8_gram1423_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a884a582a5a251a94151a4954354a1438193a851a851a484a154a1 box17503_8_gram1423_run0_eq (box17503_8_gram1423_run8_eq)

private def box17503_8_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1423_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1423_left : Option (Grid 11) := box17503_8_gram1423_leftRows.map Grid.ofRows
private theorem box17503_8_gram1423_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1423_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1423_left := by decide +kernel

private def box17503_8_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1423_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1423_right : Option (Grid 11) := box17503_8_gram1423_rightRows.map Grid.ofRows
private theorem box17503_8_gram1423_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1423_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1423_right := by decide +kernel

private def box17503_8_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1423_left.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8a94384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1424_run0 : Option (Grid 11) := box17503_8_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run0_eq : (box17503_8_gram1423_left.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8a94384a150a140a1a3814381a0818031)) = box17503_8_gram1424_run0 := by decide +kernel

private def box17503_8_gram1424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run0.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8))).map Grid.toRows)
private def box17503_8_gram1424_run8 : Option (Grid 11) := box17503_8_gram1424_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run8_eq : (box17503_8_gram1424_run0.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8)) = box17503_8_gram1424_run8 := by decide +kernel

private def box17503_8_gram1424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run8.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a943))).map Grid.toRows)
private def box17503_8_gram1424_run16 : Option (Grid 11) := box17503_8_gram1424_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run16_eq : (box17503_8_gram1424_run8.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a943)) = box17503_8_gram1424_run16 := by decide +kernel

private def box17503_8_gram1424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run16.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a94390529031))).map Grid.toRows)
private def box17503_8_gram1424_run24 : Option (Grid 11) := box17503_8_gram1424_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run24_eq : (box17503_8_gram1424_run16.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a94390529031)) = box17503_8_gram1424_run24 := by decide +kernel

private def box17503_8_gram1424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run24.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4))).map Grid.toRows)
private def box17503_8_gram1424_run32 : Option (Grid 11) := box17503_8_gram1424_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run32_eq : (box17503_8_gram1424_run24.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4)) = box17503_8_gram1424_run32 := by decide +kernel

private def box17503_8_gram1424_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run32.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1))).map Grid.toRows)
private def box17503_8_gram1424_run40 : Option (Grid 11) := box17503_8_gram1424_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run40_eq : (box17503_8_gram1424_run32.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1)) = box17503_8_gram1424_run40 := by decide +kernel

private def box17503_8_gram1424_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run40.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a9))).map Grid.toRows)
private def box17503_8_gram1424_run48 : Option (Grid 11) := box17503_8_gram1424_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run48_eq : (box17503_8_gram1424_run40.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a9)) = box17503_8_gram1424_run48 := by decide +kernel

private def box17503_8_gram1424_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run48.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a94182319031))).map Grid.toRows)
private def box17503_8_gram1424_run56 : Option (Grid 11) := box17503_8_gram1424_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run56_eq : (box17503_8_gram1424_run48.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a14381a251a94182319031)) = box17503_8_gram1424_run56 := by decide +kernel

private def box17503_8_gram1424_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1424_run56.bind (run row17503Orientation.signs 4 0x8064409386926092))).map Grid.toRows)
private def box17503_8_gram1424_run64 : Option (Grid 11) := box17503_8_gram1424_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1424_run64_eq : (box17503_8_gram1424_run56.bind (run row17503Orientation.signs 4 0x8064409386926092)) = box17503_8_gram1424_run64 := by decide +kernel

private theorem box17503_8_gram1424_run : box17503_8_gram1423_left.bind (run row17503Orientation.signs 68 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8a94384a150a140a1a3814381a0818031) = box17503_8_gram1424_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8a94384a150a140a1a3814381a0818031 box17503_8_gram1424_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8 box17503_8_gram1424_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a943 box17503_8_gram1424_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a94390529031 box17503_8_gram1424_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4 box17503_8_gram1424_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1 box17503_8_gram1424_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a9 box17503_8_gram1424_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x80644093869260929052605292a14381a251a94182319031 box17503_8_gram1424_run56_eq (box17503_8_gram1424_run64_eq))))))))

def box17503_8_gram1424 : Tree 11 := .close 68 0x80644093869260929052605292a14381a251a9418231903150218490918091302130321064a982a993a832a86598509882a5a285905292a1a2512130321032a882a58295a28591a4a251215095a8509851a4a9439052903195a893a892a882a58295928591a4a94354a14381a251215095a893a851a850a8a94384a150a140a1a3814381a0818031
private theorem box17503_8_gram1424_checked : box17503_8_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1423_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1424_run (by decide +kernel)

private def box17503_8_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1423_right.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram1425_run0 : Option (Grid 11) := box17503_8_gram1425_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1425_run0_eq : (box17503_8_gram1423_right.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a08184318031)) = box17503_8_gram1425_run0 := by decide +kernel

private def box17503_8_gram1425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1425_run0.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a8))).map Grid.toRows)
private def box17503_8_gram1425_run8 : Option (Grid 11) := box17503_8_gram1425_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1425_run8_eq : (box17503_8_gram1425_run0.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a8)) = box17503_8_gram1425_run8 := by decide +kernel

private def box17503_8_gram1425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1425_run8.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a943))).map Grid.toRows)
private def box17503_8_gram1425_run16 : Option (Grid 11) := box17503_8_gram1425_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1425_run16_eq : (box17503_8_gram1425_run8.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a943)) = box17503_8_gram1425_run16 := by decide +kernel

private def box17503_8_gram1425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1425_run16.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a2519251425121303210))).map Grid.toRows)
private def box17503_8_gram1425_run24 : Option (Grid 11) := box17503_8_gram1425_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1425_run24_eq : (box17503_8_gram1425_run16.bind (run row17503Orientation.signs 8 0x312021a93294a293a9434351a2519251425121303210)) = box17503_8_gram1425_run24 := by decide +kernel

private def box17503_8_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1425_run24.bind (run row17503Orientation.signs 3 0x312021a93294))).map Grid.toRows)
private def box17503_8_gram1425_run32 : Option (Grid 11) := box17503_8_gram1425_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1425_run32_eq : (box17503_8_gram1425_run24.bind (run row17503Orientation.signs 3 0x312021a93294)) = box17503_8_gram1425_run32 := by decide +kernel

private theorem box17503_8_gram1425_run : box17503_8_gram1423_right.bind (run row17503Orientation.signs 35 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a08184318031) = box17503_8_gram1425_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a08184318031 box17503_8_gram1425_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a8 box17503_8_gram1425_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a943 box17503_8_gram1425_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a93294a293a9434351a2519251425121303210 box17503_8_gram1425_run24_eq (box17503_8_gram1425_run32_eq))))

def box17503_8_gram1425 : Tree 11 := .close 35 0x312021a93294a293a9434351a251925142512130321093a892a832a882a5829591a492a3a94354a14351a251215095a893a853a851a850a8a94350a1a3814381a08184318031
private theorem box17503_8_gram1425_checked : box17503_8_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1423_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1425_run (by decide +kernel)

def box17503_8_gram1423 : Tree 11 := .split 14 0x93a884a582a5a251a94151a4954354a1438193a851a851a484a154a1 1 8 (185849149819938) box17503_8_gram1424 box17503_8_gram1425
private theorem box17503_8_gram1423_checked : box17503_8_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1422_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1423_run box17503_8_gram1423_left_eq box17503_8_gram1423_right_eq box17503_8_gram1424_checked box17503_8_gram1425_checked

private def box17503_8_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1422_right.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a850a891a451a454a150a1a081a941a031))).map Grid.toRows)
private def box17503_8_gram1426_run0 : Option (Grid 11) := box17503_8_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1426_run0_eq : (box17503_8_gram1422_right.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a850a891a451a454a150a1a081a941a031)) = box17503_8_gram1426_run0 := by decide +kernel

private def box17503_8_gram1426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1426_run0.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a8))).map Grid.toRows)
private def box17503_8_gram1426_run8 : Option (Grid 11) := box17503_8_gram1426_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1426_run8_eq : (box17503_8_gram1426_run0.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a8)) = box17503_8_gram1426_run8 := by decide +kernel

private def box17503_8_gram1426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1426_run8.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a8))).map Grid.toRows)
private def box17503_8_gram1426_run16 : Option (Grid 11) := box17503_8_gram1426_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1426_run16_eq : (box17503_8_gram1426_run8.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a8)) = box17503_8_gram1426_run16 := by decide +kernel

private def box17503_8_gram1426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1426_run16.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a4))).map Grid.toRows)
private def box17503_8_gram1426_run24 : Option (Grid 11) := box17503_8_gram1426_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1426_run24_eq : (box17503_8_gram1426_run16.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a4)) = box17503_8_gram1426_run24 := by decide +kernel

private def box17503_8_gram1426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1426_run24.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a941))).map Grid.toRows)
private def box17503_8_gram1426_run32 : Option (Grid 11) := box17503_8_gram1426_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1426_run32_eq : (box17503_8_gram1426_run24.bind (run row17503Orientation.signs 8 0x312021a9a28591a4329492a14351a2514251a941)) = box17503_8_gram1426_run32 := by decide +kernel

private def box17503_8_gram1426_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1426_run32.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_8_gram1426_run40 : Option (Grid 11) := box17503_8_gram1426_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1426_run40_eq : (box17503_8_gram1426_run32.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_8_gram1426_run40 := by decide +kernel

private theorem box17503_8_gram1426_run : box17503_8_gram1422_right.bind (run row17503Orientation.signs 42 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a850a891a451a454a150a1a081a941a031) = box17503_8_gram1426_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a850a891a451a454a150a1a081a941a031 box17503_8_gram1426_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a8 box17503_8_gram1426_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a8 box17503_8_gram1426_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a4 box17503_8_gram1426_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a9a28591a4329492a14351a2514251a941 box17503_8_gram1426_run32_eq (box17503_8_gram1426_run40_eq)))))

def box17503_8_gram1426 : Tree 11 := .close 42 0x312021a9a28591a4329492a14351a2514251a9412130321093a832a8429682a5829591a451a492a354a1a251a941215064a995a893a853a891a4a9419541a31091a851a850a891a451a454a150a1a081a941a031
private theorem box17503_8_gram1426_checked : box17503_8_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1422_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1426_run (by decide +kernel)

def box17503_8_gram1422 : Tree 11 := .split 1 0x53a8 1 10 (160217974637284) box17503_8_gram1423 box17503_8_gram1426
private theorem box17503_8_gram1422_checked : box17503_8_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1418_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1422_run box17503_8_gram1422_left_eq box17503_8_gram1422_right_eq box17503_8_gram1423_checked box17503_8_gram1426_checked

def box17503_8_gram1418 : Tree 11 := .split 13 0x51a454a1a941519891a451a49381a941a31091a8a08184318031 8 10 (-59235188271883) box17503_8_gram1419 box17503_8_gram1422
private theorem box17503_8_gram1418_checked : box17503_8_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1402_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1418_run box17503_8_gram1418_left_eq box17503_8_gram1418_right_eq box17503_8_gram1419_checked box17503_8_gram1422_checked

def box17503_8_gram1402 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram1403 box17503_8_gram1418
theorem box17503_8_gram1402_checked : box17503_8_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1384_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1402_run box17503_8_gram1402_left_eq box17503_8_gram1402_right_eq box17503_8_gram1403_checked box17503_8_gram1418_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
