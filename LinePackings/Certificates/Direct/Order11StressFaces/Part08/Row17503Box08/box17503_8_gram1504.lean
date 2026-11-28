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
private theorem box17503_8_gram1504_run : box17503_8_gram1503_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1503_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1503_left

private def box17503_8_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1503_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1504_left : Option (Grid 11) := box17503_8_gram1504_leftRows.map Grid.ofRows
private theorem box17503_8_gram1504_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1503_left 0 0 1 8 (173611780115567) false = box17503_8_gram1504_left := by decide +kernel

private def box17503_8_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1503_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1504_right : Option (Grid 11) := box17503_8_gram1504_rightRows.map Grid.ofRows
private theorem box17503_8_gram1504_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1503_left 0 0 1 8 (173611780115567) true = box17503_8_gram1504_right := by decide +kernel

private def box17503_8_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1504_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8))).map Grid.toRows)
private def box17503_8_gram1505_run0 : Option (Grid 11) := box17503_8_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1505_run0_eq : (box17503_8_gram1504_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8)) = box17503_8_gram1505_run0 := by decide +kernel

private theorem box17503_8_gram1505_run : box17503_8_gram1504_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8) = box17503_8_gram1505_run0 :=
  box17503_8_gram1505_run0_eq

private def box17503_8_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1505_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1505_left : Option (Grid 11) := box17503_8_gram1505_leftRows.map Grid.ofRows
private theorem box17503_8_gram1505_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1505_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1505_left := by decide +kernel

private def box17503_8_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1505_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1505_right : Option (Grid 11) := box17503_8_gram1505_rightRows.map Grid.ofRows
private theorem box17503_8_gram1505_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1505_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1505_right := by decide +kernel

private def box17503_8_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1505_left.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_8_gram1506_run0 : Option (Grid 11) := box17503_8_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1506_run0_eq : (box17503_8_gram1505_left.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_8_gram1506_run0 := by decide +kernel

private theorem box17503_8_gram1506_run : box17503_8_gram1505_left.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_8_gram1506_run0 :=
  box17503_8_gram1506_run0_eq

private def box17503_8_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1506_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1506_left : Option (Grid 11) := box17503_8_gram1506_leftRows.map Grid.ofRows
private theorem box17503_8_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1506_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1506_left := by decide +kernel

private def box17503_8_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1506_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1506_right : Option (Grid 11) := box17503_8_gram1506_rightRows.map Grid.ofRows
private theorem box17503_8_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1506_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1506_right := by decide +kernel

private def box17503_8_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1506_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_8_gram1507_run0 : Option (Grid 11) := box17503_8_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1507_run0_eq : (box17503_8_gram1506_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_8_gram1507_run0 := by decide +kernel

private theorem box17503_8_gram1507_run : box17503_8_gram1506_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_8_gram1507_run0 :=
  box17503_8_gram1507_run0_eq

private def box17503_8_gram1507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1507_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1507_left : Option (Grid 11) := box17503_8_gram1507_leftRows.map Grid.ofRows
private theorem box17503_8_gram1507_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1507_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1507_left := by decide +kernel

private def box17503_8_gram1507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1507_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1507_right : Option (Grid 11) := box17503_8_gram1507_rightRows.map Grid.ofRows
private theorem box17503_8_gram1507_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1507_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1507_right := by decide +kernel

private def box17503_8_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1507_left.bind (run row17503Orientation.signs 8 0x809490529285954382a093a8a28554a1a9814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1508_run0 : Option (Grid 11) := box17503_8_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1508_run0_eq : (box17503_8_gram1507_left.bind (run row17503Orientation.signs 8 0x809490529285954382a093a8a28554a1a9814381408182a053a851a850a8918484a1a381a0818031)) = box17503_8_gram1508_run0 := by decide +kernel

private def box17503_8_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1508_run0.bind (run row17503Orientation.signs 8 0x809490529285954382a093a8a28554a1a9814381408182a0))).map Grid.toRows)
private def box17503_8_gram1508_run8 : Option (Grid 11) := box17503_8_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1508_run8_eq : (box17503_8_gram1508_run0.bind (run row17503Orientation.signs 8 0x809490529285954382a093a8a28554a1a9814381408182a0)) = box17503_8_gram1508_run8 := by decide +kernel

private def box17503_8_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1508_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_8_gram1508_run16 : Option (Grid 11) := box17503_8_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1508_run16_eq : (box17503_8_gram1508_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_8_gram1508_run16 := by decide +kernel

private theorem box17503_8_gram1508_run : box17503_8_gram1507_left.bind (run row17503Orientation.signs 20 0x809490529285954382a093a8a28554a1a9814381408182a053a851a850a8918484a1a381a0818031) = box17503_8_gram1508_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490529285954382a093a8a28554a1a9814381408182a053a851a850a8918484a1a381a0818031 box17503_8_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529285954382a093a8a28554a1a9814381408182a0 box17503_8_gram1508_run8_eq (box17503_8_gram1508_run16_eq))

def box17503_8_gram1508 : Tree 11 := .close 20 0x809490529285954382a093a8a28554a1a9814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1508_checked : box17503_8_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1507_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1508_run (by decide +kernel)

private def box17503_8_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1507_right.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1509_run0 : Option (Grid 11) := box17503_8_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1509_run0_eq : (box17503_8_gram1507_right.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031)) = box17503_8_gram1509_run0 := by decide +kernel

private def box17503_8_gram1509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1509_run0.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1509_run8 : Option (Grid 11) := box17503_8_gram1509_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1509_run8_eq : (box17503_8_gram1509_run0.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a8)) = box17503_8_gram1509_run8 := by decide +kernel

private def box17503_8_gram1509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1509_run8.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285))).map Grid.toRows)
private def box17503_8_gram1509_run16 : Option (Grid 11) := box17503_8_gram1509_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1509_run16_eq : (box17503_8_gram1509_run8.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285)) = box17503_8_gram1509_run16 := by decide +kernel

private def box17503_8_gram1509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1509_run16.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a8))).map Grid.toRows)
private def box17503_8_gram1509_run24 : Option (Grid 11) := box17503_8_gram1509_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1509_run24_eq : (box17503_8_gram1509_run16.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a8)) = box17503_8_gram1509_run24 := by decide +kernel

private def box17503_8_gram1509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1509_run24.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310))).map Grid.toRows)
private def box17503_8_gram1509_run32 : Option (Grid 11) := box17503_8_gram1509_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1509_run32_eq : (box17503_8_gram1509_run24.bind (run row17503Orientation.signs 8 0x904390a240a1a941a041918091304310)) = box17503_8_gram1509_run32 := by decide +kernel

private theorem box17503_8_gram1509_run : box17503_8_gram1507_right.bind (run row17503Orientation.signs 40 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031) = box17503_8_gram1509_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031 box17503_8_gram1509_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a8 box17503_8_gram1509_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285 box17503_8_gram1509_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a8 box17503_8_gram1509_run24_eq (box17503_8_gram1509_run32_eq))))

def box17503_8_gram1509 : Tree 11 := .close 40 0x904390a240a1a941a041918091304310a2984098a2859285905282a095a893a890a8a2859285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a140a1a381a0818031
private theorem box17503_8_gram1509_checked : box17503_8_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1507_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1509_run (by decide +kernel)

def box17503_8_gram1507 : Tree 11 := .split 2 0xa25151a8 1 8 (161374410411196) box17503_8_gram1508 box17503_8_gram1509
private theorem box17503_8_gram1507_checked : box17503_8_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1506_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1507_run box17503_8_gram1507_left_eq box17503_8_gram1507_right_eq box17503_8_gram1508_checked box17503_8_gram1509_checked

private def box17503_8_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1506_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_8_gram1510_run0 : Option (Grid 11) := box17503_8_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1510_run0_eq : (box17503_8_gram1506_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_8_gram1510_run0 := by decide +kernel

private theorem box17503_8_gram1510_run : box17503_8_gram1506_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_8_gram1510_run0 :=
  box17503_8_gram1510_run0_eq

private def box17503_8_gram1510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1510_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1510_left : Option (Grid 11) := box17503_8_gram1510_leftRows.map Grid.ofRows
private theorem box17503_8_gram1510_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1510_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1510_left := by decide +kernel

private def box17503_8_gram1510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1510_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1510_right : Option (Grid 11) := box17503_8_gram1510_rightRows.map Grid.ofRows
private theorem box17503_8_gram1510_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1510_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1510_right := by decide +kernel

private def box17503_8_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1510_left.bind (run row17503Orientation.signs 8 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1511_run0 : Option (Grid 11) := box17503_8_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1511_run0_eq : (box17503_8_gram1510_left.bind (run row17503Orientation.signs 8 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a851a850a89184918384a1a381a0818031)) = box17503_8_gram1511_run0 := by decide +kernel

private def box17503_8_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1511_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a8))).map Grid.toRows)
private def box17503_8_gram1511_run8 : Option (Grid 11) := box17503_8_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1511_run8_eq : (box17503_8_gram1511_run0.bind (run row17503Orientation.signs 8 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a8)) = box17503_8_gram1511_run8 := by decide +kernel

private def box17503_8_gram1511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1511_run8.bind (run row17503Orientation.signs 8 0x4098905292a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_8_gram1511_run16 : Option (Grid 11) := box17503_8_gram1511_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1511_run16_eq : (box17503_8_gram1511_run8.bind (run row17503Orientation.signs 8 0x4098905292a8a2859285a943954382a0)) = box17503_8_gram1511_run16 := by decide +kernel

private theorem box17503_8_gram1511_run : box17503_8_gram1510_left.bind (run row17503Orientation.signs 24 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a851a850a89184918384a1a381a0818031) = box17503_8_gram1511_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a851a850a89184918384a1a381a0818031 box17503_8_gram1511_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a8 box17503_8_gram1511_run8_eq (box17503_8_gram1511_run16_eq))

def box17503_8_gram1511 : Tree 11 := .close 24 0x4098905292a8a2859285a943954382a0a28554a1938143814081a94182a053a851a850a89184918384a1a381a0818031
private theorem box17503_8_gram1511_checked : box17503_8_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1510_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1511_run (by decide +kernel)

private def box17503_8_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1510_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a140a1a381a08150818031))).map Grid.toRows)
private def box17503_8_gram1512_run0 : Option (Grid 11) := box17503_8_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1512_run0_eq : (box17503_8_gram1510_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a140a1a381a08150818031)) = box17503_8_gram1512_run0 := by decide +kernel

private def box17503_8_gram1512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1512_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a8))).map Grid.toRows)
private def box17503_8_gram1512_run8 : Option (Grid 11) := box17503_8_gram1512_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1512_run8_eq : (box17503_8_gram1512_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a8)) = box17503_8_gram1512_run8 := by decide +kernel

private def box17503_8_gram1512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1512_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8))).map Grid.toRows)
private def box17503_8_gram1512_run16 : Option (Grid 11) := box17503_8_gram1512_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1512_run16_eq : (box17503_8_gram1512_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8)) = box17503_8_gram1512_run16 := by decide +kernel

private def box17503_8_gram1512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1512_run16.bind (run row17503Orientation.signs 4 0x84104098905292a8))).map Grid.toRows)
private def box17503_8_gram1512_run24 : Option (Grid 11) := box17503_8_gram1512_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1512_run24_eq : (box17503_8_gram1512_run16.bind (run row17503Orientation.signs 4 0x84104098905292a8)) = box17503_8_gram1512_run24 := by decide +kernel

private theorem box17503_8_gram1512_run : box17503_8_gram1510_right.bind (run row17503Orientation.signs 28 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a140a1a381a08150818031) = box17503_8_gram1512_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a140a1a381a08150818031 box17503_8_gram1512_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a8 box17503_8_gram1512_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905292a8a285928582a0a285a943954382a093a8 box17503_8_gram1512_run16_eq (box17503_8_gram1512_run24_eq)))

def box17503_8_gram1512 : Tree 11 := .close 28 0x84104098905292a8a285928582a0a285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a140a1a381a08150818031
private theorem box17503_8_gram1512_checked : box17503_8_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1510_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1512_run (by decide +kernel)

def box17503_8_gram1510 : Tree 11 := .split 2 0xa25151a8 1 8 (161374410411196) box17503_8_gram1511 box17503_8_gram1512
private theorem box17503_8_gram1510_checked : box17503_8_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1506_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1510_run box17503_8_gram1510_left_eq box17503_8_gram1510_right_eq box17503_8_gram1511_checked box17503_8_gram1512_checked

def box17503_8_gram1506 : Tree 11 := .split 3 0x9031938191a4 8 10 (-33989491680532) box17503_8_gram1507 box17503_8_gram1510
private theorem box17503_8_gram1506_checked : box17503_8_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1505_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1506_run box17503_8_gram1506_left_eq box17503_8_gram1506_right_eq box17503_8_gram1507_checked box17503_8_gram1510_checked

private def box17503_8_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1505_right.bind (run row17503Orientation.signs 5 0x84a184a591a454a19381))).map Grid.toRows)
private def box17503_8_gram1513_run0 : Option (Grid 11) := box17503_8_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1513_run0_eq : (box17503_8_gram1505_right.bind (run row17503Orientation.signs 5 0x84a184a591a454a19381)) = box17503_8_gram1513_run0 := by decide +kernel

private theorem box17503_8_gram1513_run : box17503_8_gram1505_right.bind (run row17503Orientation.signs 5 0x84a184a591a454a19381) = box17503_8_gram1513_run0 :=
  box17503_8_gram1513_run0_eq

private def box17503_8_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1513_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1513_left : Option (Grid 11) := box17503_8_gram1513_leftRows.map Grid.ofRows
private theorem box17503_8_gram1513_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1513_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1513_left := by decide +kernel

private def box17503_8_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1513_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1513_right : Option (Grid 11) := box17503_8_gram1513_rightRows.map Grid.ofRows
private theorem box17503_8_gram1513_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1513_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1513_right := by decide +kernel

private def box17503_8_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1513_left.bind (run row17503Orientation.signs 8 0xa25191a451a454a1a941903151a491a851a8))).map Grid.toRows)
private def box17503_8_gram1514_run0 : Option (Grid 11) := box17503_8_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1514_run0_eq : (box17503_8_gram1513_left.bind (run row17503Orientation.signs 8 0xa25191a451a454a1a941903151a491a851a8)) = box17503_8_gram1514_run0 := by decide +kernel

private def box17503_8_gram1514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1514_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_8_gram1514_run8 : Option (Grid 11) := box17503_8_gram1514_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1514_run8_eq : (box17503_8_gram1514_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_8_gram1514_run8 := by decide +kernel

private theorem box17503_8_gram1514_run : box17503_8_gram1513_left.bind (run row17503Orientation.signs 9 0xa25191a451a454a1a941903151a491a851a8) = box17503_8_gram1514_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25191a451a454a1a941903151a491a851a8 box17503_8_gram1514_run0_eq (box17503_8_gram1514_run8_eq)

private def box17503_8_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1514_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1514_left : Option (Grid 11) := box17503_8_gram1514_leftRows.map Grid.ofRows
private theorem box17503_8_gram1514_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1514_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1514_left := by decide +kernel

private def box17503_8_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1514_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1514_right : Option (Grid 11) := box17503_8_gram1514_rightRows.map Grid.ofRows
private theorem box17503_8_gram1514_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1514_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1514_right := by decide +kernel

private def box17503_8_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1514_left.bind (run row17503Orientation.signs 8 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a850a8918484a150a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1515_run0 : Option (Grid 11) := box17503_8_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1515_run0_eq : (box17503_8_gram1514_left.bind (run row17503Orientation.signs 8 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a850a8918484a150a140a1a381a0818031)) = box17503_8_gram1515_run0 := by decide +kernel

private def box17503_8_gram1515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1515_run0.bind (run row17503Orientation.signs 8 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a8))).map Grid.toRows)
private def box17503_8_gram1515_run8 : Option (Grid 11) := box17503_8_gram1515_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1515_run8_eq : (box17503_8_gram1515_run0.bind (run row17503Orientation.signs 8 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a8)) = box17503_8_gram1515_run8 := by decide +kernel

private def box17503_8_gram1515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1515_run8.bind (run row17503Orientation.signs 8 0x4098905292a890a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_8_gram1515_run16 : Option (Grid 11) := box17503_8_gram1515_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1515_run16_eq : (box17503_8_gram1515_run8.bind (run row17503Orientation.signs 8 0x4098905292a890a8a2859285a943954382a0)) = box17503_8_gram1515_run16 := by decide +kernel

private def box17503_8_gram1515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1515_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_8_gram1515_run24 : Option (Grid 11) := box17503_8_gram1515_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1515_run24_eq : (box17503_8_gram1515_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_8_gram1515_run24 := by decide +kernel

private theorem box17503_8_gram1515_run : box17503_8_gram1514_left.bind (run row17503Orientation.signs 25 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a850a8918484a150a140a1a381a0818031) = box17503_8_gram1515_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a850a8918484a150a140a1a381a0818031 box17503_8_gram1515_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a8 box17503_8_gram1515_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905292a890a8a2859285a943954382a0 box17503_8_gram1515_run16_eq (box17503_8_gram1515_run24_eq)))

def box17503_8_gram1515 : Tree 11 := .close 25 0x4098905292a890a8a2859285a943954382a093a8a285a943a9819381438182a053a850a8918484a150a140a1a381a0818031
private theorem box17503_8_gram1515_checked : box17503_8_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1514_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1515_run (by decide +kernel)

private def box17503_8_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1514_right.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1516_run0 : Option (Grid 11) := box17503_8_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1516_run0_eq : (box17503_8_gram1514_right.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a981a38193814381a0818031)) = box17503_8_gram1516_run0 := by decide +kernel

private def box17503_8_gram1516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1516_run0.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a1))).map Grid.toRows)
private def box17503_8_gram1516_run8 : Option (Grid 11) := box17503_8_gram1516_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1516_run8_eq : (box17503_8_gram1516_run0.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a1)) = box17503_8_gram1516_run8 := by decide +kernel

private def box17503_8_gram1516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1516_run8.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a251))).map Grid.toRows)
private def box17503_8_gram1516_run16 : Option (Grid 11) := box17503_8_gram1516_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1516_run16_eq : (box17503_8_gram1516_run8.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a251)) = box17503_8_gram1516_run16 := by decide +kernel

private def box17503_8_gram1516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1516_run16.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a0))).map Grid.toRows)
private def box17503_8_gram1516_run24 : Option (Grid 11) := box17503_8_gram1516_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1516_run24_eq : (box17503_8_gram1516_run16.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a0)) = box17503_8_gram1516_run24 := by decide +kernel

private def box17503_8_gram1516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1516_run24.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0))).map Grid.toRows)
private def box17503_8_gram1516_run32 : Option (Grid 11) := box17503_8_gram1516_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1516_run32_eq : (box17503_8_gram1516_run24.bind (run row17503Orientation.signs 8 0xa290a28090a8a298a0988295a285a9439052438182a0)) = box17503_8_gram1516_run32 := by decide +kernel

private def box17503_8_gram1516_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1516_run32.bind (run row17503Orientation.signs 3 0xa290a28090a8))).map Grid.toRows)
private def box17503_8_gram1516_run40 : Option (Grid 11) := box17503_8_gram1516_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1516_run40_eq : (box17503_8_gram1516_run32.bind (run row17503Orientation.signs 3 0xa290a28090a8)) = box17503_8_gram1516_run40 := by decide +kernel

private theorem box17503_8_gram1516_run : box17503_8_gram1514_right.bind (run row17503Orientation.signs 43 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a981a38193814381a0818031) = box17503_8_gram1516_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a981a38193814381a0818031 box17503_8_gram1516_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a1 box17503_8_gram1516_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a251 box17503_8_gram1516_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a0 box17503_8_gram1516_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa290a28090a8a298a0988295a285a9439052438182a0 box17503_8_gram1516_run32_eq (box17503_8_gram1516_run40_eq)))))

def box17503_8_gram1516 : Tree 11 := .close 43 0xa290a28090a8a298a0988295a285a9439052438182a0849095a890a8a2859285a943905282a095a893a89285a943954354a14381a25182a0215093a853a851a850a8a94384a150a140a1a981a38193814381a0818031
private theorem box17503_8_gram1516_checked : box17503_8_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1514_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1516_run (by decide +kernel)

def box17503_8_gram1514 : Tree 11 := .split 9 0xa25191a451a454a1a941903151a491a851a8 1 8 (161374410411196) box17503_8_gram1515 box17503_8_gram1516
private theorem box17503_8_gram1514_checked : box17503_8_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1513_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1514_run box17503_8_gram1514_left_eq box17503_8_gram1514_right_eq box17503_8_gram1515_checked box17503_8_gram1516_checked

private def box17503_8_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1513_right.bind (run row17503Orientation.signs 7 0xa25151a454a151a454a151a89031))).map Grid.toRows)
private def box17503_8_gram1517_run0 : Option (Grid 11) := box17503_8_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1517_run0_eq : (box17503_8_gram1513_right.bind (run row17503Orientation.signs 7 0xa25151a454a151a454a151a89031)) = box17503_8_gram1517_run0 := by decide +kernel

private theorem box17503_8_gram1517_run : box17503_8_gram1513_right.bind (run row17503Orientation.signs 7 0xa25151a454a151a454a151a89031) = box17503_8_gram1517_run0 :=
  box17503_8_gram1517_run0_eq

private def box17503_8_gram1517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1517_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1517_left : Option (Grid 11) := box17503_8_gram1517_leftRows.map Grid.ofRows
private theorem box17503_8_gram1517_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1517_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1517_left := by decide +kernel

private def box17503_8_gram1517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1517_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1517_right : Option (Grid 11) := box17503_8_gram1517_rightRows.map Grid.ofRows
private theorem box17503_8_gram1517_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1517_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1517_right := by decide +kernel

private def box17503_8_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1517_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a08150818031))).map Grid.toRows)
private def box17503_8_gram1518_run0 : Option (Grid 11) := box17503_8_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1518_run0_eq : (box17503_8_gram1517_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a08150818031)) = box17503_8_gram1518_run0 := by decide +kernel

private def box17503_8_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1518_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1518_run8 : Option (Grid 11) := box17503_8_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1518_run8_eq : (box17503_8_gram1518_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a8)) = box17503_8_gram1518_run8 := by decide +kernel

private def box17503_8_gram1518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1518_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954382a093a8a285a943))).map Grid.toRows)
private def box17503_8_gram1518_run16 : Option (Grid 11) := box17503_8_gram1518_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1518_run16_eq : (box17503_8_gram1518_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a2859285a943954382a093a8a285a943)) = box17503_8_gram1518_run16 := by decide +kernel

private def box17503_8_gram1518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1518_run16.bind (run row17503Orientation.signs 6 0x80944093905293a892a890a8))).map Grid.toRows)
private def box17503_8_gram1518_run24 : Option (Grid 11) := box17503_8_gram1518_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1518_run24_eq : (box17503_8_gram1518_run16.bind (run row17503Orientation.signs 6 0x80944093905293a892a890a8)) = box17503_8_gram1518_run24 := by decide +kernel

private theorem box17503_8_gram1518_run : box17503_8_gram1517_left.bind (run row17503Orientation.signs 30 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a08150818031) = box17503_8_gram1518_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a08150818031 box17503_8_gram1518_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a8 box17503_8_gram1518_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905293a892a890a8a2859285a943954382a093a8a285a943 box17503_8_gram1518_run16_eq (box17503_8_gram1518_run24_eq)))

def box17503_8_gram1518 : Tree 11 := .close 30 0x80944093905293a892a890a8a2859285a943954382a093a8a285a94354a1938143814081a94182a053a851a850a89184918384a1a381a08150818031
private theorem box17503_8_gram1518_checked : box17503_8_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1517_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1518_run (by decide +kernel)

private def box17503_8_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1517_right.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a850a8918384a140a1a381a08150818031))).map Grid.toRows)
private def box17503_8_gram1519_run0 : Option (Grid 11) := box17503_8_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1519_run0_eq : (box17503_8_gram1517_right.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a850a8918384a140a1a381a08150818031)) = box17503_8_gram1519_run0 := by decide +kernel

private def box17503_8_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1519_run0.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1519_run8 : Option (Grid 11) := box17503_8_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1519_run8_eq : (box17503_8_gram1519_run0.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a8)) = box17503_8_gram1519_run8 := by decide +kernel

private def box17503_8_gram1519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1519_run8.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a0))).map Grid.toRows)
private def box17503_8_gram1519_run16 : Option (Grid 11) := box17503_8_gram1519_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1519_run16_eq : (box17503_8_gram1519_run8.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a0)) = box17503_8_gram1519_run16 := by decide +kernel

private def box17503_8_gram1519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1519_run16.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a285))).map Grid.toRows)
private def box17503_8_gram1519_run24 : Option (Grid 11) := box17503_8_gram1519_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1519_run24_eq : (box17503_8_gram1519_run16.bind (run row17503Orientation.signs 8 0xa841849090529285954354a182a0a285)) = box17503_8_gram1519_run24 := by decide +kernel

private theorem box17503_8_gram1519_run : box17503_8_gram1517_right.bind (run row17503Orientation.signs 32 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a850a8918384a140a1a381a08150818031) = box17503_8_gram1519_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a850a8918384a140a1a381a08150818031 box17503_8_gram1519_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a8 box17503_8_gram1519_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a0 box17503_8_gram1519_run16_eq (box17503_8_gram1519_run24_eq)))

def box17503_8_gram1519 : Tree 11 := .close 32 0xa841849090529285954354a182a0a28551a482a093a890a8a285a94354a182a093a8a28593814381a94182a053a851a850a8918384a140a1a381a08150818031
private theorem box17503_8_gram1519_checked : box17503_8_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1517_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1519_run (by decide +kernel)

def box17503_8_gram1517 : Tree 11 := .split 7 0xa25151a454a151a454a151a89031 1 8 (161374410411196) box17503_8_gram1518 box17503_8_gram1519
private theorem box17503_8_gram1517_checked : box17503_8_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1513_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1517_run box17503_8_gram1517_left_eq box17503_8_gram1517_right_eq box17503_8_gram1518_checked box17503_8_gram1519_checked

def box17503_8_gram1513 : Tree 11 := .split 5 0x84a184a591a454a19381 8 10 (-33989491680532) box17503_8_gram1514 box17503_8_gram1517
private theorem box17503_8_gram1513_checked : box17503_8_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1505_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1513_run box17503_8_gram1513_left_eq box17503_8_gram1513_right_eq box17503_8_gram1514_checked box17503_8_gram1517_checked

def box17503_8_gram1505 : Tree 11 := .split 4 0x51a454a151a451a8 1 10 (160217974637284) box17503_8_gram1506 box17503_8_gram1513
private theorem box17503_8_gram1505_checked : box17503_8_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1504_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1505_run box17503_8_gram1505_left_eq box17503_8_gram1505_right_eq box17503_8_gram1506_checked box17503_8_gram1513_checked

private def box17503_8_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1504_right.bind (run row17503Orientation.signs 3 0x938191a891a4))).map Grid.toRows)
private def box17503_8_gram1520_run0 : Option (Grid 11) := box17503_8_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1520_run0_eq : (box17503_8_gram1504_right.bind (run row17503Orientation.signs 3 0x938191a891a4)) = box17503_8_gram1520_run0 := by decide +kernel

private theorem box17503_8_gram1520_run : box17503_8_gram1504_right.bind (run row17503Orientation.signs 3 0x938191a891a4) = box17503_8_gram1520_run0 :=
  box17503_8_gram1520_run0_eq

private def box17503_8_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1520_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1520_left : Option (Grid 11) := box17503_8_gram1520_leftRows.map Grid.ofRows
private theorem box17503_8_gram1520_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1520_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1520_left := by decide +kernel

private def box17503_8_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1520_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1520_right : Option (Grid 11) := box17503_8_gram1520_rightRows.map Grid.ofRows
private theorem box17503_8_gram1520_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1520_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1520_right := by decide +kernel

private def box17503_8_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1520_left.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a851a4a371))).map Grid.toRows)
private def box17503_8_gram1521_run0 : Option (Grid 11) := box17503_8_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1521_run0_eq : (box17503_8_gram1520_left.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a851a4a371)) = box17503_8_gram1521_run0 := by decide +kernel

private theorem box17503_8_gram1521_run : box17503_8_gram1520_left.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a851a4a371) = box17503_8_gram1521_run0 :=
  box17503_8_gram1521_run0_eq

private def box17503_8_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1521_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1521_left : Option (Grid 11) := box17503_8_gram1521_leftRows.map Grid.ofRows
private theorem box17503_8_gram1521_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1521_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1521_left := by decide +kernel

private def box17503_8_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1521_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1521_right : Option (Grid 11) := box17503_8_gram1521_rightRows.map Grid.ofRows
private theorem box17503_8_gram1521_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1521_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1521_right := by decide +kernel

private def box17503_8_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1521_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918354a193a8a94153a851a891a484a1))).map Grid.toRows)
private def box17503_8_gram1522_run0 : Option (Grid 11) := box17503_8_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1522_run0_eq : (box17503_8_gram1521_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918354a193a8a94153a851a891a484a1)) = box17503_8_gram1522_run0 := by decide +kernel

private def box17503_8_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1522_run0.bind (run row17503Orientation.signs 3 0x93a8a94191a4))).map Grid.toRows)
private def box17503_8_gram1522_run8 : Option (Grid 11) := box17503_8_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1522_run8_eq : (box17503_8_gram1522_run0.bind (run row17503Orientation.signs 3 0x93a8a94191a4)) = box17503_8_gram1522_run8 := by decide +kernel

private theorem box17503_8_gram1522_run : box17503_8_gram1521_left.bind (run row17503Orientation.signs 11 0x93a8a94191a4918354a193a8a94153a851a891a484a1) = box17503_8_gram1522_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a94191a4918354a193a8a94153a851a891a484a1 box17503_8_gram1522_run0_eq (box17503_8_gram1522_run8_eq)

private def box17503_8_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1522_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1522_left : Option (Grid 11) := box17503_8_gram1522_leftRows.map Grid.ofRows
private theorem box17503_8_gram1522_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1522_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1522_left := by decide +kernel

private def box17503_8_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1522_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1522_right : Option (Grid 11) := box17503_8_gram1522_rightRows.map Grid.ofRows
private theorem box17503_8_gram1522_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1522_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1522_right := by decide +kernel

private def box17503_8_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1522_left.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a943954384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_8_gram1523_run0 : Option (Grid 11) := box17503_8_gram1523_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run0_eq : (box17503_8_gram1522_left.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a943954384a150a140a1a3814381a08190318031)) = box17503_8_gram1523_run0 := by decide +kernel

private def box17503_8_gram1523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a9439543))).map Grid.toRows)
private def box17503_8_gram1523_run8 : Option (Grid 11) := box17503_8_gram1523_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run8_eq : (box17503_8_gram1523_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a9439543)) = box17503_8_gram1523_run8 := by decide +kernel

private def box17503_8_gram1523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8))).map Grid.toRows)
private def box17503_8_gram1523_run16 : Option (Grid 11) := box17503_8_gram1523_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run16_eq : (box17503_8_gram1523_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8)) = box17503_8_gram1523_run16 := by decide +kernel

private def box17503_8_gram1523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a28592859052))).map Grid.toRows)
private def box17503_8_gram1523_run24 : Option (Grid 11) := box17503_8_gram1523_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run24_eq : (box17503_8_gram1523_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a28592859052)) = box17503_8_gram1523_run24 := by decide +kernel

private def box17503_8_gram1523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a943))).map Grid.toRows)
private def box17503_8_gram1523_run32 : Option (Grid 11) := box17503_8_gram1523_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run32_eq : (box17503_8_gram1523_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a943)) = box17503_8_gram1523_run32 := by decide +kernel

private def box17503_8_gram1523_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a94191809130))).map Grid.toRows)
private def box17503_8_gram1523_run40 : Option (Grid 11) := box17503_8_gram1523_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run40_eq : (box17503_8_gram1523_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a94191809130)) = box17503_8_gram1523_run40 := by decide +kernel

private def box17503_8_gram1523_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a0))).map Grid.toRows)
private def box17503_8_gram1523_run48 : Option (Grid 11) := box17503_8_gram1523_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run48_eq : (box17503_8_gram1523_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a298a2859285a384a943438182a021a0)) = box17503_8_gram1523_run48 := by decide +kernel

private def box17503_8_gram1523_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1523_run48.bind (run row17503Orientation.signs 5 0x321032a921a993a891a8))).map Grid.toRows)
private def box17503_8_gram1523_run56 : Option (Grid 11) := box17503_8_gram1523_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1523_run56_eq : (box17503_8_gram1523_run48.bind (run row17503Orientation.signs 5 0x321032a921a993a891a8)) = box17503_8_gram1523_run56 := by decide +kernel

private theorem box17503_8_gram1523_run : box17503_8_gram1522_left.bind (run row17503Orientation.signs 61 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a943954384a150a140a1a3814381a08190318031) = box17503_8_gram1523_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a943954384a150a140a1a3814381a08190318031 box17503_8_gram1523_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a9439543 box17503_8_gram1523_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8 box17503_8_gram1523_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a28592859052 box17503_8_gram1523_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a943 box17503_8_gram1523_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a94191809130 box17503_8_gram1523_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a891a8a298a2859285a384a943438182a021a0 box17503_8_gram1523_run48_eq (box17503_8_gram1523_run56_eq)))))))

def box17503_8_gram1523 : Tree 11 := .close 61 0x321032a921a993a891a8a298a2859285a384a943438182a021a08490a310a098905240a1a9419180913095a893a890a850a8a098928591a4a9439052438182a084905098a2859285905295a882959285a943904382a095a893a8a9434381a25193a851a850a8a943954384a150a140a1a3814381a08190318031
private theorem box17503_8_gram1523_checked : box17503_8_gram1523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1522_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1523_run (by decide +kernel)

private def box17503_8_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1522_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1524_run0 : Option (Grid 11) := box17503_8_gram1524_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run0_eq : (box17503_8_gram1522_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083a943954384a1a3814381a08150818031)) = box17503_8_gram1524_run0 := by decide +kernel

private def box17503_8_gram1524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083))).map Grid.toRows)
private def box17503_8_gram1524_run8 : Option (Grid 11) := box17503_8_gram1524_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run8_eq : (box17503_8_gram1524_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083)) = box17503_8_gram1524_run8 := by decide +kernel

private def box17503_8_gram1524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a2519031))).map Grid.toRows)
private def box17503_8_gram1524_run16 : Option (Grid 11) := box17503_8_gram1524_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run16_eq : (box17503_8_gram1524_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a2519031)) = box17503_8_gram1524_run16 := by decide +kernel

private def box17503_8_gram1524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a5))).map Grid.toRows)
private def box17503_8_gram1524_run24 : Option (Grid 11) := box17503_8_gram1524_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run24_eq : (box17503_8_gram1524_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a5)) = box17503_8_gram1524_run24 := by decide +kernel

private def box17503_8_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a85098))).map Grid.toRows)
private def box17503_8_gram1524_run32 : Option (Grid 11) := box17503_8_gram1524_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run32_eq : (box17503_8_gram1524_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a85098)) = box17503_8_gram1524_run32 := by decide +kernel

private def box17503_8_gram1524_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a58295))).map Grid.toRows)
private def box17503_8_gram1524_run40 : Option (Grid 11) := box17503_8_gram1524_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run40_eq : (box17503_8_gram1524_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a58295)) = box17503_8_gram1524_run40 := by decide +kernel

private def box17503_8_gram1524_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a9419180))).map Grid.toRows)
private def box17503_8_gram1524_run48 : Option (Grid 11) := box17503_8_gram1524_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run48_eq : (box17503_8_gram1524_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a591a4a251a9419180)) = box17503_8_gram1524_run48 := by decide +kernel

private def box17503_8_gram1524_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1524_run48.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_8_gram1524_run56 : Option (Grid 11) := box17503_8_gram1524_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1524_run56_eq : (box17503_8_gram1524_run48.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_8_gram1524_run56 := by decide +kernel

private theorem box17503_8_gram1524_run : box17503_8_gram1522_right.bind (run row17503Orientation.signs 58 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083a943954384a1a3814381a08150818031) = box17503_8_gram1524_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083a943954384a1a3814381a08150818031 box17503_8_gram1524_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083 box17503_8_gram1524_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a2519031 box17503_8_gram1524_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a5 box17503_8_gram1524_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a85098 box17503_8_gram1524_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a58295 box17503_8_gram1524_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a29882a591a4a251a9419180 box17503_8_gram1524_run48_eq (box17503_8_gram1524_run56_eq)))))))

def box17503_8_gram1524 : Tree 11 := .close 58 0x321032a921a993a8a29882a591a4a251a941918091302130a310321032a8a09882a5829591a451a49052a251215095a892a850988295a9439052438195a893a892a884a582a5829592a3a94354a14381a25190315031215095a893a891a851a850a8a083a943954384a1a3814381a08150818031
private theorem box17503_8_gram1524_checked : box17503_8_gram1524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1522_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1524_run (by decide +kernel)

def box17503_8_gram1522 : Tree 11 := .split 11 0x93a8a94191a4918354a193a8a94153a851a891a484a1 1 8 (185849149819938) box17503_8_gram1523 box17503_8_gram1524
private theorem box17503_8_gram1522_checked : box17503_8_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1521_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1522_run box17503_8_gram1522_left_eq box17503_8_gram1522_right_eq box17503_8_gram1523_checked box17503_8_gram1524_checked

private def box17503_8_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1521_right.bind (run row17503Orientation.signs 8 0x503193a882a551a454a1a251a94191a451a4918354a193a853a851a884a1a941))).map Grid.toRows)
private def box17503_8_gram1525_run0 : Option (Grid 11) := box17503_8_gram1525_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1525_run0_eq : (box17503_8_gram1521_right.bind (run row17503Orientation.signs 8 0x503193a882a551a454a1a251a94191a451a4918354a193a853a851a884a1a941)) = box17503_8_gram1525_run0 := by decide +kernel

private def box17503_8_gram1525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1525_run0.bind (run row17503Orientation.signs 8 0x503193a882a551a454a1a251a94191a4))).map Grid.toRows)
private def box17503_8_gram1525_run8 : Option (Grid 11) := box17503_8_gram1525_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1525_run8_eq : (box17503_8_gram1525_run0.bind (run row17503Orientation.signs 8 0x503193a882a551a454a1a251a94191a4)) = box17503_8_gram1525_run8 := by decide +kernel

private theorem box17503_8_gram1525_run : box17503_8_gram1521_right.bind (run row17503Orientation.signs 16 0x503193a882a551a454a1a251a94191a451a4918354a193a853a851a884a1a941) = box17503_8_gram1525_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x503193a882a551a454a1a251a94191a451a4918354a193a853a851a884a1a941 box17503_8_gram1525_run0_eq (box17503_8_gram1525_run8_eq)

private def box17503_8_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1525_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1525_left : Option (Grid 11) := box17503_8_gram1525_leftRows.map Grid.ofRows
private theorem box17503_8_gram1525_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1525_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1525_left := by decide +kernel

private def box17503_8_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1525_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1525_right : Option (Grid 11) := box17503_8_gram1525_rightRows.map Grid.ofRows
private theorem box17503_8_gram1525_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1525_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1525_right := by decide +kernel

private def box17503_8_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1525_left.bind (run row17503Orientation.signs 3 0x508190318031))).map Grid.toRows)
private def box17503_8_gram1526_run0 : Option (Grid 11) := box17503_8_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1526_run0_eq : (box17503_8_gram1525_left.bind (run row17503Orientation.signs 3 0x508190318031)) = box17503_8_gram1526_run0 := by decide +kernel

private theorem box17503_8_gram1526_run : box17503_8_gram1525_left.bind (run row17503Orientation.signs 3 0x508190318031) = box17503_8_gram1526_run0 :=
  box17503_8_gram1526_run0_eq

private def box17503_8_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1526_run0 0 0 1 10 (153906550489446) false).map Grid.toRows)
private def box17503_8_gram1526_left : Option (Grid 11) := box17503_8_gram1526_leftRows.map Grid.ofRows
private theorem box17503_8_gram1526_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1526_run0 0 0 1 10 (153906550489446) false = box17503_8_gram1526_left := by decide +kernel

private def box17503_8_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1526_run0 0 0 1 10 (153906550489446) true).map Grid.toRows)
private def box17503_8_gram1526_right : Option (Grid 11) := box17503_8_gram1526_rightRows.map Grid.ofRows
private theorem box17503_8_gram1526_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1526_run0 0 0 1 10 (153906550489446) true = box17503_8_gram1526_right := by decide +kernel

private def box17503_8_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1526_left.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a1438182a093a853a851a850a884a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1527_run0 : Option (Grid 11) := box17503_8_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1527_run0_eq : (box17503_8_gram1526_left.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a1438182a093a853a851a850a884a140a1a381a081a251)) = box17503_8_gram1527_run0 := by decide +kernel

private def box17503_8_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1527_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_8_gram1527_run8 : Option (Grid 11) := box17503_8_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1527_run8_eq : (box17503_8_gram1527_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a1438182a093a8)) = box17503_8_gram1527_run8 := by decide +kernel

private def box17503_8_gram1527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1527_run8.bind (run row17503Orientation.signs 4 0x80944093905295a8))).map Grid.toRows)
private def box17503_8_gram1527_run16 : Option (Grid 11) := box17503_8_gram1527_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1527_run16_eq : (box17503_8_gram1527_run8.bind (run row17503Orientation.signs 4 0x80944093905295a8)) = box17503_8_gram1527_run16 := by decide +kernel

private theorem box17503_8_gram1527_run : box17503_8_gram1526_left.bind (run row17503Orientation.signs 20 0x80944093905295a893a89285a943954354a1438182a093a853a851a850a884a140a1a381a081a251) = box17503_8_gram1527_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80944093905295a893a89285a943954354a1438182a093a853a851a850a884a140a1a381a081a251 box17503_8_gram1527_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905295a893a89285a943954354a1438182a093a8 box17503_8_gram1527_run8_eq (box17503_8_gram1527_run16_eq))

def box17503_8_gram1527 : Tree 11 := .close 20 0x80944093905295a893a89285a943954354a1438182a093a853a851a850a884a140a1a381a081a251
private theorem box17503_8_gram1527_checked : box17503_8_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1526_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1527_run (by decide +kernel)

private def box17503_8_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1526_right.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a1438182a053a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1528_run0 : Option (Grid 11) := box17503_8_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1528_run0_eq : (box17503_8_gram1526_right.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a1438182a053a850a884a140a1a381a081)) = box17503_8_gram1528_run0 := by decide +kernel

private def box17503_8_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1528_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a1))).map Grid.toRows)
private def box17503_8_gram1528_run8 : Option (Grid 11) := box17503_8_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1528_run8_eq : (box17503_8_gram1528_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a1)) = box17503_8_gram1528_run8 := by decide +kernel

private def box17503_8_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1528_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_8_gram1528_run16 : Option (Grid 11) := box17503_8_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1528_run16_eq : (box17503_8_gram1528_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_8_gram1528_run16 := by decide +kernel

private theorem box17503_8_gram1528_run : box17503_8_gram1526_right.bind (run row17503Orientation.signs 18 0x409880944093905295a893a89285a943954354a1438182a053a850a884a140a1a381a081) = box17503_8_gram1528_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409880944093905295a893a89285a943954354a1438182a053a850a884a140a1a381a081 box17503_8_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409880944093905295a893a89285a943954354a1 box17503_8_gram1528_run8_eq (box17503_8_gram1528_run16_eq))

def box17503_8_gram1528 : Tree 11 := .close 18 0x409880944093905295a893a89285a943954354a1438182a053a850a884a140a1a381a081
private theorem box17503_8_gram1528_checked : box17503_8_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1526_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1528_run (by decide +kernel)

def box17503_8_gram1526 : Tree 11 := .split 3 0x508190318031 1 10 (153906550489446) box17503_8_gram1527 box17503_8_gram1528
private theorem box17503_8_gram1526_checked : box17503_8_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1525_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1526_run box17503_8_gram1526_left_eq box17503_8_gram1526_right_eq box17503_8_gram1527_checked box17503_8_gram1528_checked

private def box17503_8_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1525_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1529_run0 : Option (Grid 11) := box17503_8_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run0_eq : (box17503_8_gram1525_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8a94384a140a1a3814381a08150818031)) = box17503_8_gram1529_run0 := by decide +kernel

private def box17503_8_gram1529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_8_gram1529_run8 : Option (Grid 11) := box17503_8_gram1529_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run8_eq : (box17503_8_gram1529_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8)) = box17503_8_gram1529_run8 := by decide +kernel

private def box17503_8_gram1529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943))).map Grid.toRows)
private def box17503_8_gram1529_run16 : Option (Grid 11) := box17503_8_gram1529_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run16_eq : (box17503_8_gram1529_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943)) = box17503_8_gram1529_run16 := by decide +kernel

private def box17503_8_gram1529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031))).map Grid.toRows)
private def box17503_8_gram1529_run24 : Option (Grid 11) := box17503_8_gram1529_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run24_eq : (box17503_8_gram1529_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031)) = box17503_8_gram1529_run24 := by decide +kernel

private def box17503_8_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098))).map Grid.toRows)
private def box17503_8_gram1529_run32 : Option (Grid 11) := box17503_8_gram1529_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run32_eq : (box17503_8_gram1529_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098)) = box17503_8_gram1529_run32 := by decide +kernel

private def box17503_8_gram1529_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310))).map Grid.toRows)
private def box17503_8_gram1529_run40 : Option (Grid 11) := box17503_8_gram1529_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run40_eq : (box17503_8_gram1529_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310)) = box17503_8_gram1529_run40 := by decide +kernel

private def box17503_8_gram1529_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a251))).map Grid.toRows)
private def box17503_8_gram1529_run48 : Option (Grid 11) := box17503_8_gram1529_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run48_eq : (box17503_8_gram1529_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a29882a58295a38492434381a251)) = box17503_8_gram1529_run48 := by decide +kernel

private def box17503_8_gram1529_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1529_run48.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_8_gram1529_run56 : Option (Grid 11) := box17503_8_gram1529_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1529_run56_eq : (box17503_8_gram1529_run48.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_8_gram1529_run56 := by decide +kernel

private theorem box17503_8_gram1529_run : box17503_8_gram1525_right.bind (run row17503Orientation.signs 60 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8a94384a140a1a3814381a08150818031) = box17503_8_gram1529_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8a94384a140a1a3814381a08150818031 box17503_8_gram1529_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8 box17503_8_gram1529_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943 box17503_8_gram1529_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031 box17503_8_gram1529_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098 box17503_8_gram1529_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310 box17503_8_gram1529_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a891a8a29882a58295a38492434381a251 box17503_8_gram1529_run48_eq (box17503_8_gram1529_run56_eq)))))))

def box17503_8_gram1529 : Tree 11 := .close 60 0x312032a921a993a891a8a29882a58295a38492434381a2514251a94195418490918021509130a310a0985098a94390439052438195a85098928591a48493a9439052438150819031503195a893a882a5928551a48493a943954354a14381a251215093a853a851a8a94384a140a1a3814381a08150818031
private theorem box17503_8_gram1529_checked : box17503_8_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1525_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1529_run (by decide +kernel)

def box17503_8_gram1525 : Tree 11 := .split 16 0x503193a882a551a454a1a251a94191a451a4918354a193a853a851a884a1a941 1 8 (185849149819938) box17503_8_gram1526 box17503_8_gram1529
private theorem box17503_8_gram1525_checked : box17503_8_gram1525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1521_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1525_run box17503_8_gram1525_left_eq box17503_8_gram1525_right_eq box17503_8_gram1526_checked box17503_8_gram1529_checked

def box17503_8_gram1521 : Tree 11 := .split 7 0x84a554a151a454a151a851a4a371 8 10 (-33989491680532) box17503_8_gram1522 box17503_8_gram1525
private theorem box17503_8_gram1521_checked : box17503_8_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1520_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1521_run box17503_8_gram1521_left_eq box17503_8_gram1521_right_eq box17503_8_gram1522_checked box17503_8_gram1525_checked

private def box17503_8_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1520_right.bind (run row17503Orientation.signs 8 0x84a554a1508151a454a151a851a4a371))).map Grid.toRows)
private def box17503_8_gram1530_run0 : Option (Grid 11) := box17503_8_gram1530_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1530_run0_eq : (box17503_8_gram1520_right.bind (run row17503Orientation.signs 8 0x84a554a1508151a454a151a851a4a371)) = box17503_8_gram1530_run0 := by decide +kernel

private theorem box17503_8_gram1530_run : box17503_8_gram1520_right.bind (run row17503Orientation.signs 8 0x84a554a1508151a454a151a851a4a371) = box17503_8_gram1530_run0 :=
  box17503_8_gram1530_run0_eq

private def box17503_8_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1530_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1530_left : Option (Grid 11) := box17503_8_gram1530_leftRows.map Grid.ofRows
private theorem box17503_8_gram1530_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1530_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1530_left := by decide +kernel

private def box17503_8_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1530_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1530_right : Option (Grid 11) := box17503_8_gram1530_rightRows.map Grid.ofRows
private theorem box17503_8_gram1530_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1530_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1530_right := by decide +kernel

private def box17503_8_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1530_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4a94191a4954354a14381a94193a853a891a851a884a1a941))).map Grid.toRows)
private def box17503_8_gram1531_run0 : Option (Grid 11) := box17503_8_gram1531_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1531_run0_eq : (box17503_8_gram1530_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4a94191a4954354a14381a94193a853a891a851a884a1a941)) = box17503_8_gram1531_run0 := by decide +kernel

private def box17503_8_gram1531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1531_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4a94191a4954354a1))).map Grid.toRows)
private def box17503_8_gram1531_run8 : Option (Grid 11) := box17503_8_gram1531_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1531_run8_eq : (box17503_8_gram1531_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4a94191a4954354a1)) = box17503_8_gram1531_run8 := by decide +kernel

private def box17503_8_gram1531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1531_run8.bind (run row17503Orientation.signs 4 0x928595a893a882a5))).map Grid.toRows)
private def box17503_8_gram1531_run16 : Option (Grid 11) := box17503_8_gram1531_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1531_run16_eq : (box17503_8_gram1531_run8.bind (run row17503Orientation.signs 4 0x928595a893a882a5)) = box17503_8_gram1531_run16 := by decide +kernel

private theorem box17503_8_gram1531_run : box17503_8_gram1530_left.bind (run row17503Orientation.signs 20 0x928595a893a882a5a251a94191a451a4a94191a4954354a14381a94193a853a891a851a884a1a941) = box17503_8_gram1531_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x928595a893a882a5a251a94191a451a4a94191a4954354a14381a94193a853a891a851a884a1a941 box17503_8_gram1531_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x928595a893a882a5a251a94191a451a4a94191a4954354a1 box17503_8_gram1531_run8_eq (box17503_8_gram1531_run16_eq))

private def box17503_8_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1531_run16 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1531_left : Option (Grid 11) := box17503_8_gram1531_leftRows.map Grid.ofRows
private theorem box17503_8_gram1531_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1531_run16 0 0 1 8 (185849149819938) false = box17503_8_gram1531_left := by decide +kernel

private def box17503_8_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1531_run16 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1531_right : Option (Grid 11) := box17503_8_gram1531_rightRows.map Grid.ofRows
private theorem box17503_8_gram1531_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1531_run16 0 0 1 8 (185849149819938) true = box17503_8_gram1531_right := by decide +kernel

private def box17503_8_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1531_left.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a850a8a083a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1532_run0 : Option (Grid 11) := box17503_8_gram1532_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1532_run0_eq : (box17503_8_gram1531_left.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a850a8a083a94384a1a3814381a0818031)) = box17503_8_gram1532_run0 := by decide +kernel

private def box17503_8_gram1532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1532_run0.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a8))).map Grid.toRows)
private def box17503_8_gram1532_run8 : Option (Grid 11) := box17503_8_gram1532_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1532_run8_eq : (box17503_8_gram1532_run0.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a8)) = box17503_8_gram1532_run8 := by decide +kernel

private def box17503_8_gram1532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1532_run8.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4))).map Grid.toRows)
private def box17503_8_gram1532_run16 : Option (Grid 11) := box17503_8_gram1532_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1532_run16_eq : (box17503_8_gram1532_run8.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4)) = box17503_8_gram1532_run16 := by decide +kernel

private def box17503_8_gram1532_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1532_run16.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941))).map Grid.toRows)
private def box17503_8_gram1532_run24 : Option (Grid 11) := box17503_8_gram1532_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1532_run24_eq : (box17503_8_gram1532_run16.bind (run row17503Orientation.signs 8 0x312021a9a29882a591a4329492a34381a2514251a941)) = box17503_8_gram1532_run24 := by decide +kernel

private def box17503_8_gram1532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1532_run24.bind (run row17503Orientation.signs 3 0x312021a9a298))).map Grid.toRows)
private def box17503_8_gram1532_run32 : Option (Grid 11) := box17503_8_gram1532_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1532_run32_eq : (box17503_8_gram1532_run24.bind (run row17503Orientation.signs 3 0x312021a9a298)) = box17503_8_gram1532_run32 := by decide +kernel

private theorem box17503_8_gram1532_run : box17503_8_gram1531_left.bind (run row17503Orientation.signs 35 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a850a8a083a94384a1a3814381a0818031) = box17503_8_gram1532_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a850a8a083a94384a1a3814381a0818031 box17503_8_gram1532_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a8 box17503_8_gram1532_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4 box17503_8_gram1532_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a9a29882a591a4329492a34381a2514251a941 box17503_8_gram1532_run24_eq (box17503_8_gram1532_run32_eq))))

def box17503_8_gram1532 : Tree 11 := .close 35 0x312021a9a29882a591a4329492a34381a2514251a941918091302130321032a8829591a451a4905254a1a2519031215095a893a851a850a8a083a94384a1a3814381a0818031
private theorem box17503_8_gram1532_checked : box17503_8_gram1532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1531_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1532_run (by decide +kernel)

private def box17503_8_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1531_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_8_gram1533_run0 : Option (Grid 11) := box17503_8_gram1533_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1533_run0_eq : (box17503_8_gram1531_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_8_gram1533_run0 := by decide +kernel

private theorem box17503_8_gram1533_run : box17503_8_gram1531_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_8_gram1533_run0 :=
  box17503_8_gram1533_run0_eq

def box17503_8_gram1533 : Tree 11 := .close 1 0x8051
private theorem box17503_8_gram1533_checked : box17503_8_gram1533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1531_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1533_run (by decide +kernel)

def box17503_8_gram1531 : Tree 11 := .split 20 0x928595a893a882a5a251a94191a451a4a94191a4954354a14381a94193a853a891a851a884a1a941 1 8 (185849149819938) box17503_8_gram1532 box17503_8_gram1533
private theorem box17503_8_gram1531_checked : box17503_8_gram1531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1530_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1531_run box17503_8_gram1531_left_eq box17503_8_gram1531_right_eq box17503_8_gram1532_checked box17503_8_gram1533_checked

private def box17503_8_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1530_right.bind (run row17503Orientation.signs 7 0x93a882a5a251a94151a454a151a8))).map Grid.toRows)
private def box17503_8_gram1534_run0 : Option (Grid 11) := box17503_8_gram1534_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1534_run0_eq : (box17503_8_gram1530_right.bind (run row17503Orientation.signs 7 0x93a882a5a251a94151a454a151a8)) = box17503_8_gram1534_run0 := by decide +kernel

private theorem box17503_8_gram1534_run : box17503_8_gram1530_right.bind (run row17503Orientation.signs 7 0x93a882a5a251a94151a454a151a8) = box17503_8_gram1534_run0 :=
  box17503_8_gram1534_run0_eq

private def box17503_8_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1534_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1534_left : Option (Grid 11) := box17503_8_gram1534_leftRows.map Grid.ofRows
private theorem box17503_8_gram1534_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1534_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1534_left := by decide +kernel

private def box17503_8_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1534_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1534_right : Option (Grid 11) := box17503_8_gram1534_rightRows.map Grid.ofRows
private theorem box17503_8_gram1534_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1534_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1534_right := by decide +kernel

private def box17503_8_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1534_left.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8a94384a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_8_gram1535_run0 : Option (Grid 11) := box17503_8_gram1535_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1535_run0_eq : (box17503_8_gram1534_left.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8a94384a140a1a3814381a08190318031)) = box17503_8_gram1535_run0 := by decide +kernel

private def box17503_8_gram1535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1535_run0.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8))).map Grid.toRows)
private def box17503_8_gram1535_run8 : Option (Grid 11) := box17503_8_gram1535_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1535_run8_eq : (box17503_8_gram1535_run0.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8)) = box17503_8_gram1535_run8 := by decide +kernel

private def box17503_8_gram1535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1535_run8.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4))).map Grid.toRows)
private def box17503_8_gram1535_run16 : Option (Grid 11) := box17503_8_gram1535_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1535_run16_eq : (box17503_8_gram1535_run8.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4)) = box17503_8_gram1535_run16 := by decide +kernel

private def box17503_8_gram1535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1535_run16.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295))).map Grid.toRows)
private def box17503_8_gram1535_run24 : Option (Grid 11) := box17503_8_gram1535_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1535_run24_eq : (box17503_8_gram1535_run16.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295)) = box17503_8_gram1535_run24 := by decide +kernel

private def box17503_8_gram1535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1535_run24.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a94390439052))).map Grid.toRows)
private def box17503_8_gram1535_run32 : Option (Grid 11) := box17503_8_gram1535_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1535_run32_eq : (box17503_8_gram1535_run24.bind (run row17503Orientation.signs 8 0x93213290923021309320321032a993a892a891a8a94390439052)) = box17503_8_gram1535_run32 := by decide +kernel

private def box17503_8_gram1535_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1535_run32.bind (run row17503Orientation.signs 5 0x93213290923021309320))).map Grid.toRows)
private def box17503_8_gram1535_run40 : Option (Grid 11) := box17503_8_gram1535_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1535_run40_eq : (box17503_8_gram1535_run32.bind (run row17503Orientation.signs 5 0x93213290923021309320)) = box17503_8_gram1535_run40 := by decide +kernel

private theorem box17503_8_gram1535_run : box17503_8_gram1534_left.bind (run row17503Orientation.signs 45 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8a94384a140a1a3814381a08190318031) = box17503_8_gram1535_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8a94384a140a1a3814381a08190318031 box17503_8_gram1535_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8 box17503_8_gram1535_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4 box17503_8_gram1535_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295 box17503_8_gram1535_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x93213290923021309320321032a993a892a891a8a94390439052 box17503_8_gram1535_run32_eq (box17503_8_gram1535_run40_eq)))))

def box17503_8_gram1535 : Tree 11 := .close 45 0x93213290923021309320321032a993a892a891a8a9439043905240a14381a25184902150a09850988295928590439052503195a893a8928551a4a943954354a1438193a853a851a850a8a94384a140a1a3814381a08190318031
private theorem box17503_8_gram1535_checked : box17503_8_gram1535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1534_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1535_run (by decide +kernel)

private def box17503_8_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1534_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_8_gram1536_run0 : Option (Grid 11) := box17503_8_gram1536_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1536_run0_eq : (box17503_8_gram1534_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_8_gram1536_run0 := by decide +kernel

private theorem box17503_8_gram1536_run : box17503_8_gram1534_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_8_gram1536_run0 :=
  box17503_8_gram1536_run0_eq

def box17503_8_gram1536 : Tree 11 := .close 1 0x8051
private theorem box17503_8_gram1536_checked : box17503_8_gram1536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1534_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1536_run (by decide +kernel)

def box17503_8_gram1534 : Tree 11 := .split 7 0x93a882a5a251a94151a454a151a8 1 8 (185849149819938) box17503_8_gram1535 box17503_8_gram1536
private theorem box17503_8_gram1534_checked : box17503_8_gram1534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1530_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1534_run box17503_8_gram1534_left_eq box17503_8_gram1534_right_eq box17503_8_gram1535_checked box17503_8_gram1536_checked

def box17503_8_gram1530 : Tree 11 := .split 8 0x84a554a1508151a454a151a851a4a371 8 10 (-33989491680532) box17503_8_gram1531 box17503_8_gram1534
private theorem box17503_8_gram1530_checked : box17503_8_gram1530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1520_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1530_run box17503_8_gram1530_left_eq box17503_8_gram1530_right_eq box17503_8_gram1531_checked box17503_8_gram1534_checked

def box17503_8_gram1520 : Tree 11 := .split 3 0x938191a891a4 1 10 (160217974637284) box17503_8_gram1521 box17503_8_gram1530
private theorem box17503_8_gram1520_checked : box17503_8_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1504_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1520_run box17503_8_gram1520_left_eq box17503_8_gram1520_right_eq box17503_8_gram1521_checked box17503_8_gram1530_checked

def box17503_8_gram1504 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram1505 box17503_8_gram1520
theorem box17503_8_gram1504_checked : box17503_8_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1503_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1504_run box17503_8_gram1504_left_eq box17503_8_gram1504_right_eq box17503_8_gram1505_checked box17503_8_gram1520_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
