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
private theorem box17503_15_gram2556_run : box17503_15_gram2530_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2530_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2530_right

private def box17503_15_gram2556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2530_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2556_left : Option (Grid 11) := box17503_15_gram2556_leftRows.map Grid.ofRows
private theorem box17503_15_gram2556_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2530_right 0 0 1 8 (129488755795221) false = box17503_15_gram2556_left := by decide +kernel

private def box17503_15_gram2556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2530_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2556_right : Option (Grid 11) := box17503_15_gram2556_rightRows.map Grid.ofRows
private theorem box17503_15_gram2556_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2530_right 0 0 1 8 (129488755795221) true = box17503_15_gram2556_right := by decide +kernel

private def box17503_15_gram2557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2556_left.bind (run row17503Orientation.signs 8 0x91844381403184a0431043814081904184a0a08140818031))).map Grid.toRows)
private def box17503_15_gram2557_run0 : Option (Grid 11) := box17503_15_gram2557_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2557_run0_eq : (box17503_15_gram2556_left.bind (run row17503Orientation.signs 8 0x91844381403184a0431043814081904184a0a08140818031)) = box17503_15_gram2557_run0 := by decide +kernel

private def box17503_15_gram2557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2557_run0.bind (run row17503Orientation.signs 4 0x91844381403184a0))).map Grid.toRows)
private def box17503_15_gram2557_run8 : Option (Grid 11) := box17503_15_gram2557_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2557_run8_eq : (box17503_15_gram2557_run0.bind (run row17503Orientation.signs 4 0x91844381403184a0)) = box17503_15_gram2557_run8 := by decide +kernel

private theorem box17503_15_gram2557_run : box17503_15_gram2556_left.bind (run row17503Orientation.signs 12 0x91844381403184a0431043814081904184a0a08140818031) = box17503_15_gram2557_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91844381403184a0431043814081904184a0a08140818031 box17503_15_gram2557_run0_eq (box17503_15_gram2557_run8_eq)

private def box17503_15_gram2557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2557_run8 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2557_left : Option (Grid 11) := box17503_15_gram2557_leftRows.map Grid.ofRows
private theorem box17503_15_gram2557_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2557_run8 0 0 1 10 (164259653656738) false = box17503_15_gram2557_left := by decide +kernel

private def box17503_15_gram2557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2557_run8 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2557_right : Option (Grid 11) := box17503_15_gram2557_rightRows.map Grid.ofRows
private theorem box17503_15_gram2557_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2557_run8 0 0 1 10 (164259653656738) true = box17503_15_gram2557_right := by decide +kernel

private def box17503_15_gram2558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2557_left.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341843140312130431032109384918443818431403184a021a04310a08140314310))).map Grid.toRows)
private def box17503_15_gram2558_run0 : Option (Grid 11) := box17503_15_gram2558_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2558_run0_eq : (box17503_15_gram2557_left.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341843140312130431032109384918443818431403184a021a04310a08140314310)) = box17503_15_gram2558_run0 := by decide +kernel

private def box17503_15_gram2558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2558_run0.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a34184314031213043103210938491844381))).map Grid.toRows)
private def box17503_15_gram2558_run8 : Option (Grid 11) := box17503_15_gram2558_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2558_run8_eq : (box17503_15_gram2558_run0.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a34184314031213043103210938491844381)) = box17503_15_gram2558_run8 := by decide +kernel

private def box17503_15_gram2558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2558_run8.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341))).map Grid.toRows)
private def box17503_15_gram2558_run16 : Option (Grid 11) := box17503_15_gram2558_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2558_run16_eq : (box17503_15_gram2558_run8.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341)) = box17503_15_gram2558_run16 := by decide +kernel

private def box17503_15_gram2558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2558_run16.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193))).map Grid.toRows)
private def box17503_15_gram2558_run24 : Option (Grid 11) := box17503_15_gram2558_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2558_run24_eq : (box17503_15_gram2558_run16.bind (run row17503Orientation.signs 8 0x906260323291923190312130321093a82193)) = box17503_15_gram2558_run24 := by decide +kernel

private def box17503_15_gram2558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2558_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_15_gram2558_run32 : Option (Grid 11) := box17503_15_gram2558_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2558_run32_eq : (box17503_15_gram2558_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_15_gram2558_run32 := by decide +kernel

private theorem box17503_15_gram2558_run : box17503_15_gram2557_left.bind (run row17503Orientation.signs 33 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341843140312130431032109384918443818431403184a021a04310a08140314310) = box17503_15_gram2558_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341843140312130431032109384918443818431403184a021a04310a08140314310 box17503_15_gram2558_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a34184314031213043103210938491844381 box17503_15_gram2558_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341 box17503_15_gram2558_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x906260323291923190312130321093a82193 box17503_15_gram2558_run24_eq (box17503_15_gram2558_run32_eq))))

def box17503_15_gram2558 : Tree 11 := .close 33 0x906260323291923190312130321093a82193a9434310321093a89184a943a981a341843140312130431032109384918443818431403184a021a04310a08140314310
private theorem box17503_15_gram2558_checked : box17503_15_gram2558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2557_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2558_run (by decide +kernel)

private def box17503_15_gram2559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2557_right.bind (run row17503Orientation.signs 8 0x403143104381403184a04310a9819381a041))).map Grid.toRows)
private def box17503_15_gram2559_run0 : Option (Grid 11) := box17503_15_gram2559_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2559_run0_eq : (box17503_15_gram2557_right.bind (run row17503Orientation.signs 8 0x403143104381403184a04310a9819381a041)) = box17503_15_gram2559_run0 := by decide +kernel

private def box17503_15_gram2559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2559_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_15_gram2559_run8 : Option (Grid 11) := box17503_15_gram2559_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2559_run8_eq : (box17503_15_gram2559_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_15_gram2559_run8 := by decide +kernel

private theorem box17503_15_gram2559_run : box17503_15_gram2557_right.bind (run row17503Orientation.signs 9 0x403143104381403184a04310a9819381a041) = box17503_15_gram2559_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x403143104381403184a04310a9819381a041 box17503_15_gram2559_run0_eq (box17503_15_gram2559_run8_eq)

private def box17503_15_gram2559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2559_run8 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2559_left : Option (Grid 11) := box17503_15_gram2559_leftRows.map Grid.ofRows
private theorem box17503_15_gram2559_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2559_run8 0 0 8 10 (-16915968338578) false = box17503_15_gram2559_left := by decide +kernel

private def box17503_15_gram2559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2559_run8 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2559_right : Option (Grid 11) := box17503_15_gram2559_rightRows.map Grid.ofRows
private theorem box17503_15_gram2559_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2559_run8 0 0 8 10 (-16915968338578) true = box17503_15_gram2559_right := by decide +kernel

private def box17503_15_gram2560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2559_left.bind (run row17503Orientation.signs 8 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a890a850a89184a943a341843140314310))).map Grid.toRows)
private def box17503_15_gram2560_run0 : Option (Grid 11) := box17503_15_gram2560_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2560_run0_eq : (box17503_15_gram2559_left.bind (run row17503Orientation.signs 8 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a890a850a89184a943a341843140314310)) = box17503_15_gram2560_run0 := by decide +kernel

private def box17503_15_gram2560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2560_run0.bind (run row17503Orientation.signs 8 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a8))).map Grid.toRows)
private def box17503_15_gram2560_run8 : Option (Grid 11) := box17503_15_gram2560_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2560_run8_eq : (box17503_15_gram2560_run0.bind (run row17503Orientation.signs 8 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a8)) = box17503_15_gram2560_run8 := by decide +kernel

private def box17503_15_gram2560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2560_run8.bind (run row17503Orientation.signs 8 0x9052923190319580918095402130918490528431))).map Grid.toRows)
private def box17503_15_gram2560_run16 : Option (Grid 11) := box17503_15_gram2560_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2560_run16_eq : (box17503_15_gram2560_run8.bind (run row17503Orientation.signs 8 0x9052923190319580918095402130918490528431)) = box17503_15_gram2560_run16 := by decide +kernel

private def box17503_15_gram2560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2560_run16.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_15_gram2560_run24 : Option (Grid 11) := box17503_15_gram2560_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2560_run24_eq : (box17503_15_gram2560_run16.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_15_gram2560_run24 := by decide +kernel

private theorem box17503_15_gram2560_run : box17503_15_gram2559_left.bind (run row17503Orientation.signs 26 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a890a850a89184a943a341843140314310) = box17503_15_gram2560_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a890a850a89184a943a341843140314310 box17503_15_gram2560_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a8 box17503_15_gram2560_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9052923190319580918095402130918490528431 box17503_15_gram2560_run16_eq (box17503_15_gram2560_run24_eq)))

def box17503_15_gram2560 : Tree 11 := .close 26 0x9052923190319580918095402130918490528431923154a032a09580a250431095a893a890a850a89184a943a341843140314310
private theorem box17503_15_gram2560_checked : box17503_15_gram2560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2559_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2560_run (by decide +kernel)

private def box17503_15_gram2561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2559_right.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3a943843184a021a0a3104310a285a081))).map Grid.toRows)
private def box17503_15_gram2561_run0 : Option (Grid 11) := box17503_15_gram2561_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2561_run0_eq : (box17503_15_gram2559_right.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3a943843184a021a0a3104310a285a081)) = box17503_15_gram2561_run0 := by decide +kernel

private def box17503_15_gram2561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2561_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3))).map Grid.toRows)
private def box17503_15_gram2561_run8 : Option (Grid 11) := box17503_15_gram2561_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2561_run8_eq : (box17503_15_gram2561_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321093a870a8918487a3)) = box17503_15_gram2561_run8 := by decide +kernel

private def box17503_15_gram2561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2561_run8.bind (run row17503Orientation.signs 4 0x6073639260929062))).map Grid.toRows)
private def box17503_15_gram2561_run16 : Option (Grid 11) := box17503_15_gram2561_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2561_run16_eq : (box17503_15_gram2561_run8.bind (run row17503Orientation.signs 4 0x6073639260929062)) = box17503_15_gram2561_run16 := by decide +kernel

private theorem box17503_15_gram2561_run : box17503_15_gram2559_right.bind (run row17503Orientation.signs 20 0x6073639260929062923190312130321093a870a8918487a3a943843184a021a0a3104310a285a081) = box17503_15_gram2561_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x6073639260929062923190312130321093a870a8918487a3a943843184a021a0a3104310a285a081 box17503_15_gram2561_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x6073639260929062923190312130321093a870a8918487a3 box17503_15_gram2561_run8_eq (box17503_15_gram2561_run16_eq))

def box17503_15_gram2561 : Tree 11 := .close 20 0x6073639260929062923190312130321093a870a8918487a3a943843184a021a0a3104310a285a081
private theorem box17503_15_gram2561_checked : box17503_15_gram2561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2559_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2561_run (by decide +kernel)

def box17503_15_gram2559 : Tree 11 := .split 9 0x403143104381403184a04310a9819381a041 8 10 (-16915968338578) box17503_15_gram2560 box17503_15_gram2561
private theorem box17503_15_gram2559_checked : box17503_15_gram2559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2557_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2559_run box17503_15_gram2559_left_eq box17503_15_gram2559_right_eq box17503_15_gram2560_checked box17503_15_gram2561_checked

def box17503_15_gram2557 : Tree 11 := .split 12 0x91844381403184a0431043814081904184a0a08140818031 1 10 (164259653656738) box17503_15_gram2558 box17503_15_gram2559
private theorem box17503_15_gram2557_checked : box17503_15_gram2557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2556_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2557_run box17503_15_gram2557_left_eq box17503_15_gram2557_right_eq box17503_15_gram2558_checked box17503_15_gram2559_checked

private def box17503_15_gram2562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2556_right.bind (run row17503Orientation.signs 5 0x90319381918484a18031))).map Grid.toRows)
private def box17503_15_gram2562_run0 : Option (Grid 11) := box17503_15_gram2562_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2562_run0_eq : (box17503_15_gram2556_right.bind (run row17503Orientation.signs 5 0x90319381918484a18031)) = box17503_15_gram2562_run0 := by decide +kernel

private theorem box17503_15_gram2562_run : box17503_15_gram2556_right.bind (run row17503Orientation.signs 5 0x90319381918484a18031) = box17503_15_gram2562_run0 :=
  box17503_15_gram2562_run0_eq

private def box17503_15_gram2562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2562_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2562_left : Option (Grid 11) := box17503_15_gram2562_leftRows.map Grid.ofRows
private theorem box17503_15_gram2562_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2562_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2562_left := by decide +kernel

private def box17503_15_gram2562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2562_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2562_right : Option (Grid 11) := box17503_15_gram2562_rightRows.map Grid.ofRows
private theorem box17503_15_gram2562_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2562_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2562_right := by decide +kernel

private def box17503_15_gram2563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2562_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram2563_run0 : Option (Grid 11) := box17503_15_gram2563_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2563_run0_eq : (box17503_15_gram2562_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram2563_run0 := by decide +kernel

private theorem box17503_15_gram2563_run : box17503_15_gram2562_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram2563_run0 :=
  box17503_15_gram2563_run0_eq

private def box17503_15_gram2563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2563_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2563_left : Option (Grid 11) := box17503_15_gram2563_leftRows.map Grid.ofRows
private theorem box17503_15_gram2563_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2563_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2563_left := by decide +kernel

private def box17503_15_gram2563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2563_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2563_right : Option (Grid 11) := box17503_15_gram2563_rightRows.map Grid.ofRows
private theorem box17503_15_gram2563_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2563_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2563_right := by decide +kernel

private theorem box17503_15_gram2564_run : box17503_15_gram2563_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2563_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2563_left

private def box17503_15_gram2564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2563_left 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2564_left : Option (Grid 11) := box17503_15_gram2564_leftRows.map Grid.ofRows
private theorem box17503_15_gram2564_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2563_left 0 0 1 8 (141423225660397) false = box17503_15_gram2564_left := by decide +kernel

private def box17503_15_gram2564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2563_left 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2564_right : Option (Grid 11) := box17503_15_gram2564_rightRows.map Grid.ofRows
private theorem box17503_15_gram2564_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2563_left 0 0 1 8 (141423225660397) true = box17503_15_gram2564_right := by decide +kernel

private def box17503_15_gram2565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2564_left.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a28591849084438184a082a0a25050a840a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2565_run0 : Option (Grid 11) := box17503_15_gram2565_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2565_run0_eq : (box17503_15_gram2564_left.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a28591849084438184a082a0a25050a840a1a381a0818031)) = box17503_15_gram2565_run0 := by decide +kernel

private def box17503_15_gram2565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2565_run0.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a285918490844381))).map Grid.toRows)
private def box17503_15_gram2565_run8 : Option (Grid 11) := box17503_15_gram2565_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2565_run8_eq : (box17503_15_gram2565_run0.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a285918490844381)) = box17503_15_gram2565_run8 := by decide +kernel

private def box17503_15_gram2565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2565_run8.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a981))).map Grid.toRows)
private def box17503_15_gram2565_run16 : Option (Grid 11) := box17503_15_gram2565_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2565_run16_eq : (box17503_15_gram2565_run8.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a981)) = box17503_15_gram2565_run16 := by decide +kernel

private def box17503_15_gram2565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2565_run16.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a0))).map Grid.toRows)
private def box17503_15_gram2565_run24 : Option (Grid 11) := box17503_15_gram2565_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2565_run24_eq : (box17503_15_gram2565_run16.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310918442939062603290819231403184a0)) = box17503_15_gram2565_run24 := by decide +kernel

private def box17503_15_gram2565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2565_run24.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310))).map Grid.toRows)
private def box17503_15_gram2565_run32 : Option (Grid 11) := box17503_15_gram2565_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2565_run32_eq : (box17503_15_gram2565_run24.bind (run row17503Orientation.signs 8 0x90626032908192319180324021304310)) = box17503_15_gram2565_run32 := by decide +kernel

private theorem box17503_15_gram2565_run : box17503_15_gram2564_left.bind (run row17503Orientation.signs 40 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a28591849084438184a082a0a25050a840a1a381a0818031) = box17503_15_gram2565_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a28591849084438184a082a0a25050a840a1a381a0818031 box17503_15_gram2565_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a285918490844381 box17503_15_gram2565_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a981 box17503_15_gram2565_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90626032908192319180324021304310918442939062603290819231403184a0 box17503_15_gram2565_run24_eq (box17503_15_gram2565_run32_eq))))

def box17503_15_gram2565 : Tree 11 := .close 40 0x90626032908192319180324021304310918442939062603290819231403184a042a032a02130431093a84298a285a9819231403182a032a0a28591849084438184a082a0a25050a840a1a381a0818031
private theorem box17503_15_gram2565_checked : box17503_15_gram2565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2564_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2565_run (by decide +kernel)

private def box17503_15_gram2566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2564_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram2566_run0 : Option (Grid 11) := box17503_15_gram2566_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2566_run0_eq : (box17503_15_gram2564_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031)) = box17503_15_gram2566_run0 := by decide +kernel

private def box17503_15_gram2566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2566_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2566_run8 : Option (Grid 11) := box17503_15_gram2566_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2566_run8_eq : (box17503_15_gram2566_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram2566_run8 := by decide +kernel

private def box17503_15_gram2566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2566_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2566_run16 : Option (Grid 11) := box17503_15_gram2566_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2566_run16_eq : (box17503_15_gram2566_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram2566_run16 := by decide +kernel

private theorem box17503_15_gram2566_run : box17503_15_gram2564_right.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031) = box17503_15_gram2566_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031 box17503_15_gram2566_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram2566_run8_eq (box17503_15_gram2566_run16_eq))

private def box17503_15_gram2566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2566_run16 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2566_left : Option (Grid 11) := box17503_15_gram2566_leftRows.map Grid.ofRows
private theorem box17503_15_gram2566_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2566_run16 0 0 1 10 (158120333435148) false = box17503_15_gram2566_left := by decide +kernel

private def box17503_15_gram2566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2566_run16 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2566_right : Option (Grid 11) := box17503_15_gram2566_rightRows.map Grid.ofRows
private theorem box17503_15_gram2566_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2566_run16 0 0 1 10 (158120333435148) true = box17503_15_gram2566_right := by decide +kernel

private def box17503_15_gram2567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2566_left.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a032a093a8a28540a1a981a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2567_run0 : Option (Grid 11) := box17503_15_gram2567_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2567_run0_eq : (box17503_15_gram2566_left.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a032a093a8a28540a1a981a381a08182a0)) = box17503_15_gram2567_run0 := by decide +kernel

private def box17503_15_gram2567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2567_run0.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a0))).map Grid.toRows)
private def box17503_15_gram2567_run8 : Option (Grid 11) := box17503_15_gram2567_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2567_run8_eq : (box17503_15_gram2567_run0.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a0)) = box17503_15_gram2567_run8 := by decide +kernel

private def box17503_15_gram2567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2567_run8.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392313240213093a8))).map Grid.toRows)
private def box17503_15_gram2567_run16 : Option (Grid 11) := box17503_15_gram2567_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2567_run16_eq : (box17503_15_gram2567_run8.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392313240213093a8)) = box17503_15_gram2567_run16 := by decide +kernel

private def box17503_15_gram2567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2567_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_15_gram2567_run24 : Option (Grid 11) := box17503_15_gram2567_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2567_run24_eq : (box17503_15_gram2567_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_15_gram2567_run24 := by decide +kernel

private theorem box17503_15_gram2567_run : box17503_15_gram2566_left.bind (run row17503Orientation.signs 26 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a032a093a8a28540a1a981a381a08182a0) = box17503_15_gram2567_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a032a093a8a28540a1a981a381a08182a0 box17503_15_gram2567_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a0 box17503_15_gram2567_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490626032321021a4429392313240213093a8 box17503_15_gram2567_run16_eq (box17503_15_gram2567_run24_eq)))

def box17503_15_gram2567 : Tree 11 := .close 26 0x809490626032321021a4429392313240213093a842989184a9434381923184a082a042a032a093a8a28540a1a981a381a08182a0
private theorem box17503_15_gram2567_checked : box17503_15_gram2567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2566_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2567_run (by decide +kernel)

private def box17503_15_gram2568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2566_right.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8a285918484a140a1a981a381a04182a0))).map Grid.toRows)
private def box17503_15_gram2568_run0 : Option (Grid 11) := box17503_15_gram2568_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2568_run0_eq : (box17503_15_gram2566_right.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8a285918484a140a1a981a381a04182a0)) = box17503_15_gram2568_run0 := by decide +kernel

private def box17503_15_gram2568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2568_run0.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8))).map Grid.toRows)
private def box17503_15_gram2568_run8 : Option (Grid 11) := box17503_15_gram2568_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2568_run8_eq : (box17503_15_gram2568_run0.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8)) = box17503_15_gram2568_run8 := by decide +kernel

private def box17503_15_gram2568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2568_run8.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298))).map Grid.toRows)
private def box17503_15_gram2568_run16 : Option (Grid 11) := box17503_15_gram2568_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2568_run16_eq : (box17503_15_gram2568_run8.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298)) = box17503_15_gram2568_run16 := by decide +kernel

private def box17503_15_gram2568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2568_run16.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a4429332402130))).map Grid.toRows)
private def box17503_15_gram2568_run24 : Option (Grid 11) := box17503_15_gram2568_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2568_run24_eq : (box17503_15_gram2568_run16.bind (run row17503Orientation.signs 8 0x934242a1923143212130321021a4429332402130)) = box17503_15_gram2568_run24 := by decide +kernel

private def box17503_15_gram2568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2568_run24.bind (run row17503Orientation.signs 2 0x934242a1))).map Grid.toRows)
private def box17503_15_gram2568_run32 : Option (Grid 11) := box17503_15_gram2568_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2568_run32_eq : (box17503_15_gram2568_run24.bind (run row17503Orientation.signs 2 0x934242a1)) = box17503_15_gram2568_run32 := by decide +kernel

private theorem box17503_15_gram2568_run : box17503_15_gram2566_right.bind (run row17503Orientation.signs 34 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8a285918484a140a1a981a381a04182a0) = box17503_15_gram2568_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8a285918484a140a1a981a381a04182a0 box17503_15_gram2568_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8 box17503_15_gram2568_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298 box17503_15_gram2568_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x934242a1923143212130321021a4429332402130 box17503_15_gram2568_run24_eq (box17503_15_gram2568_run32_eq))))

def box17503_15_gram2568 : Tree 11 := .close 34 0x934242a1923143212130321021a442933240213092a84298a28582a042a0324093a84298a285a9434381923182a042a032a093a8a285918484a140a1a981a381a04182a0
private theorem box17503_15_gram2568_checked : box17503_15_gram2568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2566_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2568_run (by decide +kernel)

def box17503_15_gram2566 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8918484a1a0818031 1 10 (158120333435148) box17503_15_gram2567 box17503_15_gram2568
private theorem box17503_15_gram2566_checked : box17503_15_gram2566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2564_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2566_run box17503_15_gram2566_left_eq box17503_15_gram2566_right_eq box17503_15_gram2567_checked box17503_15_gram2568_checked

def box17503_15_gram2564 : Tree 11 := .split 0 0x0 1 8 (141423225660397) box17503_15_gram2565 box17503_15_gram2566
private theorem box17503_15_gram2564_checked : box17503_15_gram2564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2563_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2564_run box17503_15_gram2564_left_eq box17503_15_gram2564_right_eq box17503_15_gram2565_checked box17503_15_gram2566_checked

private def box17503_15_gram2569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2563_right.bind (run row17503Orientation.signs 5 0x918484a0a28540a1a081))).map Grid.toRows)
private def box17503_15_gram2569_run0 : Option (Grid 11) := box17503_15_gram2569_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2569_run0_eq : (box17503_15_gram2563_right.bind (run row17503Orientation.signs 5 0x918484a0a28540a1a081)) = box17503_15_gram2569_run0 := by decide +kernel

private theorem box17503_15_gram2569_run : box17503_15_gram2563_right.bind (run row17503Orientation.signs 5 0x918484a0a28540a1a081) = box17503_15_gram2569_run0 :=
  box17503_15_gram2569_run0_eq

private def box17503_15_gram2569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2569_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2569_left : Option (Grid 11) := box17503_15_gram2569_leftRows.map Grid.ofRows
private theorem box17503_15_gram2569_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2569_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2569_left := by decide +kernel

private def box17503_15_gram2569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2569_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2569_right : Option (Grid 11) := box17503_15_gram2569_rightRows.map Grid.ofRows
private theorem box17503_15_gram2569_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2569_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2569_right := by decide +kernel

private def box17503_15_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2569_left.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a380431095a851a850a840a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram2570_run0 : Option (Grid 11) := box17503_15_gram2570_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2570_run0_eq : (box17503_15_gram2569_left.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a380431095a851a850a840a1a981a381a0818031)) = box17503_15_gram2570_run0 := by decide +kernel

private def box17503_15_gram2570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2570_run0.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a3804310))).map Grid.toRows)
private def box17503_15_gram2570_run8 : Option (Grid 11) := box17503_15_gram2570_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2570_run8_eq : (box17503_15_gram2570_run0.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a3804310)) = box17503_15_gram2570_run8 := by decide +kernel

private def box17503_15_gram2570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2570_run8.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a4605421936592958192312130321093a89184))).map Grid.toRows)
private def box17503_15_gram2570_run16 : Option (Grid 11) := box17503_15_gram2570_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2570_run16_eq : (box17503_15_gram2570_run8.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a4605421936592958192312130321093a89184)) = box17503_15_gram2570_run16 := by decide +kernel

private def box17503_15_gram2570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2570_run16.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a46054))).map Grid.toRows)
private def box17503_15_gram2570_run24 : Option (Grid 11) := box17503_15_gram2570_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2570_run24_eq : (box17503_15_gram2570_run16.bind (run row17503Orientation.signs 8 0x95619521213061203210619851a46054)) = box17503_15_gram2570_run24 := by decide +kernel

private theorem box17503_15_gram2570_run : box17503_15_gram2569_left.bind (run row17503Orientation.signs 32 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a380431095a851a850a840a1a981a381a0818031) = box17503_15_gram2570_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a380431095a851a850a840a1a981a381a0818031 box17503_15_gram2570_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a3804310 box17503_15_gram2570_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x95619521213061203210619851a4605421936592958192312130321093a89184 box17503_15_gram2570_run16_eq (box17503_15_gram2570_run24_eq)))

def box17503_15_gram2570 : Tree 11 := .close 32 0x95619521213061203210619851a4605421936592958192312130321093a89184a9439381438184a054a021a0a380431095a851a850a840a1a981a381a0818031
private theorem box17503_15_gram2570_checked : box17503_15_gram2570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2569_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2570_run (by decide +kernel)

private def box17503_15_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2569_right.bind (run row17503Orientation.signs 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a093a851a850a8a981a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2571_run0 : Option (Grid 11) := box17503_15_gram2571_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2571_run0_eq : (box17503_15_gram2569_right.bind (run row17503Orientation.signs 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a093a851a850a8a981a3814381a0818031)) = box17503_15_gram2571_run0 := by decide +kernel

private def box17503_15_gram2571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2571_run0.bind (run row17503Orientation.signs 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a0))).map Grid.toRows)
private def box17503_15_gram2571_run8 : Option (Grid 11) := box17503_15_gram2571_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2571_run8_eq : (box17503_15_gram2571_run0.bind (run row17503Orientation.signs 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a0)) = box17503_15_gram2571_run8 := by decide +kernel

private def box17503_15_gram2571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2571_run8.bind (run row17503Orientation.signs 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a8))).map Grid.toRows)
private def box17503_15_gram2571_run16 : Option (Grid 11) := box17503_15_gram2571_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2571_run16_eq : (box17503_15_gram2571_run8.bind (run row17503Orientation.signs 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a8)) = box17503_15_gram2571_run16 := by decide +kernel

private def box17503_15_gram2571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2571_run16.bind (run row17503Orientation.signs 8 0x43104098906260329231213032102193))).map Grid.toRows)
private def box17503_15_gram2571_run24 : Option (Grid 11) := box17503_15_gram2571_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2571_run24_eq : (box17503_15_gram2571_run16.bind (run row17503Orientation.signs 8 0x43104098906260329231213032102193)) = box17503_15_gram2571_run24 := by decide +kernel

private theorem box17503_15_gram2571_run : box17503_15_gram2569_right.bind (run row17503Orientation.signs 32 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a093a851a850a8a981a3814381a0818031) = box17503_15_gram2571_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a093a851a850a8a981a3814381a0818031 box17503_15_gram2571_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a0 box17503_15_gram2571_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a8 box17503_15_gram2571_run16_eq (box17503_15_gram2571_run24_eq)))

def box17503_15_gram2571 : Tree 11 := .close 32 0x4310409890626032923121303210219332a0a251213032a0a2512130321093a851a49184a9434381403184a054a021a093a851a850a8a981a3814381a0818031
private theorem box17503_15_gram2571_checked : box17503_15_gram2571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2569_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2571_run (by decide +kernel)

def box17503_15_gram2569 : Tree 11 := .split 5 0x918484a0a28540a1a081 1 8 (141423225660397) box17503_15_gram2570 box17503_15_gram2571
private theorem box17503_15_gram2569_checked : box17503_15_gram2569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2563_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2569_run box17503_15_gram2569_left_eq box17503_15_gram2569_right_eq box17503_15_gram2570_checked box17503_15_gram2571_checked

def box17503_15_gram2563 : Tree 11 := .split 1 0x51a4 8 10 (-16915968338578) box17503_15_gram2564 box17503_15_gram2569
private theorem box17503_15_gram2563_checked : box17503_15_gram2563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2562_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2563_run box17503_15_gram2563_left_eq box17503_15_gram2563_right_eq box17503_15_gram2564_checked box17503_15_gram2569_checked

private def box17503_15_gram2572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2562_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram2572_run0 : Option (Grid 11) := box17503_15_gram2572_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2572_run0_eq : (box17503_15_gram2562_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram2572_run0 := by decide +kernel

private theorem box17503_15_gram2572_run : box17503_15_gram2562_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram2572_run0 :=
  box17503_15_gram2572_run0_eq

private def box17503_15_gram2572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2572_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2572_left : Option (Grid 11) := box17503_15_gram2572_leftRows.map Grid.ofRows
private theorem box17503_15_gram2572_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2572_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2572_left := by decide +kernel

private def box17503_15_gram2572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2572_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2572_right : Option (Grid 11) := box17503_15_gram2572_rightRows.map Grid.ofRows
private theorem box17503_15_gram2572_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2572_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2572_right := by decide +kernel

private def box17503_15_gram2573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2572_left.bind (run row17503Orientation.signs 2 0x51a495a8))).map Grid.toRows)
private def box17503_15_gram2573_run0 : Option (Grid 11) := box17503_15_gram2573_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2573_run0_eq : (box17503_15_gram2572_left.bind (run row17503Orientation.signs 2 0x51a495a8)) = box17503_15_gram2573_run0 := by decide +kernel

private theorem box17503_15_gram2573_run : box17503_15_gram2572_left.bind (run row17503Orientation.signs 2 0x51a495a8) = box17503_15_gram2573_run0 :=
  box17503_15_gram2573_run0_eq

private def box17503_15_gram2573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2573_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2573_left : Option (Grid 11) := box17503_15_gram2573_leftRows.map Grid.ofRows
private theorem box17503_15_gram2573_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2573_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2573_left := by decide +kernel

private def box17503_15_gram2573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2573_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2573_right : Option (Grid 11) := box17503_15_gram2573_rightRows.map Grid.ofRows
private theorem box17503_15_gram2573_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2573_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2573_right := by decide +kernel

private def box17503_15_gram2574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2573_left.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a250431050a89184908484a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2574_run0 : Option (Grid 11) := box17503_15_gram2574_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run0_eq : (box17503_15_gram2573_left.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a250431050a89184908484a140a1a381a0818031)) = box17503_15_gram2574_run0 := by decide +kernel

private def box17503_15_gram2574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a2504310))).map Grid.toRows)
private def box17503_15_gram2574_run8 : Option (Grid 11) := box17503_15_gram2574_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run8_eq : (box17503_15_gram2574_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a2504310)) = box17503_15_gram2574_run8 := by decide +kernel

private def box17503_15_gram2574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a981))).map Grid.toRows)
private def box17503_15_gram2574_run16 : Option (Grid 11) := box17503_15_gram2574_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run16_eq : (box17503_15_gram2574_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a981)) = box17503_15_gram2574_run16 := by decide +kernel

private def box17503_15_gram2574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a0))).map Grid.toRows)
private def box17503_15_gram2574_run24 : Option (Grid 11) := box17503_15_gram2574_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run24_eq : (box17503_15_gram2574_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a0)) = box17503_15_gram2574_run24 := by decide +kernel

private def box17503_15_gram2574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580))).map Grid.toRows)
private def box17503_15_gram2574_run32 : Option (Grid 11) := box17503_15_gram2574_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run32_eq : (box17503_15_gram2574_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580)) = box17503_15_gram2574_run32 := by decide +kernel

private def box17503_15_gram2574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run32.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a8))).map Grid.toRows)
private def box17503_15_gram2574_run40 : Option (Grid 11) := box17503_15_gram2574_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run40_eq : (box17503_15_gram2574_run32.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a8)) = box17503_15_gram2574_run40 := by decide +kernel

private def box17503_15_gram2574_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run40.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a0))).map Grid.toRows)
private def box17503_15_gram2574_run48 : Option (Grid 11) := box17503_15_gram2574_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run48_eq : (box17503_15_gram2574_run40.bind (run row17503Orientation.signs 8 0xa941a921918021303210a28591a421a4a29342939052a941923182a0)) = box17503_15_gram2574_run48 := by decide +kernel

private def box17503_15_gram2574_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2574_run48.bind (run row17503Orientation.signs 6 0xa941a921918021303210a285))).map Grid.toRows)
private def box17503_15_gram2574_run56 : Option (Grid 11) := box17503_15_gram2574_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2574_run56_eq : (box17503_15_gram2574_run48.bind (run row17503Orientation.signs 6 0xa941a921918021303210a285)) = box17503_15_gram2574_run56 := by decide +kernel

private theorem box17503_15_gram2574_run : box17503_15_gram2573_left.bind (run row17503Orientation.signs 62 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a250431050a89184908484a140a1a381a0818031) = box17503_15_gram2574_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a250431050a89184908484a140a1a381a0818031 box17503_15_gram2574_run0_eq (run_from_eq row17503Orientation.signs 8 46 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a2504310 box17503_15_gram2574_run8_eq (run_from_eq row17503Orientation.signs 8 38 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a981 box17503_15_gram2574_run16_eq (run_from_eq row17503Orientation.signs 8 30 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a0 box17503_15_gram2574_run24_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580 box17503_15_gram2574_run32_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a8 box17503_15_gram2574_run40_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a921918021303210a28591a421a4a29342939052a941923182a0 box17503_15_gram2574_run48_eq (box17503_15_gram2574_run56_eq)))))))

def box17503_15_gram2574 : Tree 11 := .close 62 0xa941a921918021303210a28591a421a4a29342939052a941923182a042a032a0a98095809180431093a890a84298a28591a49052923182a0a9809580a9402130a285905290819231403182a032a09580213093a8a2859184a943a98193814381908184a082a032a0a250431050a89184908484a140a1a381a0818031
private theorem box17503_15_gram2574_checked : box17503_15_gram2574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2573_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2574_run (by decide +kernel)

private def box17503_15_gram2575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2573_right.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a98193814381a25151a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2575_run0 : Option (Grid 11) := box17503_15_gram2575_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2575_run0_eq : (box17503_15_gram2573_right.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a98193814381a25151a8918484a1a381a0818031)) = box17503_15_gram2575_run0 := by decide +kernel

private def box17503_15_gram2575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2575_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a9819381))).map Grid.toRows)
private def box17503_15_gram2575_run8 : Option (Grid 11) := box17503_15_gram2575_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2575_run8_eq : (box17503_15_gram2575_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a9819381)) = box17503_15_gram2575_run8 := by decide +kernel

private def box17503_15_gram2575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2575_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2575_run16 : Option (Grid 11) := box17503_15_gram2575_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2575_run16_eq : (box17503_15_gram2575_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a285)) = box17503_15_gram2575_run16 := by decide +kernel

private def box17503_15_gram2575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2575_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0))).map Grid.toRows)
private def box17503_15_gram2575_run24 : Option (Grid 11) := box17503_15_gram2575_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2575_run24_eq : (box17503_15_gram2575_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28592a382a032a8a28582a0)) = box17503_15_gram2575_run24 := by decide +kernel

private theorem box17503_15_gram2575_run : box17503_15_gram2573_right.bind (run row17503Orientation.signs 32 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a98193814381a25151a8918484a1a381a0818031) = box17503_15_gram2575_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a98193814381a25151a8918484a1a381a0818031 box17503_15_gram2575_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a9819381 box17503_15_gram2575_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a285 box17503_15_gram2575_run16_eq (box17503_15_gram2575_run24_eq)))

private def box17503_15_gram2575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2575_run24 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2575_left : Option (Grid 11) := box17503_15_gram2575_leftRows.map Grid.ofRows
private theorem box17503_15_gram2575_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2575_run24 0 0 1 10 (170398973878328) false = box17503_15_gram2575_left := by decide +kernel

private def box17503_15_gram2575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2575_run24 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2575_right : Option (Grid 11) := box17503_15_gram2575_rightRows.map Grid.ofRows
private theorem box17503_15_gram2575_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2575_run24 0 0 1 10 (170398973878328) true = box17503_15_gram2575_right := by decide +kernel

private def box17503_15_gram2576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2575_left.bind (run row17503Orientation.signs 8 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a053a851a850a884a150a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2576_run0 : Option (Grid 11) := box17503_15_gram2576_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2576_run0_eq : (box17503_15_gram2575_left.bind (run row17503Orientation.signs 8 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a053a851a850a884a150a140a1a381a081)) = box17503_15_gram2576_run0 := by decide +kernel

private def box17503_15_gram2576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2576_run0.bind (run row17503Orientation.signs 8 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a0))).map Grid.toRows)
private def box17503_15_gram2576_run8 : Option (Grid 11) := box17503_15_gram2576_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2576_run8_eq : (box17503_15_gram2576_run0.bind (run row17503Orientation.signs 8 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a0)) = box17503_15_gram2576_run8 := by decide +kernel

private def box17503_15_gram2576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2576_run8.bind (run row17503Orientation.signs 8 0x8410409890529580954092a85092905282a0))).map Grid.toRows)
private def box17503_15_gram2576_run16 : Option (Grid 11) := box17503_15_gram2576_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2576_run16_eq : (box17503_15_gram2576_run8.bind (run row17503Orientation.signs 8 0x8410409890529580954092a85092905282a0)) = box17503_15_gram2576_run16 := by decide +kernel

private def box17503_15_gram2576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2576_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_15_gram2576_run24 : Option (Grid 11) := box17503_15_gram2576_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2576_run24_eq : (box17503_15_gram2576_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_15_gram2576_run24 := by decide +kernel

private theorem box17503_15_gram2576_run : box17503_15_gram2575_left.bind (run row17503Orientation.signs 25 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a053a851a850a884a150a140a1a381a081) = box17503_15_gram2576_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a053a851a850a884a150a140a1a381a081 box17503_15_gram2576_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a0 box17503_15_gram2576_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8410409890529580954092a85092905282a0 box17503_15_gram2576_run16_eq (box17503_15_gram2576_run24_eq)))

def box17503_15_gram2576 : Tree 11 := .close 25 0x8410409890529580954092a85092905282a092a890a8a285a943954354a1438182a053a851a850a884a150a140a1a381a081
private theorem box17503_15_gram2576_checked : box17503_15_gram2576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2575_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2576_run (by decide +kernel)

private def box17503_15_gram2577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2575_right.bind (run row17503Orientation.signs 8 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a28551a4a94384a150a140a1a381a04182a0))).map Grid.toRows)
private def box17503_15_gram2577_run0 : Option (Grid 11) := box17503_15_gram2577_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2577_run0_eq : (box17503_15_gram2575_right.bind (run row17503Orientation.signs 8 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a28551a4a94384a150a140a1a381a04182a0)) = box17503_15_gram2577_run0 := by decide +kernel

private def box17503_15_gram2577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2577_run0.bind (run row17503Orientation.signs 8 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a285))).map Grid.toRows)
private def box17503_15_gram2577_run8 : Option (Grid 11) := box17503_15_gram2577_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2577_run8_eq : (box17503_15_gram2577_run0.bind (run row17503Orientation.signs 8 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a285)) = box17503_15_gram2577_run8 := by decide +kernel

private def box17503_15_gram2577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2577_run8.bind (run row17503Orientation.signs 8 0x4310409890529580954092a890a8a285a94350929052))).map Grid.toRows)
private def box17503_15_gram2577_run16 : Option (Grid 11) := box17503_15_gram2577_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2577_run16_eq : (box17503_15_gram2577_run8.bind (run row17503Orientation.signs 8 0x4310409890529580954092a890a8a285a94350929052)) = box17503_15_gram2577_run16 := by decide +kernel

private def box17503_15_gram2577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2577_run16.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_15_gram2577_run24 : Option (Grid 11) := box17503_15_gram2577_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2577_run24_eq : (box17503_15_gram2577_run16.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_15_gram2577_run24 := by decide +kernel

private theorem box17503_15_gram2577_run : box17503_15_gram2575_right.bind (run row17503Orientation.signs 27 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a28551a4a94384a150a140a1a381a04182a0) = box17503_15_gram2577_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a28551a4a94384a150a140a1a381a04182a0 box17503_15_gram2577_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a285 box17503_15_gram2577_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4310409890529580954092a890a8a285a94350929052 box17503_15_gram2577_run16_eq (box17503_15_gram2577_run24_eq)))

def box17503_15_gram2577 : Tree 11 := .close 27 0x4310409890529580954092a890a8a285a9435092905254a1438182a0958092a890a850a8a28551a4a94384a150a140a1a381a04182a0
private theorem box17503_15_gram2577_checked : box17503_15_gram2577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2575_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2577_run (by decide +kernel)

def box17503_15_gram2575 : Tree 11 := .split 32 0xa28582a0a28592a382a032a8a28582a0a28582a0a28551a482a0a28582a0a28582a0a28582a093a8a94354a1a98193814381a25151a8918484a1a381a0818031 1 10 (170398973878328) box17503_15_gram2576 box17503_15_gram2577
private theorem box17503_15_gram2575_checked : box17503_15_gram2575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2573_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2575_run box17503_15_gram2575_left_eq box17503_15_gram2575_right_eq box17503_15_gram2576_checked box17503_15_gram2577_checked

def box17503_15_gram2573 : Tree 11 := .split 2 0x51a495a8 1 8 (141423225660397) box17503_15_gram2574 box17503_15_gram2575
private theorem box17503_15_gram2573_checked : box17503_15_gram2573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2572_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2573_run box17503_15_gram2573_left_eq box17503_15_gram2573_right_eq box17503_15_gram2574_checked box17503_15_gram2575_checked

private def box17503_15_gram2578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2572_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a151a4918453a851a887a5a28584a1a081))).map Grid.toRows)
private def box17503_15_gram2578_run0 : Option (Grid 11) := box17503_15_gram2578_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2578_run0_eq : (box17503_15_gram2572_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a151a4918453a851a887a5a28584a1a081)) = box17503_15_gram2578_run0 := by decide +kernel

private def box17503_15_gram2578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2578_run0.bind (run row17503Orientation.signs 5 0x51a454a1a25151a454a1))).map Grid.toRows)
private def box17503_15_gram2578_run8 : Option (Grid 11) := box17503_15_gram2578_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2578_run8_eq : (box17503_15_gram2578_run0.bind (run row17503Orientation.signs 5 0x51a454a1a25151a454a1)) = box17503_15_gram2578_run8 := by decide +kernel

private theorem box17503_15_gram2578_run : box17503_15_gram2572_right.bind (run row17503Orientation.signs 13 0x51a454a1a25151a454a151a4918453a851a887a5a28584a1a081) = box17503_15_gram2578_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x51a454a1a25151a454a151a4918453a851a887a5a28584a1a081 box17503_15_gram2578_run0_eq (box17503_15_gram2578_run8_eq)

private def box17503_15_gram2578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2578_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2578_left : Option (Grid 11) := box17503_15_gram2578_leftRows.map Grid.ofRows
private theorem box17503_15_gram2578_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2578_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2578_left := by decide +kernel

private def box17503_15_gram2578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2578_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2578_right : Option (Grid 11) := box17503_15_gram2578_rightRows.map Grid.ofRows
private theorem box17503_15_gram2578_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2578_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2578_right := by decide +kernel

private def box17503_15_gram2579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2578_left.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a850a832859184a0814081a251803182a0))).map Grid.toRows)
private def box17503_15_gram2579_run0 : Option (Grid 11) := box17503_15_gram2579_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2579_run0_eq : (box17503_15_gram2578_left.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a850a832859184a0814081a251803182a0)) = box17503_15_gram2579_run0 := by decide +kernel

private def box17503_15_gram2579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2579_run0.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a8))).map Grid.toRows)
private def box17503_15_gram2579_run8 : Option (Grid 11) := box17503_15_gram2579_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2579_run8_eq : (box17503_15_gram2579_run0.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a8)) = box17503_15_gram2579_run8 := by decide +kernel

private def box17503_15_gram2579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2579_run8.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081))).map Grid.toRows)
private def box17503_15_gram2579_run16 : Option (Grid 11) := box17503_15_gram2579_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2579_run16_eq : (box17503_15_gram2579_run8.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081)) = box17503_15_gram2579_run16 := by decide +kernel

private def box17503_15_gram2579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2579_run16.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a8))).map Grid.toRows)
private def box17503_15_gram2579_run24 : Option (Grid 11) := box17503_15_gram2579_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2579_run24_eq : (box17503_15_gram2579_run16.bind (run row17503Orientation.signs 8 0x90626054659295819231403154a032a02130431093a8)) = box17503_15_gram2579_run24 := by decide +kernel

private def box17503_15_gram2579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2579_run24.bind (run row17503Orientation.signs 3 0x906260546592))).map Grid.toRows)
private def box17503_15_gram2579_run32 : Option (Grid 11) := box17503_15_gram2579_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2579_run32_eq : (box17503_15_gram2579_run24.bind (run row17503Orientation.signs 3 0x906260546592)) = box17503_15_gram2579_run32 := by decide +kernel

private theorem box17503_15_gram2579_run : box17503_15_gram2578_left.bind (run row17503Orientation.signs 35 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a850a832859184a0814081a251803182a0) = box17503_15_gram2579_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a850a832859184a0814081a251803182a0 box17503_15_gram2579_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a8 box17503_15_gram2579_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081 box17503_15_gram2579_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x90626054659295819231403154a032a02130431093a8 box17503_15_gram2579_run24_eq (box17503_15_gram2579_run32_eq))))

def box17503_15_gram2579 : Tree 11 := .close 35 0x90626054659295819231403154a032a02130431093a890a851a49184a943a981938143814081a25184a054a032a021a0a380431095a850a832859184a0814081a251803182a0
private theorem box17503_15_gram2579_checked : box17503_15_gram2579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2578_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2579_run (by decide +kernel)

private def box17503_15_gram2580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2578_right.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a851a887a3a981a3814381a081a2518031))).map Grid.toRows)
private def box17503_15_gram2580_run0 : Option (Grid 11) := box17503_15_gram2580_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2580_run0_eq : (box17503_15_gram2578_right.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a851a887a3a981a3814381a081a2518031)) = box17503_15_gram2580_run0 := by decide +kernel

private def box17503_15_gram2580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2580_run0.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a8))).map Grid.toRows)
private def box17503_15_gram2580_run8 : Option (Grid 11) := box17503_15_gram2580_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2580_run8_eq : (box17503_15_gram2580_run0.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a8)) = box17503_15_gram2580_run8 := by decide +kernel

private def box17503_15_gram2580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2580_run8.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a251213032a0a251213051a454a132a0))).map Grid.toRows)
private def box17503_15_gram2580_run16 : Option (Grid 11) := box17503_15_gram2580_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2580_run16_eq : (box17503_15_gram2580_run8.bind (run row17503Orientation.signs 8 0x32a0a251213032a0a251213032a0a251213051a454a132a0)) = box17503_15_gram2580_run16 := by decide +kernel

private def box17503_15_gram2580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2580_run16.bind (run row17503Orientation.signs 4 0x32a0a251213032a0))).map Grid.toRows)
private def box17503_15_gram2580_run24 : Option (Grid 11) := box17503_15_gram2580_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2580_run24_eq : (box17503_15_gram2580_run16.bind (run row17503Orientation.signs 4 0x32a0a251213032a0)) = box17503_15_gram2580_run24 := by decide +kernel

private theorem box17503_15_gram2580_run : box17503_15_gram2578_right.bind (run row17503Orientation.signs 28 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a851a887a3a981a3814381a081a2518031) = box17503_15_gram2580_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a851a887a3a981a3814381a081a2518031 box17503_15_gram2580_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a8 box17503_15_gram2580_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x32a0a251213032a0a251213032a0a251213051a454a132a0 box17503_15_gram2580_run16_eq (box17503_15_gram2580_run24_eq)))

private def box17503_15_gram2580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2580_run24 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2580_left : Option (Grid 11) := box17503_15_gram2580_leftRows.map Grid.ofRows
private theorem box17503_15_gram2580_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2580_run24 0 0 1 10 (170398973878328) false = box17503_15_gram2580_left := by decide +kernel

private def box17503_15_gram2580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2580_run24 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2580_right : Option (Grid 11) := box17503_15_gram2580_rightRows.map Grid.ofRows
private theorem box17503_15_gram2580_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2580_run24 0 0 1 10 (170398973878328) true = box17503_15_gram2580_right := by decide +kernel

private def box17503_15_gram2581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2580_left.bind (run row17503Orientation.signs 8 0x809490629231605454a16571645075a851a850a851a4918487a384a154a140a1a381a08165716120))).map Grid.toRows)
private def box17503_15_gram2581_run0 : Option (Grid 11) := box17503_15_gram2581_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2581_run0_eq : (box17503_15_gram2580_left.bind (run row17503Orientation.signs 8 0x809490629231605454a16571645075a851a850a851a4918487a384a154a140a1a381a08165716120)) = box17503_15_gram2581_run0 := by decide +kernel

private def box17503_15_gram2581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2581_run0.bind (run row17503Orientation.signs 8 0x809490629231605454a16571645075a851a850a851a49184))).map Grid.toRows)
private def box17503_15_gram2581_run8 : Option (Grid 11) := box17503_15_gram2581_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2581_run8_eq : (box17503_15_gram2581_run0.bind (run row17503Orientation.signs 8 0x809490629231605454a16571645075a851a850a851a49184)) = box17503_15_gram2581_run8 := by decide +kernel

private def box17503_15_gram2581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2581_run8.bind (run row17503Orientation.signs 4 0x8094906292316054))).map Grid.toRows)
private def box17503_15_gram2581_run16 : Option (Grid 11) := box17503_15_gram2581_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2581_run16_eq : (box17503_15_gram2581_run8.bind (run row17503Orientation.signs 4 0x8094906292316054)) = box17503_15_gram2581_run16 := by decide +kernel

private theorem box17503_15_gram2581_run : box17503_15_gram2580_left.bind (run row17503Orientation.signs 20 0x809490629231605454a16571645075a851a850a851a4918487a384a154a140a1a381a08165716120) = box17503_15_gram2581_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490629231605454a16571645075a851a850a851a4918487a384a154a140a1a381a08165716120 box17503_15_gram2581_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490629231605454a16571645075a851a850a851a49184 box17503_15_gram2581_run8_eq (box17503_15_gram2581_run16_eq))

def box17503_15_gram2581 : Tree 11 := .close 20 0x809490629231605454a16571645075a851a850a851a4918487a384a154a140a1a381a08165716120
private theorem box17503_15_gram2581_checked : box17503_15_gram2581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2580_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2581_run (by decide +kernel)

private def box17503_15_gram2582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2580_right.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a154a140a1a3816571a251a04121306120))).map Grid.toRows)
private def box17503_15_gram2582_run0 : Option (Grid 11) := box17503_15_gram2582_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2582_run0_eq : (box17503_15_gram2580_right.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a154a140a1a3816571a251a04121306120)) = box17503_15_gram2582_run0 := by decide +kernel

private def box17503_15_gram2582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2582_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a1))).map Grid.toRows)
private def box17503_15_gram2582_run8 : Option (Grid 11) := box17503_15_gram2582_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2582_run8_eq : (box17503_15_gram2582_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a1)) = box17503_15_gram2582_run8 := by decide +kernel

private def box17503_15_gram2582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2582_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a8))).map Grid.toRows)
private def box17503_15_gram2582_run16 : Option (Grid 11) := box17503_15_gram2582_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2582_run16_eq : (box17503_15_gram2582_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a8)) = box17503_15_gram2582_run16 := by decide +kernel

private def box17503_15_gram2582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2582_run16.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a14381))).map Grid.toRows)
private def box17503_15_gram2582_run24 : Option (Grid 11) := box17503_15_gram2582_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2582_run24_eq : (box17503_15_gram2582_run16.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a150a14381)) = box17503_15_gram2582_run24 := by decide +kernel

private def box17503_15_gram2582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2582_run24.bind (run row17503Orientation.signs 3 0x906292312130))).map Grid.toRows)
private def box17503_15_gram2582_run32 : Option (Grid 11) := box17503_15_gram2582_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2582_run32_eq : (box17503_15_gram2582_run24.bind (run row17503Orientation.signs 3 0x906292312130)) = box17503_15_gram2582_run32 := by decide +kernel

private theorem box17503_15_gram2582_run : box17503_15_gram2580_right.bind (run row17503Orientation.signs 35 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a154a140a1a3816571a251a04121306120) = box17503_15_gram2582_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a154a140a1a3816571a251a04121306120 box17503_15_gram2582_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a1 box17503_15_gram2582_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a8 box17503_15_gram2582_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x906292312130321090a860542193a94354a150a14381 box17503_15_gram2582_run24_eq (box17503_15_gram2582_run32_eq))))

def box17503_15_gram2582 : Tree 11 := .close 35 0x906292312130321090a860542193a94354a150a143816571405132a064506120431075a893a851a850a851a450a4918487a3a94384a154a140a1a3816571a251a04121306120
private theorem box17503_15_gram2582_checked : box17503_15_gram2582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2580_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2582_run (by decide +kernel)

def box17503_15_gram2580 : Tree 11 := .split 28 0x32a0a251213032a0a251213032a0a251213051a454a132a0a251213051a454a1328582a075a893a851a887a3a981a3814381a081a2518031 1 10 (170398973878328) box17503_15_gram2581 box17503_15_gram2582
private theorem box17503_15_gram2580_checked : box17503_15_gram2580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2578_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2580_run box17503_15_gram2580_left_eq box17503_15_gram2580_right_eq box17503_15_gram2581_checked box17503_15_gram2582_checked

def box17503_15_gram2578 : Tree 11 := .split 13 0x51a454a1a25151a454a151a4918453a851a887a5a28584a1a081 1 8 (141423225660397) box17503_15_gram2579 box17503_15_gram2580
private theorem box17503_15_gram2578_checked : box17503_15_gram2578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2572_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2578_run box17503_15_gram2578_left_eq box17503_15_gram2578_right_eq box17503_15_gram2579_checked box17503_15_gram2580_checked

def box17503_15_gram2572 : Tree 11 := .split 1 0xa041 8 10 (-16915968338578) box17503_15_gram2573 box17503_15_gram2578
private theorem box17503_15_gram2572_checked : box17503_15_gram2572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2562_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2572_run box17503_15_gram2572_left_eq box17503_15_gram2572_right_eq box17503_15_gram2573_checked box17503_15_gram2578_checked

def box17503_15_gram2562 : Tree 11 := .split 5 0x90319381918484a18031 1 10 (164259653656738) box17503_15_gram2563 box17503_15_gram2572
private theorem box17503_15_gram2562_checked : box17503_15_gram2562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2556_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2562_run box17503_15_gram2562_left_eq box17503_15_gram2562_right_eq box17503_15_gram2563_checked box17503_15_gram2572_checked

def box17503_15_gram2556 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram2557 box17503_15_gram2562
theorem box17503_15_gram2556_checked : box17503_15_gram2556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2530_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2556_run box17503_15_gram2556_left_eq box17503_15_gram2556_right_eq box17503_15_gram2557_checked box17503_15_gram2562_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
