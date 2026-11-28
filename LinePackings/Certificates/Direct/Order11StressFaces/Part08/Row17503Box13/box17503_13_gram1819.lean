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
private def box17503_13_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1803_right.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_13_gram1819_run0 : Option (Grid 11) := box17503_13_gram1819_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1819_run0_eq : (box17503_13_gram1803_right.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_13_gram1819_run0 := by decide +kernel

private theorem box17503_13_gram1819_run : box17503_13_gram1803_right.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_13_gram1819_run0 :=
  box17503_13_gram1819_run0_eq

private def box17503_13_gram1819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1819_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1819_left : Option (Grid 11) := box17503_13_gram1819_leftRows.map Grid.ofRows
private theorem box17503_13_gram1819_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1819_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1819_left := by decide +kernel

private def box17503_13_gram1819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1819_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1819_right : Option (Grid 11) := box17503_13_gram1819_rightRows.map Grid.ofRows
private theorem box17503_13_gram1819_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1819_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1819_right := by decide +kernel

private theorem box17503_13_gram1820_run : box17503_13_gram1819_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1819_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1819_left

private def box17503_13_gram1820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1819_left 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1820_left : Option (Grid 11) := box17503_13_gram1820_leftRows.map Grid.ofRows
private theorem box17503_13_gram1820_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1819_left 0 0 1 8 (164169362333132) false = box17503_13_gram1820_left := by decide +kernel

private def box17503_13_gram1820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1819_left 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1820_right : Option (Grid 11) := box17503_13_gram1820_rightRows.map Grid.ofRows
private theorem box17503_13_gram1820_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1819_left 0 0 1 8 (164169362333132) true = box17503_13_gram1820_right := by decide +kernel

private def box17503_13_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1820_left.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1821_run0 : Option (Grid 11) := box17503_13_gram1821_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1821_run0_eq : (box17503_13_gram1820_left.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a251215053a851a850a8918484a1a381a0818031)) = box17503_13_gram1821_run0 := by decide +kernel

private def box17503_13_gram1821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1821_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a2512150))).map Grid.toRows)
private def box17503_13_gram1821_run8 : Option (Grid 11) := box17503_13_gram1821_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1821_run8_eq : (box17503_13_gram1821_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a2512150)) = box17503_13_gram1821_run8 := by decide +kernel

private def box17503_13_gram1821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1821_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a2859183))).map Grid.toRows)
private def box17503_13_gram1821_run16 : Option (Grid 11) := box17503_13_gram1821_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1821_run16_eq : (box17503_13_gram1821_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a2859183)) = box17503_13_gram1821_run16 := by decide +kernel

private def box17503_13_gram1821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1821_run16.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0))).map Grid.toRows)
private def box17503_13_gram1821_run24 : Option (Grid 11) := box17503_13_gram1821_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1821_run24_eq : (box17503_13_gram1821_run16.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0)) = box17503_13_gram1821_run24 := by decide +kernel

private def box17503_13_gram1821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1821_run24.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a49052))).map Grid.toRows)
private def box17503_13_gram1821_run32 : Option (Grid 11) := box17503_13_gram1821_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1821_run32_eq : (box17503_13_gram1821_run24.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a49052)) = box17503_13_gram1821_run32 := by decide +kernel

private def box17503_13_gram1821_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1821_run32.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a981))).map Grid.toRows)
private def box17503_13_gram1821_run40 : Option (Grid 11) := box17503_13_gram1821_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1821_run40_eq : (box17503_13_gram1821_run32.bind (run row17503Orientation.signs 8 0xa941a921918091a891a4905292a1a981)) = box17503_13_gram1821_run40 := by decide +kernel

private theorem box17503_13_gram1821_run : box17503_13_gram1820_left.bind (run row17503Orientation.signs 48 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a251215053a851a850a8918484a1a381a0818031) = box17503_13_gram1821_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a251215053a851a850a8918484a1a381a0818031 box17503_13_gram1821_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a2512150 box17503_13_gram1821_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a2859183 box17503_13_gram1821_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0 box17503_13_gram1821_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a49052 box17503_13_gram1821_run32_eq (box17503_13_gram1821_run40_eq)))))

def box17503_13_gram1821 : Tree 11 := .close 48 0xa941a921918091a891a4905292a1a9819081903121a0a98095a8a28591a4905282a0a980a285928595439052938182a0a285928591839543938182a0a285918382a0a285938182a054a14381a251215053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram1821_checked : box17503_13_gram1821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1820_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1821_run (by decide +kernel)

private def box17503_13_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1820_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031))).map Grid.toRows)
private def box17503_13_gram1822_run0 : Option (Grid 11) := box17503_13_gram1822_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1822_run0_eq : (box17503_13_gram1820_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031)) = box17503_13_gram1822_run0 := by decide +kernel

private def box17503_13_gram1822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1822_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1822_run8 : Option (Grid 11) := box17503_13_gram1822_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1822_run8_eq : (box17503_13_gram1822_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram1822_run8 := by decide +kernel

private def box17503_13_gram1822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1822_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1822_run16 : Option (Grid 11) := box17503_13_gram1822_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1822_run16_eq : (box17503_13_gram1822_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_13_gram1822_run16 := by decide +kernel

private theorem box17503_13_gram1822_run : box17503_13_gram1820_right.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031) = box17503_13_gram1822_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031 box17503_13_gram1822_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram1822_run8_eq (box17503_13_gram1822_run16_eq))

private def box17503_13_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1822_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1822_left : Option (Grid 11) := box17503_13_gram1822_leftRows.map Grid.ofRows
private theorem box17503_13_gram1822_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1822_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1822_left := by decide +kernel

private def box17503_13_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1822_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1822_right : Option (Grid 11) := box17503_13_gram1822_rightRows.map Grid.ofRows
private theorem box17503_13_gram1822_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1822_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1822_right := by decide +kernel

private def box17503_13_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1822_left.bind (run row17503Orientation.signs 8 0x809440939043905295a893a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1823_run0 : Option (Grid 11) := box17503_13_gram1823_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1823_run0_eq : (box17503_13_gram1822_left.bind (run row17503Orientation.signs 8 0x809440939043905295a893a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081)) = box17503_13_gram1823_run0 := by decide +kernel

private def box17503_13_gram1823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1823_run0.bind (run row17503Orientation.signs 8 0x809440939043905295a893a89285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_13_gram1823_run8 : Option (Grid 11) := box17503_13_gram1823_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1823_run8_eq : (box17503_13_gram1823_run0.bind (run row17503Orientation.signs 8 0x809440939043905295a893a89285a943954354a1a9819381438182a0)) = box17503_13_gram1823_run8 := by decide +kernel

private def box17503_13_gram1823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1823_run8.bind (run row17503Orientation.signs 6 0x809440939043905295a893a8))).map Grid.toRows)
private def box17503_13_gram1823_run16 : Option (Grid 11) := box17503_13_gram1823_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1823_run16_eq : (box17503_13_gram1823_run8.bind (run row17503Orientation.signs 6 0x809440939043905295a893a8)) = box17503_13_gram1823_run16 := by decide +kernel

private theorem box17503_13_gram1823_run : box17503_13_gram1822_left.bind (run row17503Orientation.signs 22 0x809440939043905295a893a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081) = box17503_13_gram1823_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809440939043905295a893a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081 box17503_13_gram1823_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809440939043905295a893a89285a943954354a1a9819381438182a0 box17503_13_gram1823_run8_eq (box17503_13_gram1823_run16_eq))

def box17503_13_gram1823 : Tree 11 := .close 22 0x809440939043905295a893a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081
private theorem box17503_13_gram1823_checked : box17503_13_gram1823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1822_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1823_run (by decide +kernel)

private def box17503_13_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1822_right.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1824_run0 : Option (Grid 11) := box17503_13_gram1824_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1824_run0_eq : (box17503_13_gram1822_right.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941)) = box17503_13_gram1824_run0 := by decide +kernel

private def box17503_13_gram1824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1824_run0.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a943954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_13_gram1824_run8 : Option (Grid 11) := box17503_13_gram1824_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1824_run8_eq : (box17503_13_gram1824_run0.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a943954354a1438182a093a853a8)) = box17503_13_gram1824_run8 := by decide +kernel

private def box17503_13_gram1824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1824_run8.bind (run row17503Orientation.signs 5 0x809440939043905293a8))).map Grid.toRows)
private def box17503_13_gram1824_run16 : Option (Grid 11) := box17503_13_gram1824_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1824_run16_eq : (box17503_13_gram1824_run8.bind (run row17503Orientation.signs 5 0x809440939043905293a8)) = box17503_13_gram1824_run16 := by decide +kernel

private theorem box17503_13_gram1824_run : box17503_13_gram1822_right.bind (run row17503Orientation.signs 21 0x809440939043905293a89285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941) = box17503_13_gram1824_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809440939043905293a89285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941 box17503_13_gram1824_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809440939043905293a89285a943954354a1438182a093a853a8 box17503_13_gram1824_run8_eq (box17503_13_gram1824_run16_eq))

def box17503_13_gram1824 : Tree 11 := .close 21 0x809440939043905293a89285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a941
private theorem box17503_13_gram1824_checked : box17503_13_gram1824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1822_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1824_run (by decide +kernel)

def box17503_13_gram1822 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031 1 10 (144535717181143) box17503_13_gram1823 box17503_13_gram1824
private theorem box17503_13_gram1822_checked : box17503_13_gram1822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1820_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1822_run box17503_13_gram1822_left_eq box17503_13_gram1822_right_eq box17503_13_gram1823_checked box17503_13_gram1824_checked

def box17503_13_gram1820 : Tree 11 := .split 0 0x0 1 8 (164169362333132) box17503_13_gram1821 box17503_13_gram1822
private theorem box17503_13_gram1820_checked : box17503_13_gram1820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1819_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1820_run box17503_13_gram1820_left_eq box17503_13_gram1820_right_eq box17503_13_gram1821_checked box17503_13_gram1822_checked

private def box17503_13_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1819_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_13_gram1825_run0 : Option (Grid 11) := box17503_13_gram1825_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1825_run0_eq : (box17503_13_gram1819_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_13_gram1825_run0 := by decide +kernel

private theorem box17503_13_gram1825_run : box17503_13_gram1819_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_13_gram1825_run0 :=
  box17503_13_gram1825_run0_eq

private def box17503_13_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1825_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1825_left : Option (Grid 11) := box17503_13_gram1825_leftRows.map Grid.ofRows
private theorem box17503_13_gram1825_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1825_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1825_left := by decide +kernel

private def box17503_13_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1825_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1825_right : Option (Grid 11) := box17503_13_gram1825_rightRows.map Grid.ofRows
private theorem box17503_13_gram1825_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1825_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1825_right := by decide +kernel

private def box17503_13_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1825_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a89184918384a1a0818031))).map Grid.toRows)
private def box17503_13_gram1826_run0 : Option (Grid 11) := box17503_13_gram1826_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1826_run0_eq : (box17503_13_gram1825_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a89184918384a1a0818031)) = box17503_13_gram1826_run0 := by decide +kernel

private def box17503_13_gram1826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1826_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1826_run8 : Option (Grid 11) := box17503_13_gram1826_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1826_run8_eq : (box17503_13_gram1826_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram1826_run8 := by decide +kernel

private def box17503_13_gram1826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1826_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram1826_run16 : Option (Grid 11) := box17503_13_gram1826_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1826_run16_eq : (box17503_13_gram1826_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram1826_run16 := by decide +kernel

private theorem box17503_13_gram1826_run : box17503_13_gram1825_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a89184918384a1a0818031) = box17503_13_gram1826_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a89184918384a1a0818031 box17503_13_gram1826_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram1826_run8_eq (box17503_13_gram1826_run16_eq))

private def box17503_13_gram1826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1826_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1826_left : Option (Grid 11) := box17503_13_gram1826_leftRows.map Grid.ofRows
private theorem box17503_13_gram1826_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1826_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1826_left := by decide +kernel

private def box17503_13_gram1826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1826_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1826_right : Option (Grid 11) := box17503_13_gram1826_rightRows.map Grid.ofRows
private theorem box17503_13_gram1826_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1826_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1826_right := by decide +kernel

private def box17503_13_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1826_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1827_run0 : Option (Grid 11) := box17503_13_gram1827_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1827_run0_eq : (box17503_13_gram1826_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a850a8a285918484a140a1a381a08182a0)) = box17503_13_gram1827_run0 := by decide +kernel

private def box17503_13_gram1827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1827_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a8))).map Grid.toRows)
private def box17503_13_gram1827_run8 : Option (Grid 11) := box17503_13_gram1827_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1827_run8_eq : (box17503_13_gram1827_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a8)) = box17503_13_gram1827_run8 := by decide +kernel

private def box17503_13_gram1827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1827_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a9439543))).map Grid.toRows)
private def box17503_13_gram1827_run16 : Option (Grid 11) := box17503_13_gram1827_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1827_run16_eq : (box17503_13_gram1827_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324093a84298a2859285a9439543)) = box17503_13_gram1827_run16 := by decide +kernel

private def box17503_13_gram1827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1827_run16.bind (run row17503Orientation.signs 5 0x4210409821a442939052))).map Grid.toRows)
private def box17503_13_gram1827_run24 : Option (Grid 11) := box17503_13_gram1827_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1827_run24_eq : (box17503_13_gram1827_run16.bind (run row17503Orientation.signs 5 0x4210409821a442939052)) = box17503_13_gram1827_run24 := by decide +kernel

private theorem box17503_13_gram1827_run : box17503_13_gram1826_left.bind (run row17503Orientation.signs 29 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a850a8a285918484a140a1a381a08182a0) = box17503_13_gram1827_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a850a8a285918484a140a1a381a08182a0 box17503_13_gram1827_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a8 box17503_13_gram1827_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821a44293905242a0324093a84298a2859285a9439543 box17503_13_gram1827_run16_eq (box17503_13_gram1827_run24_eq)))

def box17503_13_gram1827 : Tree 11 := .close 29 0x4210409821a44293905242a0324093a84298a2859285a943954354a1a9819381438182a042a053a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_13_gram1827_checked : box17503_13_gram1827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1826_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1827_run (by decide +kernel)

private def box17503_13_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1826_right.bind (run row17503Orientation.signs 8 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a851a8a28584a140a1a981a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1828_run0 : Option (Grid 11) := box17503_13_gram1828_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1828_run0_eq : (box17503_13_gram1826_right.bind (run row17503Orientation.signs 8 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a851a8a28584a140a1a981a381a08182a0)) = box17503_13_gram1828_run0 := by decide +kernel

private def box17503_13_gram1828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1828_run0.bind (run row17503Orientation.signs 8 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a8))).map Grid.toRows)
private def box17503_13_gram1828_run8 : Option (Grid 11) := box17503_13_gram1828_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1828_run8_eq : (box17503_13_gram1828_run0.bind (run row17503Orientation.signs 8 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a8)) = box17503_13_gram1828_run8 := by decide +kernel

private def box17503_13_gram1828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1828_run8.bind (run row17503Orientation.signs 8 0x321021a43294429342a021a0324093a84298a2859285))).map Grid.toRows)
private def box17503_13_gram1828_run16 : Option (Grid 11) := box17503_13_gram1828_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1828_run16_eq : (box17503_13_gram1828_run8.bind (run row17503Orientation.signs 8 0x321021a43294429342a021a0324093a84298a2859285)) = box17503_13_gram1828_run16 := by decide +kernel

private def box17503_13_gram1828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1828_run16.bind (run row17503Orientation.signs 3 0x321021a43294))).map Grid.toRows)
private def box17503_13_gram1828_run24 : Option (Grid 11) := box17503_13_gram1828_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1828_run24_eq : (box17503_13_gram1828_run16.bind (run row17503Orientation.signs 3 0x321021a43294)) = box17503_13_gram1828_run24 := by decide +kernel

private theorem box17503_13_gram1828_run : box17503_13_gram1826_right.bind (run row17503Orientation.signs 27 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a851a8a28584a140a1a981a381a08182a0) = box17503_13_gram1828_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a851a8a28584a140a1a981a381a08182a0 box17503_13_gram1828_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a8 box17503_13_gram1828_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a43294429342a021a0324093a84298a2859285 box17503_13_gram1828_run16_eq (box17503_13_gram1828_run24_eq)))

def box17503_13_gram1828 : Tree 11 := .close 27 0x321021a43294429342a021a0324093a84298a2859285a943954354a1438182a042a093a853a851a8a28584a140a1a981a381a08182a0
private theorem box17503_13_gram1828_checked : box17503_13_gram1828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1826_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1828_run (by decide +kernel)

def box17503_13_gram1826 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a89184918384a1a0818031 1 10 (144535717181143) box17503_13_gram1827 box17503_13_gram1828
private theorem box17503_13_gram1826_checked : box17503_13_gram1826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1825_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1826_run box17503_13_gram1826_left_eq box17503_13_gram1826_right_eq box17503_13_gram1827_checked box17503_13_gram1828_checked

private def box17503_13_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1825_right.bind (run row17503Orientation.signs 8 0x93a8a94191839381438151a8918484a1a3818031))).map Grid.toRows)
private def box17503_13_gram1829_run0 : Option (Grid 11) := box17503_13_gram1829_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1829_run0_eq : (box17503_13_gram1825_right.bind (run row17503Orientation.signs 8 0x93a8a94191839381438151a8918484a1a3818031)) = box17503_13_gram1829_run0 := by decide +kernel

private def box17503_13_gram1829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1829_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_13_gram1829_run8 : Option (Grid 11) := box17503_13_gram1829_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1829_run8_eq : (box17503_13_gram1829_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_13_gram1829_run8 := by decide +kernel

private theorem box17503_13_gram1829_run : box17503_13_gram1825_right.bind (run row17503Orientation.signs 10 0x93a8a94191839381438151a8918484a1a3818031) = box17503_13_gram1829_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a94191839381438151a8918484a1a3818031 box17503_13_gram1829_run0_eq (box17503_13_gram1829_run8_eq)

private def box17503_13_gram1829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1829_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1829_left : Option (Grid 11) := box17503_13_gram1829_leftRows.map Grid.ofRows
private theorem box17503_13_gram1829_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1829_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1829_left := by decide +kernel

private def box17503_13_gram1829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1829_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1829_right : Option (Grid 11) := box17503_13_gram1829_rightRows.map Grid.ofRows
private theorem box17503_13_gram1829_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1829_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1829_right := by decide +kernel

private def box17503_13_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1829_left.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1830_run0 : Option (Grid 11) := box17503_13_gram1830_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1830_run0_eq : (box17503_13_gram1829_left.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a251)) = box17503_13_gram1830_run0 := by decide +kernel

private def box17503_13_gram1830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1830_run0.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_13_gram1830_run8 : Option (Grid 11) := box17503_13_gram1830_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1830_run8_eq : (box17503_13_gram1830_run0.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a8)) = box17503_13_gram1830_run8 := by decide +kernel

private def box17503_13_gram1830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1830_run8.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8))).map Grid.toRows)
private def box17503_13_gram1830_run16 : Option (Grid 11) := box17503_13_gram1830_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1830_run16_eq : (box17503_13_gram1830_run8.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8)) = box17503_13_gram1830_run16 := by decide +kernel

private def box17503_13_gram1830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1830_run16.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285))).map Grid.toRows)
private def box17503_13_gram1830_run24 : Option (Grid 11) := box17503_13_gram1830_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1830_run24_eq : (box17503_13_gram1830_run16.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285)) = box17503_13_gram1830_run24 := by decide +kernel

private def box17503_13_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1830_run24.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490))).map Grid.toRows)
private def box17503_13_gram1830_run32 : Option (Grid 11) := box17503_13_gram1830_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1830_run32_eq : (box17503_13_gram1830_run24.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a4a943905243818490)) = box17503_13_gram1830_run32 := by decide +kernel

private def box17503_13_gram1830_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1830_run32.bind (run row17503Orientation.signs 3 0x319091809130))).map Grid.toRows)
private def box17503_13_gram1830_run40 : Option (Grid 11) := box17503_13_gram1830_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1830_run40_eq : (box17503_13_gram1830_run32.bind (run row17503Orientation.signs 3 0x319091809130)) = box17503_13_gram1830_run40 := by decide +kernel

private theorem box17503_13_gram1830_run : box17503_13_gram1829_left.bind (run row17503Orientation.signs 43 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a251) = box17503_13_gram1830_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a251 box17503_13_gram1830_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a8 box17503_13_gram1830_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8 box17503_13_gram1830_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285 box17503_13_gram1830_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x319091809130931093a890a891a4a943905243818490 box17503_13_gram1830_run32_eq (box17503_13_gram1830_run40_eq)))))

def box17503_13_gram1830 : Tree 11 := .close 43 0x319091809130931093a890a891a4a943905243818490a98095a89285905282a0a980a2859285905282a0a285928582a0a28582a090a8a285a943954354a1438182a093a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_13_gram1830_checked : box17503_13_gram1830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1829_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1830_run (by decide +kernel)

private def box17503_13_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1829_right.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a251215093a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1831_run0 : Option (Grid 11) := box17503_13_gram1831_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1831_run0_eq : (box17503_13_gram1829_right.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a251215093a853a851a850a8a94384a1a381a081)) = box17503_13_gram1831_run0 := by decide +kernel

private def box17503_13_gram1831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1831_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a2512150))).map Grid.toRows)
private def box17503_13_gram1831_run8 : Option (Grid 11) := box17503_13_gram1831_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1831_run8_eq : (box17503_13_gram1831_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a2512150)) = box17503_13_gram1831_run8 := by decide +kernel

private def box17503_13_gram1831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1831_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1831_run16 : Option (Grid 11) := box17503_13_gram1831_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1831_run16_eq : (box17503_13_gram1831_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a0)) = box17503_13_gram1831_run16 := by decide +kernel

private def box17503_13_gram1831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1831_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a285))).map Grid.toRows)
private def box17503_13_gram1831_run24 : Option (Grid 11) := box17503_13_gram1831_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1831_run24_eq : (box17503_13_gram1831_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a941903121a09180913091a49052a980a285)) = box17503_13_gram1831_run24 := by decide +kernel

private def box17503_13_gram1831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1831_run24.bind (run row17503Orientation.signs 4 0x905295a192a1a941))).map Grid.toRows)
private def box17503_13_gram1831_run32 : Option (Grid 11) := box17503_13_gram1831_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1831_run32_eq : (box17503_13_gram1831_run24.bind (run row17503Orientation.signs 4 0x905295a192a1a941)) = box17503_13_gram1831_run32 := by decide +kernel

private theorem box17503_13_gram1831_run : box17503_13_gram1829_right.bind (run row17503Orientation.signs 36 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a251215093a853a851a850a8a94384a1a381a081) = box17503_13_gram1831_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a251215093a853a851a850a8a94384a1a381a081 box17503_13_gram1831_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a2512150 box17503_13_gram1831_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a0 box17503_13_gram1831_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a192a1a941903121a09180913091a49052a980a285 box17503_13_gram1831_run24_eq (box17503_13_gram1831_run32_eq))))

def box17503_13_gram1831 : Tree 11 := .close 36 0x905295a192a1a941903121a09180913091a49052a980a2859285905282a0a285928582a0a28582a093a890a8a943954354a14381a251215093a853a851a850a8a94384a1a381a081
private theorem box17503_13_gram1831_checked : box17503_13_gram1831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1829_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1831_run (by decide +kernel)

def box17503_13_gram1829 : Tree 11 := .split 10 0x93a8a94191839381438151a8918484a1a3818031 1 10 (144535717181143) box17503_13_gram1830 box17503_13_gram1831
private theorem box17503_13_gram1829_checked : box17503_13_gram1829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1825_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1829_run box17503_13_gram1829_left_eq box17503_13_gram1829_right_eq box17503_13_gram1830_checked box17503_13_gram1831_checked

def box17503_13_gram1825 : Tree 11 := .split 1 0x95a8 1 8 (164169362333132) box17503_13_gram1826 box17503_13_gram1829
private theorem box17503_13_gram1825_checked : box17503_13_gram1825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1819_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1825_run box17503_13_gram1825_left_eq box17503_13_gram1825_right_eq box17503_13_gram1826_checked box17503_13_gram1829_checked

def box17503_13_gram1819 : Tree 11 := .split 3 0x9031938191a4 8 10 (-39324364909653) box17503_13_gram1820 box17503_13_gram1825
theorem box17503_13_gram1819_checked : box17503_13_gram1819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1803_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1819_run box17503_13_gram1819_left_eq box17503_13_gram1819_right_eq box17503_13_gram1820_checked box17503_13_gram1825_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
