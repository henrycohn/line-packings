module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram362_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_9_gram380_run0 : Option (Grid 12) := box12112_9_gram380_run0Rows.map Grid.ofRows
private theorem box12112_9_gram380_run0_eq : (box12112_9_gram362_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_9_gram380_run0 := by decide +kernel

private theorem box12112_9_gram380_run : box12112_9_gram362_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_9_gram380_run0 :=
  box12112_9_gram380_run0_eq

private def box12112_9_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram380_run0 0 0 3 6 (37138344233359) false).map Grid.toRows)
private def box12112_9_gram380_left : Option (Grid 12) := box12112_9_gram380_leftRows.map Grid.ofRows
private theorem box12112_9_gram380_left_eq : splitChild? row12112Orientation.signs box12112_9_gram380_run0 0 0 3 6 (37138344233359) false = box12112_9_gram380_left := by decide +kernel

private def box12112_9_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram380_run0 0 0 3 6 (37138344233359) true).map Grid.toRows)
private def box12112_9_gram380_right : Option (Grid 12) := box12112_9_gram380_rightRows.map Grid.ofRows
private theorem box12112_9_gram380_right_eq : splitChild? row12112Orientation.signs box12112_9_gram380_run0 0 0 3 6 (37138344233359) true = box12112_9_gram380_right := by decide +kernel

private theorem box12112_9_gram381_run : box12112_9_gram380_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram380_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram380_left

private def box12112_9_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram380_left 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram381_left : Option (Grid 12) := box12112_9_gram381_leftRows.map Grid.ofRows
private theorem box12112_9_gram381_left_eq : splitChild? row12112Orientation.signs box12112_9_gram380_left 0 0 2 8 (-135438415910918) false = box12112_9_gram381_left := by decide +kernel

private def box12112_9_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram380_left 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram381_right : Option (Grid 12) := box12112_9_gram381_rightRows.map Grid.ofRows
private theorem box12112_9_gram381_right_eq : splitChild? row12112Orientation.signs box12112_9_gram380_left 0 0 2 8 (-135438415910918) true = box12112_9_gram381_right := by decide +kernel

private def box12112_9_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram381_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_9_gram382_run0 : Option (Grid 12) := box12112_9_gram382_run0Rows.map Grid.ofRows
private theorem box12112_9_gram382_run0_eq : (box12112_9_gram381_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_9_gram382_run0 := by decide +kernel

private theorem box12112_9_gram382_run : box12112_9_gram381_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_9_gram382_run0 :=
  box12112_9_gram382_run0_eq

private def box12112_9_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram382_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram382_left : Option (Grid 12) := box12112_9_gram382_leftRows.map Grid.ofRows
private theorem box12112_9_gram382_left_eq : splitChild? row12112Orientation.signs box12112_9_gram382_run0 0 0 2 3 (62799646782819) false = box12112_9_gram382_left := by decide +kernel

private def box12112_9_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram382_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram382_right : Option (Grid 12) := box12112_9_gram382_rightRows.map Grid.ofRows
private theorem box12112_9_gram382_right_eq : splitChild? row12112Orientation.signs box12112_9_gram382_run0 0 0 2 3 (62799646782819) true = box12112_9_gram382_right := by decide +kernel

private def box12112_9_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram382_left.bind (run row12112Orientation.signs 32 0x9183817371b2b1a5b563b263b372b172b321b1a5b563b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_9_gram383_run0 : Option (Grid 12) := box12112_9_gram383_run0Rows.map Grid.ofRows
private theorem box12112_9_gram383_run0_eq : (box12112_9_gram382_left.bind (run row12112Orientation.signs 32 0x9183817371b2b1a5b563b263b372b172b321b1a5b563b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_9_gram383_run0 := by decide +kernel

private def box12112_9_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram383_run0.bind (run row12112Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12112_9_gram383_run32 : Option (Grid 12) := box12112_9_gram383_run32Rows.map Grid.ofRows
private theorem box12112_9_gram383_run32_eq : (box12112_9_gram383_run0.bind (run row12112Orientation.signs 1 0x9183)) = box12112_9_gram383_run32 := by decide +kernel

private theorem box12112_9_gram383_run : box12112_9_gram382_left.bind (run row12112Orientation.signs 33 0x9183817371b2b1a5b563b263b372b172b321b1a5b563b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_9_gram383_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x9183817371b2b1a5b563b263b372b172b321b1a5b563b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_9_gram383_run0_eq (box12112_9_gram383_run32_eq)

def box12112_9_gram383 : Tree 12 := .close 33 0x9183817371b2b1a5b563b263b372b172b321b1a5b563b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_9_gram383_checked : box12112_9_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram382_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram383_run (by decide +kernel)

private def box12112_9_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram382_right.bind (run row12112Orientation.signs 12 0x803282969286869292717283718391728152863281322130))).map Grid.toRows)
private def box12112_9_gram384_run0 : Option (Grid 12) := box12112_9_gram384_run0Rows.map Grid.ofRows
private theorem box12112_9_gram384_run0_eq : (box12112_9_gram382_right.bind (run row12112Orientation.signs 12 0x803282969286869292717283718391728152863281322130)) = box12112_9_gram384_run0 := by decide +kernel

private theorem box12112_9_gram384_run : box12112_9_gram382_right.bind (run row12112Orientation.signs 12 0x803282969286869292717283718391728152863281322130) = box12112_9_gram384_run0 :=
  box12112_9_gram384_run0_eq

def box12112_9_gram384 : Tree 12 := .close 12 0x803282969286869292717283718391728152863281322130
private theorem box12112_9_gram384_checked : box12112_9_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram382_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram384_run (by decide +kernel)

def box12112_9_gram382 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62799646782819) box12112_9_gram383 box12112_9_gram384
private theorem box12112_9_gram382_checked : box12112_9_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram382_run box12112_9_gram382_left_eq box12112_9_gram382_right_eq box12112_9_gram383_checked box12112_9_gram384_checked

private theorem box12112_9_gram385_run : box12112_9_gram381_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram381_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram381_right

private def box12112_9_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram381_right 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram385_left : Option (Grid 12) := box12112_9_gram385_leftRows.map Grid.ofRows
private theorem box12112_9_gram385_left_eq : splitChild? row12112Orientation.signs box12112_9_gram381_right 0 0 2 3 (62799646782819) false = box12112_9_gram385_left := by decide +kernel

private def box12112_9_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram381_right 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram385_right : Option (Grid 12) := box12112_9_gram385_rightRows.map Grid.ofRows
private theorem box12112_9_gram385_right_eq : splitChild? row12112Orientation.signs box12112_9_gram381_right 0 0 2 3 (62799646782819) true = box12112_9_gram385_right := by decide +kernel

private def box12112_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram385_left.bind (run row12112Orientation.signs 7 0x927172857683b162813251322130))).map Grid.toRows)
private def box12112_9_gram386_run0 : Option (Grid 12) := box12112_9_gram386_run0Rows.map Grid.ofRows
private theorem box12112_9_gram386_run0_eq : (box12112_9_gram385_left.bind (run row12112Orientation.signs 7 0x927172857683b162813251322130)) = box12112_9_gram386_run0 := by decide +kernel

private theorem box12112_9_gram386_run : box12112_9_gram385_left.bind (run row12112Orientation.signs 7 0x927172857683b162813251322130) = box12112_9_gram386_run0 :=
  box12112_9_gram386_run0_eq

private def box12112_9_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram386_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram386_left : Option (Grid 12) := box12112_9_gram386_leftRows.map Grid.ofRows
private theorem box12112_9_gram386_left_eq : splitChild? row12112Orientation.signs box12112_9_gram386_run0 0 0 3 6 (25102864344801) false = box12112_9_gram386_left := by decide +kernel

private def box12112_9_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram386_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram386_right : Option (Grid 12) := box12112_9_gram386_rightRows.map Grid.ofRows
private theorem box12112_9_gram386_right_eq : splitChild? row12112Orientation.signs box12112_9_gram386_run0 0 0 3 6 (25102864344801) true = box12112_9_gram386_right := by decide +kernel

private def box12112_9_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram386_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293628632b13292718673b263b372763271327283728575637683b2639163936265326132))).map Grid.toRows)
private def box12112_9_gram387_run0 : Option (Grid 12) := box12112_9_gram387_run0Rows.map Grid.ofRows
private theorem box12112_9_gram387_run0_eq : (box12112_9_gram386_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293628632b13292718673b263b372763271327283728575637683b2639163936265326132)) = box12112_9_gram387_run0 := by decide +kernel

private def box12112_9_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram387_run0.bind (run row12112Orientation.signs 12 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873))).map Grid.toRows)
private def box12112_9_gram387_run32 : Option (Grid 12) := box12112_9_gram387_run32Rows.map Grid.ofRows
private theorem box12112_9_gram387_run32_eq : (box12112_9_gram387_run0.bind (run row12112Orientation.signs 12 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873)) = box12112_9_gram387_run32 := by decide +kernel

private theorem box12112_9_gram387_run : box12112_9_gram386_left.bind (run row12112Orientation.signs 44 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293628632b13292718673b263b372763271327283728575637683b2639163936265326132) = box12112_9_gram387_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293628632b13292718673b263b372763271327283728575637683b2639163936265326132 box12112_9_gram387_run0_eq (box12112_9_gram387_run32_eq)

def box12112_9_gram387 : Tree 12 := .close 44 0xa1b2b1a2a152b1325132a2b1a25151ba5386b1a586b3b873b563b263b372a152b132a2b1b321b1a5a1949183b563b263b372b17293628632b13292718673b263b372763271327283728575637683b2639163936265326132
private theorem box12112_9_gram387_checked : box12112_9_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram387_run (by decide +kernel)

private def box12112_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram386_right.bind (run row12112Orientation.signs 18 0xb273b321b1a5a194b563b2639163b3729362b132b263b3727283b2637285756365326132))).map Grid.toRows)
private def box12112_9_gram388_run0 : Option (Grid 12) := box12112_9_gram388_run0Rows.map Grid.ofRows
private theorem box12112_9_gram388_run0_eq : (box12112_9_gram386_right.bind (run row12112Orientation.signs 18 0xb273b321b1a5a194b563b2639163b3729362b132b263b3727283b2637285756365326132)) = box12112_9_gram388_run0 := by decide +kernel

private theorem box12112_9_gram388_run : box12112_9_gram386_right.bind (run row12112Orientation.signs 18 0xb273b321b1a5a194b563b2639163b3729362b132b263b3727283b2637285756365326132) = box12112_9_gram388_run0 :=
  box12112_9_gram388_run0_eq

def box12112_9_gram388 : Tree 12 := .close 18 0xb273b321b1a5a194b563b2639163b3729362b132b263b3727283b2637285756365326132
private theorem box12112_9_gram388_checked : box12112_9_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram388_run (by decide +kernel)

def box12112_9_gram386 : Tree 12 := .split 7 0x927172857683b162813251322130 3 6 (25102864344801) box12112_9_gram387 box12112_9_gram388
private theorem box12112_9_gram386_checked : box12112_9_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram386_run box12112_9_gram386_left_eq box12112_9_gram386_right_eq box12112_9_gram387_checked box12112_9_gram388_checked

private def box12112_9_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram385_right.bind (run row12112Orientation.signs 12 0x728592717521728575217283b16286528132613251322130))).map Grid.toRows)
private def box12112_9_gram389_run0 : Option (Grid 12) := box12112_9_gram389_run0Rows.map Grid.ofRows
private theorem box12112_9_gram389_run0_eq : (box12112_9_gram385_right.bind (run row12112Orientation.signs 12 0x728592717521728575217283b16286528132613251322130)) = box12112_9_gram389_run0 := by decide +kernel

private theorem box12112_9_gram389_run : box12112_9_gram385_right.bind (run row12112Orientation.signs 12 0x728592717521728575217283b16286528132613251322130) = box12112_9_gram389_run0 :=
  box12112_9_gram389_run0_eq

private def box12112_9_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram389_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram389_left : Option (Grid 12) := box12112_9_gram389_leftRows.map Grid.ofRows
private theorem box12112_9_gram389_left_eq : splitChild? row12112Orientation.signs box12112_9_gram389_run0 0 0 3 6 (25102864344801) false = box12112_9_gram389_left := by decide +kernel

private def box12112_9_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram389_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram389_right : Option (Grid 12) := box12112_9_gram389_rightRows.map Grid.ofRows
private theorem box12112_9_gram389_right_eq : splitChild? row12112Orientation.signs box12112_9_gram389_run0 0 0 3 6 (25102864344801) true = box12112_9_gram389_right := by decide +kernel

private def box12112_9_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram389_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683b2638063b372907186909183b2638063b372b2637263b37676839071869071838163806386909362927190717063a19476839183936290628632653261326032))).map Grid.toRows)
private def box12112_9_gram390_run0 : Option (Grid 12) := box12112_9_gram390_run0Rows.map Grid.ofRows
private theorem box12112_9_gram390_run0_eq : (box12112_9_gram389_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683b2638063b372907186909183b2638063b372b2637263b37676839071869071838163806386909362927190717063a19476839183936290628632653261326032)) = box12112_9_gram390_run0 := by decide +kernel

private def box12112_9_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram390_run0.bind (run row12112Orientation.signs 27 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683))).map Grid.toRows)
private def box12112_9_gram390_run32 : Option (Grid 12) := box12112_9_gram390_run32Rows.map Grid.ofRows
private theorem box12112_9_gram390_run32_eq : (box12112_9_gram390_run0.bind (run row12112Orientation.signs 27 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683)) = box12112_9_gram390_run32 := by decide +kernel

private theorem box12112_9_gram390_run : box12112_9_gram389_left.bind (run row12112Orientation.signs 59 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683b2638063b372907186909183b2638063b372b2637263b37676839071869071838163806386909362927190717063a19476839183936290628632653261326032) = box12112_9_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683b2638063b372907186909183b2638063b372b2637263b37676839071869071838163806386909362927190717063a19476839183936290628632653261326032 box12112_9_gram390_run0_eq (box12112_9_gram390_run32_eq)

def box12112_9_gram390 : Tree 12 := .close 59 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5b563b2637263b372b17271327683b2637263b37286907683b2638063b372907186909183b2638063b372b2637263b37676839071869071838163806386909362927190717063a19476839183936290628632653261326032
private theorem box12112_9_gram390_checked : box12112_9_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram390_run (by decide +kernel)

private def box12112_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram389_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275ba7285b563b263b37275bab563b263b372b263b372b263b372a721b263b372a251a1949183b26393626532))).map Grid.toRows)
private def box12112_9_gram391_run0 : Option (Grid 12) := box12112_9_gram391_run0Rows.map Grid.ofRows
private theorem box12112_9_gram391_run0_eq : (box12112_9_gram389_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275ba7285b563b263b37275bab563b263b372b263b372b263b372a721b263b372a251a1949183b26393626532)) = box12112_9_gram391_run0 := by decide +kernel

private def box12112_9_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram391_run0.bind (run row12112Orientation.signs 8 0xb1a2a152a2b1a25151bab1a5b563b263))).map Grid.toRows)
private def box12112_9_gram391_run32 : Option (Grid 12) := box12112_9_gram391_run32Rows.map Grid.ofRows
private theorem box12112_9_gram391_run32_eq : (box12112_9_gram391_run0.bind (run row12112Orientation.signs 8 0xb1a2a152a2b1a25151bab1a5b563b263)) = box12112_9_gram391_run32 := by decide +kernel

private theorem box12112_9_gram391_run : box12112_9_gram389_right.bind (run row12112Orientation.signs 40 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275ba7285b563b263b37275bab563b263b372b263b372b263b372a721b263b372a251a1949183b26393626532) = box12112_9_gram391_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275ba7285b563b263b37275bab563b263b372b263b372b263b372a721b263b372a251a1949183b26393626532 box12112_9_gram391_run0_eq (box12112_9_gram391_run32_eq)

def box12112_9_gram391 : Tree 12 := .close 40 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275ba7285b563b263b37275bab563b263b372b263b372b263b372a721b263b372a251a1949183b26393626532
private theorem box12112_9_gram391_checked : box12112_9_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram391_run (by decide +kernel)

def box12112_9_gram389 : Tree 12 := .split 12 0x728592717521728575217283b16286528132613251322130 3 6 (25102864344801) box12112_9_gram390 box12112_9_gram391
private theorem box12112_9_gram389_checked : box12112_9_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram389_run box12112_9_gram389_left_eq box12112_9_gram389_right_eq box12112_9_gram390_checked box12112_9_gram391_checked

def box12112_9_gram385 : Tree 12 := .split 0 0x0 2 3 (62799646782819) box12112_9_gram386 box12112_9_gram389
private theorem box12112_9_gram385_checked : box12112_9_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram385_run box12112_9_gram385_left_eq box12112_9_gram385_right_eq box12112_9_gram386_checked box12112_9_gram389_checked

def box12112_9_gram381 : Tree 12 := .split 0 0x0 2 8 (-135438415910918) box12112_9_gram382 box12112_9_gram385
private theorem box12112_9_gram381_checked : box12112_9_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram381_run box12112_9_gram381_left_eq box12112_9_gram381_right_eq box12112_9_gram382_checked box12112_9_gram385_checked

private def box12112_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram380_right.bind (run row12112Orientation.signs 3 0x7563b1657683))).map Grid.toRows)
private def box12112_9_gram392_run0 : Option (Grid 12) := box12112_9_gram392_run0Rows.map Grid.ofRows
private theorem box12112_9_gram392_run0_eq : (box12112_9_gram380_right.bind (run row12112Orientation.signs 3 0x7563b1657683)) = box12112_9_gram392_run0 := by decide +kernel

private theorem box12112_9_gram392_run : box12112_9_gram380_right.bind (run row12112Orientation.signs 3 0x7563b1657683) = box12112_9_gram392_run0 :=
  box12112_9_gram392_run0_eq

private def box12112_9_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram392_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram392_left : Option (Grid 12) := box12112_9_gram392_leftRows.map Grid.ofRows
private theorem box12112_9_gram392_left_eq : splitChild? row12112Orientation.signs box12112_9_gram392_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram392_left := by decide +kernel

private def box12112_9_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram392_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram392_right : Option (Grid 12) := box12112_9_gram392_rightRows.map Grid.ofRows
private theorem box12112_9_gram392_right_eq : splitChild? row12112Orientation.signs box12112_9_gram392_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram392_right := by decide +kernel

private def box12112_9_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram392_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b2637521728575217285752172857283))).map Grid.toRows)
private def box12112_9_gram393_run0 : Option (Grid 12) := box12112_9_gram393_run0Rows.map Grid.ofRows
private theorem box12112_9_gram393_run0_eq : (box12112_9_gram392_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b2637521728575217285752172857283)) = box12112_9_gram393_run0 := by decide +kernel

private theorem box12112_9_gram393_run : box12112_9_gram392_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b2637521728575217285752172857283) = box12112_9_gram393_run0 :=
  box12112_9_gram393_run0_eq

private def box12112_9_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram393_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram393_left : Option (Grid 12) := box12112_9_gram393_leftRows.map Grid.ofRows
private theorem box12112_9_gram393_left_eq : splitChild? row12112Orientation.signs box12112_9_gram393_run0 0 0 2 3 (62799646782819) false = box12112_9_gram393_left := by decide +kernel

private def box12112_9_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram393_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram393_right : Option (Grid 12) := box12112_9_gram393_rightRows.map Grid.ofRows
private theorem box12112_9_gram393_right_eq : splitChild? row12112Orientation.signs box12112_9_gram393_run0 0 0 2 3 (62799646782819) true = box12112_9_gram393_right := by decide +kernel

private def box12112_9_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram393_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b372b1729172a1527132a2b1a251b321b1a57285a194b563b263b372b172917271327521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_9_gram394_run0 : Option (Grid 12) := box12112_9_gram394_run0Rows.map Grid.ofRows
private theorem box12112_9_gram394_run0_eq : (box12112_9_gram393_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b372b1729172a1527132a2b1a251b321b1a57285a194b563b263b372b172917271327521728572837183b263b372815275326532813251322130)) = box12112_9_gram394_run0 := by decide +kernel

private def box12112_9_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram394_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_9_gram394_run32 : Option (Grid 12) := box12112_9_gram394_run32Rows.map Grid.ofRows
private theorem box12112_9_gram394_run32_eq : (box12112_9_gram394_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_9_gram394_run32 := by decide +kernel

private theorem box12112_9_gram394_run : box12112_9_gram393_left.bind (run row12112Orientation.signs 33 0x51bab1a5a194b563b372b1729172a1527132a2b1a251b321b1a57285a194b563b263b372b172917271327521728572837183b263b372815275326532813251322130) = box12112_9_gram394_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a5a194b563b372b1729172a1527132a2b1a251b321b1a57285a194b563b263b372b172917271327521728572837183b263b372815275326532813251322130 box12112_9_gram394_run0_eq (box12112_9_gram394_run32_eq)

def box12112_9_gram394 : Tree 12 := .close 33 0x51bab1a5a194b563b372b1729172a1527132a2b1a251b321b1a57285a194b563b263b372b172917271327521728572837183b263b372815275326532813251322130
private theorem box12112_9_gram394_checked : box12112_9_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram394_run (by decide +kernel)

private def box12112_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram393_right.bind (run row12112Orientation.signs 27 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a194728391837183936281527532653281325132927175212130))).map Grid.toRows)
private def box12112_9_gram395_run0 : Option (Grid 12) := box12112_9_gram395_run0Rows.map Grid.ofRows
private theorem box12112_9_gram395_run0_eq : (box12112_9_gram393_right.bind (run row12112Orientation.signs 27 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a194728391837183936281527532653281325132927175212130)) = box12112_9_gram395_run0 := by decide +kernel

private theorem box12112_9_gram395_run : box12112_9_gram393_right.bind (run row12112Orientation.signs 27 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a194728391837183936281527532653281325132927175212130) = box12112_9_gram395_run0 :=
  box12112_9_gram395_run0_eq

def box12112_9_gram395 : Tree 12 := .close 27 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a194728391837183936281527532653281325132927175212130
private theorem box12112_9_gram395_checked : box12112_9_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram395_run (by decide +kernel)

def box12112_9_gram393 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275217285b2637521728575217285752172857283 2 3 (62799646782819) box12112_9_gram394 box12112_9_gram395
private theorem box12112_9_gram393_checked : box12112_9_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram393_run box12112_9_gram393_left_eq box12112_9_gram393_right_eq box12112_9_gram394_checked box12112_9_gram395_checked

private def box12112_9_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram392_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_9_gram396_run0 : Option (Grid 12) := box12112_9_gram396_run0Rows.map Grid.ofRows
private theorem box12112_9_gram396_run0_eq : (box12112_9_gram392_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_9_gram396_run0 := by decide +kernel

private theorem box12112_9_gram396_run : box12112_9_gram392_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_9_gram396_run0 :=
  box12112_9_gram396_run0_eq

private def box12112_9_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram396_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram396_left : Option (Grid 12) := box12112_9_gram396_leftRows.map Grid.ofRows
private theorem box12112_9_gram396_left_eq : splitChild? row12112Orientation.signs box12112_9_gram396_run0 0 0 2 3 (62799646782819) false = box12112_9_gram396_left := by decide +kernel

private def box12112_9_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram396_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram396_right : Option (Grid 12) := box12112_9_gram396_rightRows.map Grid.ofRows
private theorem box12112_9_gram396_right_eq : splitChild? row12112Orientation.signs box12112_9_gram396_run0 0 0 2 3 (62799646782819) true = box12112_9_gram396_right := by decide +kernel

private def box12112_9_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram396_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130))).map Grid.toRows)
private def box12112_9_gram397_run0 : Option (Grid 12) := box12112_9_gram397_run0Rows.map Grid.ofRows
private theorem box12112_9_gram397_run0_eq : (box12112_9_gram396_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130)) = box12112_9_gram397_run0 := by decide +kernel

private theorem box12112_9_gram397_run : box12112_9_gram396_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130) = box12112_9_gram397_run0 :=
  box12112_9_gram397_run0_eq

private def box12112_9_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram397_run0 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram397_left : Option (Grid 12) := box12112_9_gram397_leftRows.map Grid.ofRows
private theorem box12112_9_gram397_left_eq : splitChild? row12112Orientation.signs box12112_9_gram397_run0 0 0 3 6 (49173824121917) false = box12112_9_gram397_left := by decide +kernel

private def box12112_9_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram397_run0 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram397_right : Option (Grid 12) := box12112_9_gram397_rightRows.map Grid.ofRows
private theorem box12112_9_gram397_right_eq : splitChild? row12112Orientation.signs box12112_9_gram397_run0 0 0 3 6 (49173824121917) true = box12112_9_gram397_right := by decide +kernel

private def box12112_9_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram397_left.bind (run row12112Orientation.signs 23 0xb273b263b372b321b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_9_gram398_run0 : Option (Grid 12) := box12112_9_gram398_run0Rows.map Grid.ofRows
private theorem box12112_9_gram398_run0_eq : (box12112_9_gram397_left.bind (run row12112Orientation.signs 23 0xb273b263b372b321b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132)) = box12112_9_gram398_run0 := by decide +kernel

private theorem box12112_9_gram398_run : box12112_9_gram397_left.bind (run row12112Orientation.signs 23 0xb273b263b372b321b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132) = box12112_9_gram398_run0 :=
  box12112_9_gram398_run0_eq

def box12112_9_gram398 : Tree 12 := .close 23 0xb273b263b372b321b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132
private theorem box12112_9_gram398_checked : box12112_9_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram397_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram398_run (by decide +kernel)

private def box12112_9_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram397_right.bind (run row12112Orientation.signs 22 0x21b7b1a572b37283b563b2637263b3727132b321b1a57285a1947683b5637563b263726391626532b1326132))).map Grid.toRows)
private def box12112_9_gram399_run0 : Option (Grid 12) := box12112_9_gram399_run0Rows.map Grid.ofRows
private theorem box12112_9_gram399_run0_eq : (box12112_9_gram397_right.bind (run row12112Orientation.signs 22 0x21b7b1a572b37283b563b2637263b3727132b321b1a57285a1947683b5637563b263726391626532b1326132)) = box12112_9_gram399_run0 := by decide +kernel

private theorem box12112_9_gram399_run : box12112_9_gram397_right.bind (run row12112Orientation.signs 22 0x21b7b1a572b37283b563b2637263b3727132b321b1a57285a1947683b5637563b263726391626532b1326132) = box12112_9_gram399_run0 :=
  box12112_9_gram399_run0_eq

def box12112_9_gram399 : Tree 12 := .close 22 0x21b7b1a572b37283b563b2637263b3727132b321b1a57285a1947683b5637563b263726391626532b1326132
private theorem box12112_9_gram399_checked : box12112_9_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram397_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram399_run (by decide +kernel)

def box12112_9_gram397 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130 3 6 (49173824121917) box12112_9_gram398 box12112_9_gram399
private theorem box12112_9_gram397_checked : box12112_9_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram397_run box12112_9_gram397_left_eq box12112_9_gram397_right_eq box12112_9_gram398_checked box12112_9_gram399_checked

private def box12112_9_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram396_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26391628152653281326132513292712130))).map Grid.toRows)
private def box12112_9_gram400_run0 : Option (Grid 12) := box12112_9_gram400_run0Rows.map Grid.ofRows
private theorem box12112_9_gram400_run0_eq : (box12112_9_gram396_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26391628152653281326132513292712130)) = box12112_9_gram400_run0 := by decide +kernel

private def box12112_9_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram400_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_9_gram400_run32 : Option (Grid 12) := box12112_9_gram400_run32Rows.map Grid.ofRows
private theorem box12112_9_gram400_run32_eq : (box12112_9_gram400_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_9_gram400_run32 := by decide +kernel

private theorem box12112_9_gram400_run : box12112_9_gram396_right.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26391628152653281326132513292712130) = box12112_9_gram400_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26391628152653281326132513292712130 box12112_9_gram400_run0_eq (box12112_9_gram400_run32_eq)

private def box12112_9_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram400_run32 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram400_left : Option (Grid 12) := box12112_9_gram400_leftRows.map Grid.ofRows
private theorem box12112_9_gram400_left_eq : splitChild? row12112Orientation.signs box12112_9_gram400_run32 0 0 3 6 (49173824121917) false = box12112_9_gram400_left := by decide +kernel

private def box12112_9_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram400_run32 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram400_right : Option (Grid 12) := box12112_9_gram400_rightRows.map Grid.ofRows
private theorem box12112_9_gram400_right_eq : splitChild? row12112Orientation.signs box12112_9_gram400_run32 0 0 3 6 (49173824121917) true = box12112_9_gram400_right := by decide +kernel

private def box12112_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram400_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b372a1528152a2b1a94151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293626532))).map Grid.toRows)
private def box12112_9_gram401_run0 : Option (Grid 12) := box12112_9_gram401_run0Rows.map Grid.ofRows
private theorem box12112_9_gram401_run0_eq : (box12112_9_gram400_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b372a1528152a2b1a94151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293626532)) = box12112_9_gram401_run0 := by decide +kernel

private def box12112_9_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram401_run0.bind (run row12112Orientation.signs 4 0x51bab1a5a1949183))).map Grid.toRows)
private def box12112_9_gram401_run32 : Option (Grid 12) := box12112_9_gram401_run32Rows.map Grid.ofRows
private theorem box12112_9_gram401_run32_eq : (box12112_9_gram401_run0.bind (run row12112Orientation.signs 4 0x51bab1a5a1949183)) = box12112_9_gram401_run32 := by decide +kernel

private theorem box12112_9_gram401_run : box12112_9_gram400_left.bind (run row12112Orientation.signs 36 0x51bab1a5a1949183b563b372a1528152a2b1a94151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293626532) = box12112_9_gram401_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5a1949183b563b372a1528152a2b1a94151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293626532 box12112_9_gram401_run0_eq (box12112_9_gram401_run32_eq)

def box12112_9_gram401 : Tree 12 := .close 36 0x51bab1a5a1949183b563b372a1528152a2b1a94151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293626532
private theorem box12112_9_gram401_checked : box12112_9_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram401_run (by decide +kernel)

private def box12112_9_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram400_right.bind (run row12112Orientation.signs 18 0xb372b362b2a1a251725151ba72b3a152a2b1b321b1a5a194b563b263b172916265326132))).map Grid.toRows)
private def box12112_9_gram402_run0 : Option (Grid 12) := box12112_9_gram402_run0Rows.map Grid.ofRows
private theorem box12112_9_gram402_run0_eq : (box12112_9_gram400_right.bind (run row12112Orientation.signs 18 0xb372b362b2a1a251725151ba72b3a152a2b1b321b1a5a194b563b263b172916265326132)) = box12112_9_gram402_run0 := by decide +kernel

private theorem box12112_9_gram402_run : box12112_9_gram400_right.bind (run row12112Orientation.signs 18 0xb372b362b2a1a251725151ba72b3a152a2b1b321b1a5a194b563b263b172916265326132) = box12112_9_gram402_run0 :=
  box12112_9_gram402_run0_eq

def box12112_9_gram402 : Tree 12 := .close 18 0xb372b362b2a1a251725151ba72b3a152a2b1b321b1a5a194b563b263b172916265326132
private theorem box12112_9_gram402_checked : box12112_9_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram402_run (by decide +kernel)

def box12112_9_gram400 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26391628152653281326132513292712130 3 6 (49173824121917) box12112_9_gram401 box12112_9_gram402
private theorem box12112_9_gram400_checked : box12112_9_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram396_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram400_run box12112_9_gram400_left_eq box12112_9_gram400_right_eq box12112_9_gram401_checked box12112_9_gram402_checked

def box12112_9_gram396 : Tree 12 := .split 2 0x91727285 2 3 (62799646782819) box12112_9_gram397 box12112_9_gram400
private theorem box12112_9_gram396_checked : box12112_9_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram396_run box12112_9_gram396_left_eq box12112_9_gram396_right_eq box12112_9_gram397_checked box12112_9_gram400_checked

def box12112_9_gram392 : Tree 12 := .split 3 0x7563b1657683 2 8 (-135438415910918) box12112_9_gram393 box12112_9_gram396
private theorem box12112_9_gram392_checked : box12112_9_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram392_run box12112_9_gram392_left_eq box12112_9_gram392_right_eq box12112_9_gram393_checked box12112_9_gram396_checked

def box12112_9_gram380 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (37138344233359) box12112_9_gram381 box12112_9_gram392
theorem box12112_9_gram380_checked : box12112_9_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram380_run box12112_9_gram380_left_eq box12112_9_gram380_right_eq box12112_9_gram381_checked box12112_9_gram392_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
