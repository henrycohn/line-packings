module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram200_left.bind (run row21995Orientation.signs 3 0x703232102150))).map Grid.toRows)
private def box21995_15_gram201_run0 : Option (Grid 12) := box21995_15_gram201_run0Rows.map Grid.ofRows
private theorem box21995_15_gram201_run0_eq : (box21995_15_gram200_left.bind (run row21995Orientation.signs 3 0x703232102150)) = box21995_15_gram201_run0 := by decide +kernel

private theorem box21995_15_gram201_run : box21995_15_gram200_left.bind (run row21995Orientation.signs 3 0x703232102150) = box21995_15_gram201_run0 :=
  box21995_15_gram201_run0_eq

private def box21995_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram201_run0 0 0 1 11 (110002405984511) false).map Grid.toRows)
private def box21995_15_gram201_left : Option (Grid 12) := box21995_15_gram201_leftRows.map Grid.ofRows
private theorem box21995_15_gram201_left_eq : splitChild? row21995Orientation.signs box21995_15_gram201_run0 0 0 1 11 (110002405984511) false = box21995_15_gram201_left := by decide +kernel

private def box21995_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram201_run0 0 0 1 11 (110002405984511) true).map Grid.toRows)
private def box21995_15_gram201_right : Option (Grid 12) := box21995_15_gram201_rightRows.map Grid.ofRows
private theorem box21995_15_gram201_right_eq : splitChild? row21995Orientation.signs box21995_15_gram201_run0 0 0 1 11 (110002405984511) true = box21995_15_gram201_right := by decide +kernel

private def box21995_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram201_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_15_gram202_run0 : Option (Grid 12) := box21995_15_gram202_run0Rows.map Grid.ofRows
private theorem box21995_15_gram202_run0_eq : (box21995_15_gram201_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_15_gram202_run0 := by decide +kernel

private theorem box21995_15_gram202_run : box21995_15_gram201_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_15_gram202_run0 :=
  box21995_15_gram202_run0_eq

private def box21995_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram202_run0 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram202_left : Option (Grid 12) := box21995_15_gram202_leftRows.map Grid.ofRows
private theorem box21995_15_gram202_left_eq : splitChild? row21995Orientation.signs box21995_15_gram202_run0 0 0 0 5 (180153353839795) false = box21995_15_gram202_left := by decide +kernel

private def box21995_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram202_run0 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram202_right : Option (Grid 12) := box21995_15_gram202_rightRows.map Grid.ofRows
private theorem box21995_15_gram202_right_eq : splitChild? row21995Orientation.signs box21995_15_gram202_run0 0 0 0 5 (180153353839795) true = box21995_15_gram202_right := by decide +kernel

private def box21995_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram202_left.bind (run row21995Orientation.signs 32 0xa6b0b690a16461b260b270527532a6b0b690a187a0877385a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram203_run0 : Option (Grid 12) := box21995_15_gram203_run0Rows.map Grid.ofRows
private theorem box21995_15_gram203_run0_eq : (box21995_15_gram202_left.bind (run row21995Orientation.signs 32 0xa6b0b690a16461b260b270527532a6b0b690a187a0877385a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310)) = box21995_15_gram203_run0 := by decide +kernel

private def box21995_15_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram203_run0.bind (run row21995Orientation.signs 2 0xa6b0b690))).map Grid.toRows)
private def box21995_15_gram203_run32 : Option (Grid 12) := box21995_15_gram203_run32Rows.map Grid.ofRows
private theorem box21995_15_gram203_run32_eq : (box21995_15_gram203_run0.bind (run row21995Orientation.signs 2 0xa6b0b690)) = box21995_15_gram203_run32 := by decide +kernel

private theorem box21995_15_gram203_run : box21995_15_gram202_left.bind (run row21995Orientation.signs 34 0xa6b0b690a16461b260b270527532a6b0b690a187a0877385a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310) = box21995_15_gram203_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa6b0b690a16461b260b270527532a6b0b690a187a0877385a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310 box21995_15_gram203_run0_eq (box21995_15_gram203_run32_eq)

private def box21995_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram203_run32 0 0 1 11 (107331538183480) false).map Grid.toRows)
private def box21995_15_gram203_left : Option (Grid 12) := box21995_15_gram203_leftRows.map Grid.ofRows
private theorem box21995_15_gram203_left_eq : splitChild? row21995Orientation.signs box21995_15_gram203_run32 0 0 1 11 (107331538183480) false = box21995_15_gram203_left := by decide +kernel

private def box21995_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram203_run32 0 0 1 11 (107331538183480) true).map Grid.toRows)
private def box21995_15_gram203_right : Option (Grid 12) := box21995_15_gram203_rightRows.map Grid.ofRows
private theorem box21995_15_gram203_right_eq : splitChild? row21995Orientation.signs box21995_15_gram203_run32 0 0 1 11 (107331538183480) true = box21995_15_gram203_right := by decide +kernel

private def box21995_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram203_left.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b721a6b071baa087a164a8b2a2b1a0b17051b721a6b0b69071baa087a16480b3a8b261b260b2a0b1a6b0b690b310a087a16482b380b3a8b261b260b2b732a0b1b351b251b051a1b0))).map Grid.toRows)
private def box21995_15_gram204_run0 : Option (Grid 12) := box21995_15_gram204_run0Rows.map Grid.ofRows
private theorem box21995_15_gram204_run0_eq : (box21995_15_gram203_left.bind (run row21995Orientation.signs 32 0xb1a7a16461b2b721a6b071baa087a164a8b2a2b1a0b17051b721a6b0b69071baa087a16480b3a8b261b260b2a0b1a6b0b690b310a087a16482b380b3a8b261b260b2b732a0b1b351b251b051a1b0)) = box21995_15_gram204_run0 := by decide +kernel

private def box21995_15_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram204_run0.bind (run row21995Orientation.signs 7 0xb1a7a16461b2b721a6b071baa087))).map Grid.toRows)
private def box21995_15_gram204_run32 : Option (Grid 12) := box21995_15_gram204_run32Rows.map Grid.ofRows
private theorem box21995_15_gram204_run32_eq : (box21995_15_gram204_run0.bind (run row21995Orientation.signs 7 0xb1a7a16461b2b721a6b071baa087)) = box21995_15_gram204_run32 := by decide +kernel

private theorem box21995_15_gram204_run : box21995_15_gram203_left.bind (run row21995Orientation.signs 39 0xb1a7a16461b2b721a6b071baa087a164a8b2a2b1a0b17051b721a6b0b69071baa087a16480b3a8b261b260b2a0b1a6b0b690b310a087a16482b380b3a8b261b260b2b732a0b1b351b251b051a1b0) = box21995_15_gram204_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb1a7a16461b2b721a6b071baa087a164a8b2a2b1a0b17051b721a6b0b69071baa087a16480b3a8b261b260b2a0b1a6b0b690b310a087a16482b380b3a8b261b260b2b732a0b1b351b251b051a1b0 box21995_15_gram204_run0_eq (box21995_15_gram204_run32_eq)

def box21995_15_gram204 : Tree 12 := .close 39 0xb1a7a16461b2b721a6b071baa087a164a8b2a2b1a0b17051b721a6b0b69071baa087a16480b3a8b261b260b2a0b1a6b0b690b310a087a16482b380b3a8b261b260b2b732a0b1b351b251b051a1b0
private theorem box21995_15_gram204_checked : box21995_15_gram204.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram203_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram204_run (by decide +kernel)

private def box21995_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram203_right.bind (run row21995Orientation.signs 32 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721a6b0b69071baa087a16482b380b39083a8b261b260b2b7327532a0b1a6b0b690b310a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051a1b0))).map Grid.toRows)
private def box21995_15_gram205_run0 : Option (Grid 12) := box21995_15_gram205_run0Rows.map Grid.ofRows
private theorem box21995_15_gram205_run0_eq : (box21995_15_gram203_right.bind (run row21995Orientation.signs 32 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721a6b0b69071baa087a16482b380b39083a8b261b260b2b7327532a0b1a6b0b690b310a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051a1b0)) = box21995_15_gram205_run0 := by decide +kernel

private def box21995_15_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram205_run0.bind (run row21995Orientation.signs 22 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721))).map Grid.toRows)
private def box21995_15_gram205_run32 : Option (Grid 12) := box21995_15_gram205_run32Rows.map Grid.ofRows
private theorem box21995_15_gram205_run32_eq : (box21995_15_gram205_run0.bind (run row21995Orientation.signs 22 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721)) = box21995_15_gram205_run32 := by decide +kernel

private theorem box21995_15_gram205_run : box21995_15_gram203_right.bind (run row21995Orientation.signs 54 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721a6b0b69071baa087a16482b380b39083a8b261b260b2b7327532a0b1a6b0b690b310a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051a1b0) = box21995_15_gram205_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721a6b0b69071baa087a16482b380b39083a8b261b260b2b7327532a0b1a6b0b690b310a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051a1b0 box21995_15_gram205_run0_eq (box21995_15_gram205_run32_eq)

def box21995_15_gram205 : Tree 12 := .close 54 0x21a7a187a164a27361b2a372a2b1a6b0a3b0b69071ba73b8a187a087a164a8b261b260b2a2b1a0b17051b721a6b0b69071baa087a16482b380b39083a8b261b260b2b7327532a0b1a6b0b690b310a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051a1b0
private theorem box21995_15_gram205_checked : box21995_15_gram205.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram203_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram205_run (by decide +kernel)

def box21995_15_gram203 : Tree 12 := .split 34 0xa6b0b690a16461b260b270527532a6b0b690a187a0877385a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310 1 11 (107331538183480) box21995_15_gram204 box21995_15_gram205
private theorem box21995_15_gram203_checked : box21995_15_gram203.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram202_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram203_run box21995_15_gram203_left_eq box21995_15_gram203_right_eq box21995_15_gram204_checked box21995_15_gram205_checked

private def box21995_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram202_right.bind (run row21995Orientation.signs 32 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164a8b261b260b2a6b0a1b0b690a187a08782b38253a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram206_run0 : Option (Grid 12) := box21995_15_gram206_run0Rows.map Grid.ofRows
private theorem box21995_15_gram206_run0_eq : (box21995_15_gram202_right.bind (run row21995Orientation.signs 32 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164a8b261b260b2a6b0a1b0b690a187a08782b38253a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310)) = box21995_15_gram206_run0 := by decide +kernel

private def box21995_15_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram206_run0.bind (run row21995Orientation.signs 32 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164))).map Grid.toRows)
private def box21995_15_gram206_run32 : Option (Grid 12) := box21995_15_gram206_run32Rows.map Grid.ofRows
private theorem box21995_15_gram206_run32_eq : (box21995_15_gram206_run0.bind (run row21995Orientation.signs 32 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164)) = box21995_15_gram206_run32 := by decide +kernel

private def box21995_15_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram206_run32.bind (run row21995Orientation.signs 32 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087))).map Grid.toRows)
private def box21995_15_gram206_run64 : Option (Grid 12) := box21995_15_gram206_run64Rows.map Grid.ofRows
private theorem box21995_15_gram206_run64_eq : (box21995_15_gram206_run32.bind (run row21995Orientation.signs 32 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087)) = box21995_15_gram206_run64 := by decide +kernel

private def box21995_15_gram206_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram206_run64.bind (run row21995Orientation.signs 10 0xb1a7a164b751a6b071baa087a164a8327532a2b1))).map Grid.toRows)
private def box21995_15_gram206_run96 : Option (Grid 12) := box21995_15_gram206_run96Rows.map Grid.ofRows
private theorem box21995_15_gram206_run96_eq : (box21995_15_gram206_run64.bind (run row21995Orientation.signs 10 0xb1a7a164b751a6b071baa087a164a8327532a2b1)) = box21995_15_gram206_run96 := by decide +kernel

private theorem box21995_15_gram206_run : box21995_15_gram202_right.bind (run row21995Orientation.signs 106 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164a8b261b260b2a6b0a1b0b690a187a08782b38253a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310) = box21995_15_gram206_run96 :=
  run_from_eq row21995Orientation.signs 32 74 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164a8b261b260b2a6b0a1b0b690a187a08782b38253a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310 box21995_15_gram206_run0_eq (run_from_eq row21995Orientation.signs 32 42 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164 box21995_15_gram206_run32_eq (run_from_eq row21995Orientation.signs 32 10 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087 box21995_15_gram206_run64_eq (box21995_15_gram206_run96_eq)))

def box21995_15_gram206 : Tree 12 := .close 106 0xb1a7a164b751a6b071baa087a164a8327532a2b1a0b17051b721a6b071ba73b8a187a087a16461b2a8327532a2b1a0b17051b7217321a6b0a3b0b69071ba73b8a187a087a164a8b2a2b1a0b1b721a6b071baa087a16461b260b27052a832b7327532a2b1a6b0a3b0a1b0b690a3b8a0877385a8b260b270527532a2b1a0b17385a16461b27532a6b0a1b0b690a0b1a0877385a164a8b261b260b2a6b0a1b0b690a187a08782b38253a8b260b27052753271327321b69071203210738582b380b390838053a0b260b2b351b251b051325021505310
private theorem box21995_15_gram206_checked : box21995_15_gram206.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram206_run (by decide +kernel)

def box21995_15_gram202 : Tree 12 := .split 2 0xb690b051 0 5 (180153353839795) box21995_15_gram203 box21995_15_gram206
private theorem box21995_15_gram202_checked : box21995_15_gram202.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram202_run box21995_15_gram202_left_eq box21995_15_gram202_right_eq box21995_15_gram203_checked box21995_15_gram206_checked

private def box21995_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram201_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_15_gram207_run0 : Option (Grid 12) := box21995_15_gram207_run0Rows.map Grid.ofRows
private theorem box21995_15_gram207_run0_eq : (box21995_15_gram201_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_15_gram207_run0 := by decide +kernel

private theorem box21995_15_gram207_run : box21995_15_gram201_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_15_gram207_run0 :=
  box21995_15_gram207_run0_eq

private def box21995_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram207_run0 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram207_left : Option (Grid 12) := box21995_15_gram207_leftRows.map Grid.ofRows
private theorem box21995_15_gram207_left_eq : splitChild? row21995Orientation.signs box21995_15_gram207_run0 0 0 0 5 (180153353839795) false = box21995_15_gram207_left := by decide +kernel

private def box21995_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram207_run0 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram207_right : Option (Grid 12) := box21995_15_gram207_rightRows.map Grid.ofRows
private theorem box21995_15_gram207_right_eq : splitChild? row21995Orientation.signs box21995_15_gram207_run0 0 0 0 5 (180153353839795) true = box21995_15_gram207_right := by decide +kernel

private def box21995_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram207_left.bind (run row21995Orientation.signs 32 0xa164a6b0b690a197a09761b260b2b69097b8a08760b27052b73275327132b690738582b39083a8b260b27532732191b0b690b72071203210738598b382b380b39083805360b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram208_run0 : Option (Grid 12) := box21995_15_gram208_run0Rows.map Grid.ofRows
private theorem box21995_15_gram208_run0_eq : (box21995_15_gram207_left.bind (run row21995Orientation.signs 32 0xa164a6b0b690a197a09761b260b2b69097b8a08760b27052b73275327132b690738582b39083a8b260b27532732191b0b690b72071203210738598b382b380b39083805360b2b351b251b051325021505310)) = box21995_15_gram208_run0 := by decide +kernel

private def box21995_15_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram208_run0.bind (run row21995Orientation.signs 9 0xa164a6b0b690a197a09761b260b2b69097b8))).map Grid.toRows)
private def box21995_15_gram208_run32 : Option (Grid 12) := box21995_15_gram208_run32Rows.map Grid.ofRows
private theorem box21995_15_gram208_run32_eq : (box21995_15_gram208_run0.bind (run row21995Orientation.signs 9 0xa164a6b0b690a197a09761b260b2b69097b8)) = box21995_15_gram208_run32 := by decide +kernel

private theorem box21995_15_gram208_run : box21995_15_gram207_left.bind (run row21995Orientation.signs 41 0xa164a6b0b690a197a09761b260b2b69097b8a08760b27052b73275327132b690738582b39083a8b260b27532732191b0b690b72071203210738598b382b380b39083805360b2b351b251b051325021505310) = box21995_15_gram208_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa164a6b0b690a197a09761b260b2b69097b8a08760b27052b73275327132b690738582b39083a8b260b27532732191b0b690b72071203210738598b382b380b39083805360b2b351b251b051325021505310 box21995_15_gram208_run0_eq (box21995_15_gram208_run32_eq)

private def box21995_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram208_run32 0 0 1 11 (112673273785541) false).map Grid.toRows)
private def box21995_15_gram208_left : Option (Grid 12) := box21995_15_gram208_leftRows.map Grid.ofRows
private theorem box21995_15_gram208_left_eq : splitChild? row21995Orientation.signs box21995_15_gram208_run32 0 0 1 11 (112673273785541) false = box21995_15_gram208_left := by decide +kernel

private def box21995_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram208_run32 0 0 1 11 (112673273785541) true).map Grid.toRows)
private def box21995_15_gram208_right : Option (Grid 12) := box21995_15_gram208_rightRows.map Grid.ofRows
private theorem box21995_15_gram208_right_eq : splitChild? row21995Orientation.signs box21995_15_gram208_run32 0 0 1 11 (112673273785541) true = box21995_15_gram208_right := by decide +kernel

private def box21995_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram208_left.bind (run row21995Orientation.signs 32 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690b46071baa3b8a087a1649083a8b261b260b27052b73275328132a2b1a0b1a6b0a1b0b690a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram209_run0 : Option (Grid 12) := box21995_15_gram209_run0Rows.map Grid.ofRows
private theorem box21995_15_gram209_run0_eq : (box21995_15_gram208_left.bind (run row21995Orientation.signs 32 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690b46071baa3b8a087a1649083a8b261b260b27052b73275328132a2b1a0b1a6b0a1b0b690a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051)) = box21995_15_gram209_run0 := by decide +kernel

private def box21995_15_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram209_run0.bind (run row21995Orientation.signs 30 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690))).map Grid.toRows)
private def box21995_15_gram209_run32 : Option (Grid 12) := box21995_15_gram209_run32Rows.map Grid.ofRows
private theorem box21995_15_gram209_run32_eq : (box21995_15_gram209_run0.bind (run row21995Orientation.signs 30 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690)) = box21995_15_gram209_run32 := by decide +kernel

private theorem box21995_15_gram209_run : box21995_15_gram208_left.bind (run row21995Orientation.signs 62 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690b46071baa3b8a087a1649083a8b261b260b27052b73275328132a2b1a0b1a6b0a1b0b690a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051) = box21995_15_gram209_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690b46071baa3b8a087a1649083a8b261b260b27052b73275328132a2b1a0b1a6b0a1b0b690a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051 box21995_15_gram209_run0_eq (box21995_15_gram209_run32_eq)

def box21995_15_gram209 : Tree 12 := .close 62 0x21a7a187a264a164a27361b242b1a891b4717321a6b0a3b0b69074ba71ba73b8a187a087a16461b260b2a0b1a891b7817051b721a6b0a1b091b0b690b46071baa3b8a087a1649083a8b261b260b27052b73275328132a2b1a0b1a6b0a1b0b690a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b051
private theorem box21995_15_gram209_checked : box21995_15_gram209.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram208_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram209_run (by decide +kernel)

private def box21995_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram208_right.bind (run row21995Orientation.signs 32 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a16482b380b39083a8b261b260b27052b73275328132a2b1a0b1a6b0b690b720b310a197a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b05191b0))).map Grid.toRows)
private def box21995_15_gram210_run0 : Option (Grid 12) := box21995_15_gram210_run0Rows.map Grid.ofRows
private theorem box21995_15_gram210_run0_eq : (box21995_15_gram208_right.bind (run row21995Orientation.signs 32 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a16482b380b39083a8b261b260b27052b73275328132a2b1a0b1a6b0b690b720b310a197a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b05191b0)) = box21995_15_gram210_run0 := by decide +kernel

private def box21995_15_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram210_run0.bind (run row21995Orientation.signs 23 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a164))).map Grid.toRows)
private def box21995_15_gram210_run32 : Option (Grid 12) := box21995_15_gram210_run32Rows.map Grid.ofRows
private theorem box21995_15_gram210_run32_eq : (box21995_15_gram210_run0.bind (run row21995Orientation.signs 23 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a164)) = box21995_15_gram210_run32 := by decide +kernel

private theorem box21995_15_gram210_run : box21995_15_gram208_right.bind (run row21995Orientation.signs 55 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a16482b380b39083a8b261b260b27052b73275328132a2b1a0b1a6b0b690b720b310a197a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b05191b0) = box21995_15_gram210_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a16482b380b39083a8b261b260b27052b73275328132a2b1a0b1a6b0b690b720b310a197a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b05191b0 box21995_15_gram210_run0_eq (box21995_15_gram210_run32_eq)

def box21995_15_gram210 : Tree 12 := .close 55 0x4296928342b1b47194718271b72191b074ba71ba97b8a16461b28132b7818271b721a6b0b690b46071baa087a16482b380b39083a8b261b260b27052b73275328132a2b1a0b1a6b0b690b720b310a197a0877385a16498b385b382b380b3a8b261b260b2a0b1b351b251b05191b0
private theorem box21995_15_gram210_checked : box21995_15_gram210.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram208_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram210_run (by decide +kernel)

def box21995_15_gram208 : Tree 12 := .split 41 0xa164a6b0b690a197a09761b260b2b69097b8a08760b27052b73275327132b690738582b39083a8b260b27532732191b0b690b72071203210738598b382b380b39083805360b2b351b251b051325021505310 1 11 (112673273785541) box21995_15_gram209 box21995_15_gram210
private theorem box21995_15_gram208_checked : box21995_15_gram208.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram207_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram208_run box21995_15_gram208_left_eq box21995_15_gram208_right_eq box21995_15_gram209_checked box21995_15_gram210_checked

private def box21995_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram207_right.bind (run row21995Orientation.signs 32 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0b69097b8a087738582b39083a8b260b27052b732753271327321b690b72071203210738598b382b380b390838053a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram211_run0 : Option (Grid 12) := box21995_15_gram211_run0Rows.map Grid.ofRows
private theorem box21995_15_gram211_run0_eq : (box21995_15_gram207_right.bind (run row21995Orientation.signs 32 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0b69097b8a087738582b39083a8b260b27052b732753271327321b690b72071203210738598b382b380b390838053a0b260b27532b351b251b051325021505310)) = box21995_15_gram211_run0 := by decide +kernel

private def box21995_15_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram211_run0.bind (run row21995Orientation.signs 32 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0))).map Grid.toRows)
private def box21995_15_gram211_run32 : Option (Grid 12) := box21995_15_gram211_run32Rows.map Grid.ofRows
private theorem box21995_15_gram211_run32_eq : (box21995_15_gram211_run0.bind (run row21995Orientation.signs 32 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0)) = box21995_15_gram211_run32 := by decide +kernel

private def box21995_15_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram211_run32.bind (run row21995Orientation.signs 32 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b732))).map Grid.toRows)
private def box21995_15_gram211_run64 : Option (Grid 12) := box21995_15_gram211_run64Rows.map Grid.ofRows
private theorem box21995_15_gram211_run64_eq : (box21995_15_gram211_run32.bind (run row21995Orientation.signs 32 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b732)) = box21995_15_gram211_run64 := by decide +kernel

private def box21995_15_gram211_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram211_run64.bind (run row21995Orientation.signs 14 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1))).map Grid.toRows)
private def box21995_15_gram211_run96 : Option (Grid 12) := box21995_15_gram211_run96Rows.map Grid.ofRows
private theorem box21995_15_gram211_run96_eq : (box21995_15_gram211_run64.bind (run row21995Orientation.signs 14 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1)) = box21995_15_gram211_run96 := by decide +kernel

private theorem box21995_15_gram211_run : box21995_15_gram207_right.bind (run row21995Orientation.signs 110 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0b69097b8a087738582b39083a8b260b27052b732753271327321b690b72071203210738598b382b380b390838053a0b260b27532b351b251b051325021505310) = box21995_15_gram211_run96 :=
  run_from_eq row21995Orientation.signs 32 78 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0b69097b8a087738582b39083a8b260b27052b732753271327321b690b72071203210738598b382b380b390838053a0b260b27532b351b251b051325021505310 box21995_15_gram211_run0_eq (run_from_eq row21995Orientation.signs 32 46 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0 box21995_15_gram211_run32_eq (run_from_eq row21995Orientation.signs 32 14 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b732 box21995_15_gram211_run64_eq (box21995_15_gram211_run96_eq)))

def box21995_15_gram211 : Tree 12 := .close 110 0x721071baa164b781b7517051a6b071baa187a087a16475328132a0b1a89182717051b7217321a6b071ba73b8a187a087a16461b260b2a0b1a8917051b721a6b0a1b0b69071baa087a164a0b1a891a6b0a1b0a087a16460b27052b7327532a0b1a891a6b07385a16461b2a0b1a6b0b690a087a16461b260b270527532a0b1a091a6b0b690a197a097a0877385a164a8b261b260b270527532a6b091b0b69097b8a087738582b39083a8b260b27052b732753271327321b690b72071203210738598b382b380b390838053a0b260b27532b351b251b051325021505310
private theorem box21995_15_gram211_checked : box21995_15_gram211.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram207_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram211_run (by decide +kernel)

def box21995_15_gram207 : Tree 12 := .split 2 0xb690b051 0 5 (180153353839795) box21995_15_gram208 box21995_15_gram211
private theorem box21995_15_gram207_checked : box21995_15_gram207.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram207_run box21995_15_gram207_left_eq box21995_15_gram207_right_eq box21995_15_gram208_checked box21995_15_gram211_checked

def box21995_15_gram201 : Tree 12 := .split 3 0x703232102150 1 11 (110002405984511) box21995_15_gram202 box21995_15_gram207
theorem box21995_15_gram201_checked : box21995_15_gram201.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram200_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram201_run box21995_15_gram201_left_eq box21995_15_gram201_right_eq box21995_15_gram202_checked box21995_15_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
