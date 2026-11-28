module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram117_right.bind (run row21995Orientation.signs 2 0x70327385))).map Grid.toRows)
private def box21995_12_gram129_run0 : Option (Grid 12) := box21995_12_gram129_run0Rows.map Grid.ofRows
private theorem box21995_12_gram129_run0_eq : (box21995_12_gram117_right.bind (run row21995Orientation.signs 2 0x70327385)) = box21995_12_gram129_run0 := by decide +kernel

private theorem box21995_12_gram129_run : box21995_12_gram117_right.bind (run row21995Orientation.signs 2 0x70327385) = box21995_12_gram129_run0 :=
  box21995_12_gram129_run0_eq

private def box21995_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram129_run0 0 0 1 11 (98531849589884) false).map Grid.toRows)
private def box21995_12_gram129_left : Option (Grid 12) := box21995_12_gram129_leftRows.map Grid.ofRows
private theorem box21995_12_gram129_left_eq : splitChild? row21995Orientation.signs box21995_12_gram129_run0 0 0 1 11 (98531849589884) false = box21995_12_gram129_left := by decide +kernel

private def box21995_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram129_run0 0 0 1 11 (98531849589884) true).map Grid.toRows)
private def box21995_12_gram129_right : Option (Grid 12) := box21995_12_gram129_rightRows.map Grid.ofRows
private theorem box21995_12_gram129_right_eq : splitChild? row21995Orientation.signs box21995_12_gram129_run0 0 0 1 11 (98531849589884) true = box21995_12_gram129_right := by decide +kernel

private def box21995_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram129_left.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_12_gram130_run0 : Option (Grid 12) := box21995_12_gram130_run0Rows.map Grid.ofRows
private theorem box21995_12_gram130_run0_eq : (box21995_12_gram129_left.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_12_gram130_run0 := by decide +kernel

private theorem box21995_12_gram130_run : box21995_12_gram129_left.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_12_gram130_run0 :=
  box21995_12_gram130_run0_eq

private def box21995_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram130_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram130_left : Option (Grid 12) := box21995_12_gram130_leftRows.map Grid.ofRows
private theorem box21995_12_gram130_left_eq : splitChild? row21995Orientation.signs box21995_12_gram130_run0 0 0 0 5 (181738590257781) false = box21995_12_gram130_left := by decide +kernel

private def box21995_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram130_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram130_right : Option (Grid 12) := box21995_12_gram130_rightRows.map Grid.ofRows
private theorem box21995_12_gram130_right_eq : splitChild? row21995Orientation.signs box21995_12_gram130_run0 0 0 0 5 (181738590257781) true = box21995_12_gram130_right := by decide +kernel

private def box21995_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram130_left.bind (run row21995Orientation.signs 27 0x7385815370527532713285b1b78173858153b7327532713285b17385815375327385753270327120321073857053b351b25121505310))).map Grid.toRows)
private def box21995_12_gram131_run0 : Option (Grid 12) := box21995_12_gram131_run0Rows.map Grid.ofRows
private theorem box21995_12_gram131_run0_eq : (box21995_12_gram130_left.bind (run row21995Orientation.signs 27 0x7385815370527532713285b1b78173858153b7327532713285b17385815375327385753270327120321073857053b351b25121505310)) = box21995_12_gram131_run0 := by decide +kernel

private theorem box21995_12_gram131_run : box21995_12_gram130_left.bind (run row21995Orientation.signs 27 0x7385815370527532713285b1b78173858153b7327532713285b17385815375327385753270327120321073857053b351b25121505310) = box21995_12_gram131_run0 :=
  box21995_12_gram131_run0_eq

private def box21995_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram131_run0 0 0 1 11 (95764784662752) false).map Grid.toRows)
private def box21995_12_gram131_left : Option (Grid 12) := box21995_12_gram131_leftRows.map Grid.ofRows
private theorem box21995_12_gram131_left_eq : splitChild? row21995Orientation.signs box21995_12_gram131_run0 0 0 1 11 (95764784662752) false = box21995_12_gram131_left := by decide +kernel

private def box21995_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram131_run0 0 0 1 11 (95764784662752) true).map Grid.toRows)
private def box21995_12_gram131_right : Option (Grid 12) := box21995_12_gram131_rightRows.map Grid.ofRows
private theorem box21995_12_gram131_right_eq : splitChild? row21995Orientation.signs box21995_12_gram131_run0 0 0 1 11 (95764784662752) true = box21995_12_gram131_right := by decide +kernel

private def box21995_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram131_left.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a164908361b2b732753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b732753285b1b310a8b7738598b380b38153a0b2b732753285b1b781b351b251b051))).map Grid.toRows)
private def box21995_12_gram132_run0 : Option (Grid 12) := box21995_12_gram132_run0Rows.map Grid.ofRows
private theorem box21995_12_gram132_run0_eq : (box21995_12_gram131_left.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a164908361b2b732753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b732753285b1b310a8b7738598b380b38153a0b2b732753285b1b781b351b251b051)) = box21995_12_gram132_run0 := by decide +kernel

private def box21995_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram132_run0.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a1649083))).map Grid.toRows)
private def box21995_12_gram132_run32 : Option (Grid 12) := box21995_12_gram132_run32Rows.map Grid.ofRows
private theorem box21995_12_gram132_run32_eq : (box21995_12_gram132_run0.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a1649083)) = box21995_12_gram132_run32 := by decide +kernel

private def box21995_12_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram132_run32.bind (run row21995Orientation.signs 15 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087))).map Grid.toRows)
private def box21995_12_gram132_run64 : Option (Grid 12) := box21995_12_gram132_run64Rows.map Grid.ofRows
private theorem box21995_12_gram132_run64_eq : (box21995_12_gram132_run32.bind (run row21995Orientation.signs 15 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087)) = box21995_12_gram132_run64 := by decide +kernel

private theorem box21995_12_gram132_run : box21995_12_gram131_left.bind (run row21995Orientation.signs 79 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a164908361b2b732753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b732753285b1b310a8b7738598b380b38153a0b2b732753285b1b781b351b251b051) = box21995_12_gram132_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a164908361b2b732753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b732753285b1b310a8b7738598b380b38153a0b2b732753285b1b781b351b251b051 box21995_12_gram132_run0_eq (run_from_eq row21995Orientation.signs 32 15 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a1649083 box21995_12_gram132_run32_eq (box21995_12_gram132_run64_eq))

def box21995_12_gram132 : Tree 12 := .close 79 0xb0838073b382735275b1b781b281827171ba73b8a164b751a6b071baa087a1647532a0b1a8917051b721a6b071baa0877385a1647053b7327532a0b1a891a6b0a1b0a0877385a16461b27532a0b1a6b091b0b690a8b7a0877385a164908361b2b732753285b1a6b0b6908130a8b7a187a087738598b382b380b39083b732753285b1b310a8b7738598b380b38153a0b2b732753285b1b781b351b251b051
private theorem box21995_12_gram132_checked : box21995_12_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram132_run (by decide +kernel)

private def box21995_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram131_right.bind (run row21995Orientation.signs 32 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1a8b77385a16461b2b7327532a6b0a1b091b0b690a08773859083a8b260b2753285b1b6908130a187738598b382b380b360b285b1b690b310a8b7a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram133_run0 : Option (Grid 12) := box21995_12_gram133_run0Rows.map Grid.ofRows
private theorem box21995_12_gram133_run0_eq : (box21995_12_gram131_right.bind (run row21995Orientation.signs 32 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1a8b77385a16461b2b7327532a6b0a1b091b0b690a08773859083a8b260b2753285b1b6908130a187738598b382b380b360b285b1b690b310a8b7a0b2b251b051)) = box21995_12_gram133_run0 := by decide +kernel

private def box21995_12_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram133_run0.bind (run row21995Orientation.signs 28 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1))).map Grid.toRows)
private def box21995_12_gram133_run32 : Option (Grid 12) := box21995_12_gram133_run32Rows.map Grid.ofRows
private theorem box21995_12_gram133_run32_eq : (box21995_12_gram133_run0.bind (run row21995Orientation.signs 28 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1)) = box21995_12_gram133_run32 := by decide +kernel

private theorem box21995_12_gram133_run : box21995_12_gram131_right.bind (run row21995Orientation.signs 60 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1a8b77385a16461b2b7327532a6b0a1b091b0b690a08773859083a8b260b2753285b1b6908130a187738598b382b380b360b285b1b690b310a8b7a0b2b251b051) = box21995_12_gram133_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1a8b77385a16461b2b7327532a6b0a1b091b0b690a08773859083a8b260b2753285b1b6908130a187738598b382b380b360b285b1b690b310a8b7a0b2b251b051 box21995_12_gram133_run0_eq (box21995_12_gram133_run32_eq)

def box21995_12_gram133 : Tree 12 := .close 60 0x732171ba73b8a164b751a6b071baa087a164b7327532a6b0a8b7a0877385a0b1a891b781705171baa164b7327532a6b0a08773857532a0b1a8b77385a16461b2b7327532a6b0a1b091b0b690a08773859083a8b260b2753285b1b6908130a187738598b382b380b360b285b1b690b310a8b7a0b2b251b051
private theorem box21995_12_gram133_checked : box21995_12_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram133_run (by decide +kernel)

def box21995_12_gram131 : Tree 12 := .split 27 0x7385815370527532713285b1b78173858153b7327532713285b17385815375327385753270327120321073857053b351b25121505310 1 11 (95764784662752) box21995_12_gram132 box21995_12_gram133
private theorem box21995_12_gram131_checked : box21995_12_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram131_run box21995_12_gram131_left_eq box21995_12_gram131_right_eq box21995_12_gram132_checked box21995_12_gram133_checked

private def box21995_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram130_right.bind (run row21995Orientation.signs 15 0x705275327132738575327385753270327120321073858053705321505310))).map Grid.toRows)
private def box21995_12_gram134_run0 : Option (Grid 12) := box21995_12_gram134_run0Rows.map Grid.ofRows
private theorem box21995_12_gram134_run0_eq : (box21995_12_gram130_right.bind (run row21995Orientation.signs 15 0x705275327132738575327385753270327120321073858053705321505310)) = box21995_12_gram134_run0 := by decide +kernel

private theorem box21995_12_gram134_run : box21995_12_gram130_right.bind (run row21995Orientation.signs 15 0x705275327132738575327385753270327120321073858053705321505310) = box21995_12_gram134_run0 :=
  box21995_12_gram134_run0_eq

private def box21995_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram134_run0 0 0 1 11 (95764784662752) false).map Grid.toRows)
private def box21995_12_gram134_left : Option (Grid 12) := box21995_12_gram134_leftRows.map Grid.ofRows
private theorem box21995_12_gram134_left_eq : splitChild? row21995Orientation.signs box21995_12_gram134_run0 0 0 1 11 (95764784662752) false = box21995_12_gram134_left := by decide +kernel

private def box21995_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram134_run0 0 0 1 11 (95764784662752) true).map Grid.toRows)
private def box21995_12_gram134_right : Option (Grid 12) := box21995_12_gram134_rightRows.map Grid.ofRows
private theorem box21995_12_gram134_right_eq : splitChild? row21995Orientation.signs box21995_12_gram134_run0 0 0 1 11 (95764784662752) true = box21995_12_gram134_right := by decide +kernel

private def box21995_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram134_left.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b091b0b690b460a3b8a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b310a18798b38253a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram135_run0 : Option (Grid 12) := box21995_12_gram135_run0Rows.map Grid.ofRows
private theorem box21995_12_gram135_run0_eq : (box21995_12_gram134_left.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b091b0b690b460a3b8a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b310a18798b38253a8b2a0b285b1b351b251b051)) = box21995_12_gram135_run0 := by decide +kernel

private def box21995_12_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram135_run0.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b0))).map Grid.toRows)
private def box21995_12_gram135_run32 : Option (Grid 12) := box21995_12_gram135_run32Rows.map Grid.ofRows
private theorem box21995_12_gram135_run32_eq : (box21995_12_gram135_run0.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b0)) = box21995_12_gram135_run32 := by decide +kernel

private def box21995_12_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram135_run32.bind (run row21995Orientation.signs 23 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721))).map Grid.toRows)
private def box21995_12_gram135_run64 : Option (Grid 12) := box21995_12_gram135_run64Rows.map Grid.ofRows
private theorem box21995_12_gram135_run64_eq : (box21995_12_gram135_run32.bind (run row21995Orientation.signs 23 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721)) = box21995_12_gram135_run64 := by decide +kernel

private theorem box21995_12_gram135_run : box21995_12_gram134_left.bind (run row21995Orientation.signs 87 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b091b0b690b460a3b8a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b310a18798b38253a8b2a0b285b1b351b251b051) = box21995_12_gram135_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b091b0b690b460a3b8a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b310a18798b38253a8b2a0b285b1b351b251b051 box21995_12_gram135_run0_eq (run_from_eq row21995Orientation.signs 32 23 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b0 box21995_12_gram135_run32_eq (box21995_12_gram135_run64_eq))

def box21995_12_gram135 : Tree 12 := .close 87 0xa16461727642a13276b1a2b142b1b7a1a271a6b0b4a0b46074ba71ba61a4a164a072a132a2b1a0b140b1b4a1b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1a8917051b721a6b071baa087a164a832b732a0b1a6b0a3b07385a164a2b361b27532a0b1a6b0a1b091b0b690b460a3b8a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b310a18798b38253a8b2a0b285b1b351b251b051
private theorem box21995_12_gram135_checked : box21995_12_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram135_run (by decide +kernel)

private def box21995_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram134_right.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0b690b460a187a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b27532b310738598b382b38253a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram136_run0 : Option (Grid 12) := box21995_12_gram136_run0Rows.map Grid.ofRows
private theorem box21995_12_gram136_run0_eq : (box21995_12_gram134_right.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0b690b460a187a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b27532b310738598b382b38253a0b285b1b351b251b051)) = box21995_12_gram136_run0 := by decide +kernel

private def box21995_12_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram136_run0.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0))).map Grid.toRows)
private def box21995_12_gram136_run32 : Option (Grid 12) := box21995_12_gram136_run32Rows.map Grid.ofRows
private theorem box21995_12_gram136_run32_eq : (box21995_12_gram136_run0.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0)) = box21995_12_gram136_run32 := by decide +kernel

private def box21995_12_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram136_run32.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1))).map Grid.toRows)
private def box21995_12_gram136_run64 : Option (Grid 12) := box21995_12_gram136_run64Rows.map Grid.ofRows
private theorem box21995_12_gram136_run64_eq : (box21995_12_gram136_run32.bind (run row21995Orientation.signs 32 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1)) = box21995_12_gram136_run64 := by decide +kernel

private def box21995_12_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram136_run64.bind (run row21995Orientation.signs 3 0xa16461727642))).map Grid.toRows)
private def box21995_12_gram136_run96 : Option (Grid 12) := box21995_12_gram136_run96Rows.map Grid.ofRows
private theorem box21995_12_gram136_run96_eq : (box21995_12_gram136_run64.bind (run row21995Orientation.signs 3 0xa16461727642)) = box21995_12_gram136_run96 := by decide +kernel

private theorem box21995_12_gram136_run : box21995_12_gram134_right.bind (run row21995Orientation.signs 99 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0b690b460a187a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b27532b310738598b382b38253a0b285b1b351b251b051) = box21995_12_gram136_run96 :=
  run_from_eq row21995Orientation.signs 32 67 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0b690b460a187a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b27532b310738598b382b38253a0b285b1b351b251b051 box21995_12_gram136_run0_eq (run_from_eq row21995Orientation.signs 32 35 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0 box21995_12_gram136_run32_eq (run_from_eq row21995Orientation.signs 32 3 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1 box21995_12_gram136_run64_eq (box21995_12_gram136_run96_eq)))

def box21995_12_gram136 : Tree 12 := .close 99 0xa16461727642a13276b1a2b142b1b781a271a6b0a1b0b4a074ba71ba61a4a164a072a1328132a2b1a0b140b1b4a18271b721a321a6b0b46071baa3b8a1b8a287a087a164a8b1a0b140b1b4a1a8917051b721a6b071baa1b8a187a087a164b7327532a0b1a891a6b071ba7385a1647532a0b1a6b07385a16461b2b7327532a0b1a6b0a1b091b0b690b460a187a0877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b27532b310738598b382b38253a0b285b1b351b251b051
private theorem box21995_12_gram136_checked : box21995_12_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram134_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram136_run (by decide +kernel)

def box21995_12_gram134 : Tree 12 := .split 15 0x705275327132738575327385753270327120321073858053705321505310 1 11 (95764784662752) box21995_12_gram135 box21995_12_gram136
private theorem box21995_12_gram134_checked : box21995_12_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram134_run box21995_12_gram134_left_eq box21995_12_gram134_right_eq box21995_12_gram135_checked box21995_12_gram136_checked

def box21995_12_gram130 : Tree 12 := .split 2 0x738585b1 0 5 (181738590257781) box21995_12_gram131 box21995_12_gram134
private theorem box21995_12_gram130_checked : box21995_12_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram129_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram130_run box21995_12_gram130_left_eq box21995_12_gram130_right_eq box21995_12_gram131_checked box21995_12_gram134_checked

private def box21995_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram129_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_12_gram137_run0 : Option (Grid 12) := box21995_12_gram137_run0Rows.map Grid.ofRows
private theorem box21995_12_gram137_run0_eq : (box21995_12_gram129_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_12_gram137_run0 := by decide +kernel

private theorem box21995_12_gram137_run : box21995_12_gram129_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_12_gram137_run0 :=
  box21995_12_gram137_run0_eq

private def box21995_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram137_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram137_left : Option (Grid 12) := box21995_12_gram137_leftRows.map Grid.ofRows
private theorem box21995_12_gram137_left_eq : splitChild? row21995Orientation.signs box21995_12_gram137_run0 0 0 0 5 (181738590257781) false = box21995_12_gram137_left := by decide +kernel

private def box21995_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram137_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram137_right : Option (Grid 12) := box21995_12_gram137_rightRows.map Grid.ofRows
private theorem box21995_12_gram137_right_eq : splitChild? row21995Orientation.signs box21995_12_gram137_run0 0 0 0 5 (181738590257781) true = box21995_12_gram137_right := by decide +kernel

private def box21995_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram137_left.bind (run row21995Orientation.signs 12 0x705275327132738575327032712032107385705321505310))).map Grid.toRows)
private def box21995_12_gram138_run0 : Option (Grid 12) := box21995_12_gram138_run0Rows.map Grid.ofRows
private theorem box21995_12_gram138_run0_eq : (box21995_12_gram137_left.bind (run row21995Orientation.signs 12 0x705275327132738575327032712032107385705321505310)) = box21995_12_gram138_run0 := by decide +kernel

private theorem box21995_12_gram138_run : box21995_12_gram137_left.bind (run row21995Orientation.signs 12 0x705275327132738575327032712032107385705321505310) = box21995_12_gram138_run0 :=
  box21995_12_gram138_run0_eq

private def box21995_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram138_run0 0 0 1 11 (101298914517016) false).map Grid.toRows)
private def box21995_12_gram138_left : Option (Grid 12) := box21995_12_gram138_leftRows.map Grid.ofRows
private theorem box21995_12_gram138_left_eq : splitChild? row21995Orientation.signs box21995_12_gram138_run0 0 0 1 11 (101298914517016) false = box21995_12_gram138_left := by decide +kernel

private def box21995_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram138_run0 0 0 1 11 (101298914517016) true).map Grid.toRows)
private def box21995_12_gram138_right : Option (Grid 12) := box21995_12_gram138_rightRows.map Grid.ofRows
private theorem box21995_12_gram138_right_eq : splitChild? row21995Orientation.signs box21995_12_gram138_run0 0 0 1 11 (101298914517016) true = box21995_12_gram138_right := by decide +kernel

private def box21995_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram138_left.bind (run row21995Orientation.signs 32 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532a0b1a1b073857532a091a164a6b073857532a091a16461b2a6b0b690738560b291b0b690a3b8a187a0879083a8b285b1813098b382b380b3b310a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram139_run0 : Option (Grid 12) := box21995_12_gram139_run0Rows.map Grid.ofRows
private theorem box21995_12_gram139_run0_eq : (box21995_12_gram138_left.bind (run row21995Orientation.signs 32 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532a0b1a1b073857532a091a164a6b073857532a091a16461b2a6b0b690738560b291b0b690a3b8a187a0879083a8b285b1813098b382b380b3b310a0b2b251b051)) = box21995_12_gram139_run0 := by decide +kernel

private def box21995_12_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram139_run0.bind (run row21995Orientation.signs 20 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532))).map Grid.toRows)
private def box21995_12_gram139_run32 : Option (Grid 12) := box21995_12_gram139_run32Rows.map Grid.ofRows
private theorem box21995_12_gram139_run32_eq : (box21995_12_gram139_run0.bind (run row21995Orientation.signs 20 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532)) = box21995_12_gram139_run32 := by decide +kernel

private theorem box21995_12_gram139_run : box21995_12_gram138_left.bind (run row21995Orientation.signs 52 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532a0b1a1b073857532a091a164a6b073857532a091a16461b2a6b0b690738560b291b0b690a3b8a187a0879083a8b285b1813098b382b380b3b310a0b2b251b051) = box21995_12_gram139_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532a0b1a1b073857532a091a164a6b073857532a091a16461b2a6b0b690738560b291b0b690a3b8a187a0879083a8b285b1813098b382b380b3b310a0b2b251b051 box21995_12_gram139_run0_eq (box21995_12_gram139_run32_eq)

private def box21995_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram139_run32 0 0 0 5 (179053394290695) false).map Grid.toRows)
private def box21995_12_gram139_left : Option (Grid 12) := box21995_12_gram139_leftRows.map Grid.ofRows
private theorem box21995_12_gram139_left_eq : splitChild? row21995Orientation.signs box21995_12_gram139_run32 0 0 0 5 (179053394290695) false = box21995_12_gram139_left := by decide +kernel

private def box21995_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram139_run32 0 0 0 5 (179053394290695) true).map Grid.toRows)
private def box21995_12_gram139_right : Option (Grid 12) := box21995_12_gram139_rightRows.map Grid.ofRows
private theorem box21995_12_gram139_right_eq : splitChild? row21995Orientation.signs box21995_12_gram139_run32 0 0 0 5 (179053394290695) true = box21995_12_gram139_right := by decide +kernel

private def box21995_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram139_left.bind (run row21995Orientation.signs 12 0x21a7a187a16461b28132a2b1a891a2718271b251a6b02150))).map Grid.toRows)
private def box21995_12_gram140_run0 : Option (Grid 12) := box21995_12_gram140_run0Rows.map Grid.ofRows
private theorem box21995_12_gram140_run0_eq : (box21995_12_gram139_left.bind (run row21995Orientation.signs 12 0x21a7a187a16461b28132a2b1a891a2718271b251a6b02150)) = box21995_12_gram140_run0 := by decide +kernel

private theorem box21995_12_gram140_run : box21995_12_gram139_left.bind (run row21995Orientation.signs 12 0x21a7a187a16461b28132a2b1a891a2718271b251a6b02150) = box21995_12_gram140_run0 :=
  box21995_12_gram140_run0_eq

def box21995_12_gram140 : Tree 12 := .close 12 0x21a7a187a16461b28132a2b1a891a2718271b251a6b02150
private theorem box21995_12_gram140_checked : box21995_12_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram140_run (by decide +kernel)

private def box21995_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram139_right.bind (run row21995Orientation.signs 10 0x21a7a187a16461b28132a2b1a2718271b2512150))).map Grid.toRows)
private def box21995_12_gram141_run0 : Option (Grid 12) := box21995_12_gram141_run0Rows.map Grid.ofRows
private theorem box21995_12_gram141_run0_eq : (box21995_12_gram139_right.bind (run row21995Orientation.signs 10 0x21a7a187a16461b28132a2b1a2718271b2512150)) = box21995_12_gram141_run0 := by decide +kernel

private theorem box21995_12_gram141_run : box21995_12_gram139_right.bind (run row21995Orientation.signs 10 0x21a7a187a16461b28132a2b1a2718271b2512150) = box21995_12_gram141_run0 :=
  box21995_12_gram141_run0_eq

def box21995_12_gram141 : Tree 12 := .close 10 0x21a7a187a16461b28132a2b1a2718271b2512150
private theorem box21995_12_gram141_checked : box21995_12_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram141_run (by decide +kernel)

def box21995_12_gram139 : Tree 12 := .split 52 0x71baa187a087a164a273a6b0a3b0a8b7a0877385a2b1a0b1a891b781705171baa164a6b0b7327532a0b1a1b073857532a091a164a6b073857532a091a16461b2a6b0b690738560b291b0b690a3b8a187a0879083a8b285b1813098b382b380b3b310a0b2b251b051 0 5 (179053394290695) box21995_12_gram140 box21995_12_gram141
private theorem box21995_12_gram139_checked : box21995_12_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram139_run box21995_12_gram139_left_eq box21995_12_gram139_right_eq box21995_12_gram140_checked box21995_12_gram141_checked

private def box21995_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram138_right.bind (run row21995Orientation.signs 8 0x738598b385b382b3b690b310b251b051))).map Grid.toRows)
private def box21995_12_gram142_run0 : Option (Grid 12) := box21995_12_gram142_run0Rows.map Grid.ofRows
private theorem box21995_12_gram142_run0_eq : (box21995_12_gram138_right.bind (run row21995Orientation.signs 8 0x738598b385b382b3b690b310b251b051)) = box21995_12_gram142_run0 := by decide +kernel

private theorem box21995_12_gram142_run : box21995_12_gram138_right.bind (run row21995Orientation.signs 8 0x738598b385b382b3b690b310b251b051) = box21995_12_gram142_run0 :=
  box21995_12_gram142_run0_eq

private def box21995_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram142_run0 0 0 0 5 (179053394290695) false).map Grid.toRows)
private def box21995_12_gram142_left : Option (Grid 12) := box21995_12_gram142_leftRows.map Grid.ofRows
private theorem box21995_12_gram142_left_eq : splitChild? row21995Orientation.signs box21995_12_gram142_run0 0 0 0 5 (179053394290695) false = box21995_12_gram142_left := by decide +kernel

private def box21995_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram142_run0 0 0 0 5 (179053394290695) true).map Grid.toRows)
private def box21995_12_gram142_right : Option (Grid 12) := box21995_12_gram142_rightRows.map Grid.ofRows
private theorem box21995_12_gram142_right_eq : splitChild? row21995Orientation.signs box21995_12_gram142_run0 0 0 0 5 (179053394290695) true = box21995_12_gram142_right := by decide +kernel

private def box21995_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram142_left.bind (run row21995Orientation.signs 29 0x71baa16461b2b732b781a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram143_run0 : Option (Grid 12) := box21995_12_gram143_run0Rows.map Grid.ofRows
private theorem box21995_12_gram143_run0_eq : (box21995_12_gram142_left.bind (run row21995Orientation.signs 29 0x71baa16461b2b732b781a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b73275327132b351b251b051325021505310)) = box21995_12_gram143_run0 := by decide +kernel

private theorem box21995_12_gram143_run : box21995_12_gram142_left.bind (run row21995Orientation.signs 29 0x71baa16461b2b732b781a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b73275327132b351b251b051325021505310) = box21995_12_gram143_run0 :=
  box21995_12_gram143_run0_eq

def box21995_12_gram143 : Tree 12 := .close 29 0x71baa16461b2b732b781a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b73275327132b351b251b051325021505310
private theorem box21995_12_gram143_checked : box21995_12_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram142_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram143_run (by decide +kernel)

private def box21995_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram142_right.bind (run row21995Orientation.signs 27 0x71baa187a16461b2b732b781a6b0b69071203210a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram144_run0 : Option (Grid 12) := box21995_12_gram144_run0Rows.map Grid.ofRows
private theorem box21995_12_gram144_run0_eq : (box21995_12_gram142_right.bind (run row21995Orientation.signs 27 0x71baa187a16461b2b732b781a6b0b69071203210a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b05121505310)) = box21995_12_gram144_run0 := by decide +kernel

private theorem box21995_12_gram144_run : box21995_12_gram142_right.bind (run row21995Orientation.signs 27 0x71baa187a16461b2b732b781a6b0b69071203210a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b05121505310) = box21995_12_gram144_run0 :=
  box21995_12_gram144_run0_eq

def box21995_12_gram144 : Tree 12 := .close 27 0x71baa187a16461b2b732b781a6b0b69071203210a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b05121505310
private theorem box21995_12_gram144_checked : box21995_12_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram142_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram144_run (by decide +kernel)

def box21995_12_gram142 : Tree 12 := .split 8 0x738598b385b382b3b690b310b251b051 0 5 (179053394290695) box21995_12_gram143 box21995_12_gram144
private theorem box21995_12_gram142_checked : box21995_12_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram138_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram142_run box21995_12_gram142_left_eq box21995_12_gram142_right_eq box21995_12_gram143_checked box21995_12_gram144_checked

def box21995_12_gram138 : Tree 12 := .split 12 0x705275327132738575327032712032107385705321505310 1 11 (101298914517016) box21995_12_gram139 box21995_12_gram142
private theorem box21995_12_gram138_checked : box21995_12_gram138.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram137_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram138_run box21995_12_gram138_left_eq box21995_12_gram138_right_eq box21995_12_gram139_checked box21995_12_gram142_checked

private def box21995_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram137_right.bind (run row21995Orientation.signs 15 0x705275327385753271327032712032107385908380537032325021505310))).map Grid.toRows)
private def box21995_12_gram145_run0 : Option (Grid 12) := box21995_12_gram145_run0Rows.map Grid.ofRows
private theorem box21995_12_gram145_run0_eq : (box21995_12_gram137_right.bind (run row21995Orientation.signs 15 0x705275327385753271327032712032107385908380537032325021505310)) = box21995_12_gram145_run0 := by decide +kernel

private theorem box21995_12_gram145_run : box21995_12_gram137_right.bind (run row21995Orientation.signs 15 0x705275327385753271327032712032107385908380537032325021505310) = box21995_12_gram145_run0 :=
  box21995_12_gram145_run0_eq

private def box21995_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram145_run0 0 0 1 11 (101298914517016) false).map Grid.toRows)
private def box21995_12_gram145_left : Option (Grid 12) := box21995_12_gram145_leftRows.map Grid.ofRows
private theorem box21995_12_gram145_left_eq : splitChild? row21995Orientation.signs box21995_12_gram145_run0 0 0 1 11 (101298914517016) false = box21995_12_gram145_left := by decide +kernel

private def box21995_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram145_run0 0 0 1 11 (101298914517016) true).map Grid.toRows)
private def box21995_12_gram145_right : Option (Grid 12) := box21995_12_gram145_rightRows.map Grid.ofRows
private theorem box21995_12_gram145_right_eq : splitChild? row21995Orientation.signs box21995_12_gram145_run0 0 0 1 11 (101298914517016) true = box21995_12_gram145_right := by decide +kernel

private def box21995_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram145_left.bind (run row21995Orientation.signs 32 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1a091a6b07385a164a2b361b260b27532a6b091b0b690a3b8a187a08773859083a8b260b2753285b18130738598b385b382b380b3b690b3108253a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram146_run0 : Option (Grid 12) := box21995_12_gram146_run0Rows.map Grid.ofRows
private theorem box21995_12_gram146_run0_eq : (box21995_12_gram145_left.bind (run row21995Orientation.signs 32 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1a091a6b07385a164a2b361b260b27532a6b091b0b690a3b8a187a08773859083a8b260b2753285b18130738598b385b382b380b3b690b3108253a0b2b251b051)) = box21995_12_gram146_run0 := by decide +kernel

private def box21995_12_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram146_run0.bind (run row21995Orientation.signs 32 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1))).map Grid.toRows)
private def box21995_12_gram146_run32 : Option (Grid 12) := box21995_12_gram146_run32Rows.map Grid.ofRows
private theorem box21995_12_gram146_run32_eq : (box21995_12_gram146_run0.bind (run row21995Orientation.signs 32 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1)) = box21995_12_gram146_run32 := by decide +kernel

private def box21995_12_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram146_run32.bind (run row21995Orientation.signs 18 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b1))).map Grid.toRows)
private def box21995_12_gram146_run64 : Option (Grid 12) := box21995_12_gram146_run64Rows.map Grid.ofRows
private theorem box21995_12_gram146_run64_eq : (box21995_12_gram146_run32.bind (run row21995Orientation.signs 18 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b1)) = box21995_12_gram146_run64 := by decide +kernel

private theorem box21995_12_gram146_run : box21995_12_gram145_left.bind (run row21995Orientation.signs 82 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1a091a6b07385a164a2b361b260b27532a6b091b0b690a3b8a187a08773859083a8b260b2753285b18130738598b385b382b380b3b690b3108253a0b2b251b051) = box21995_12_gram146_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1a091a6b07385a164a2b361b260b27532a6b091b0b690a3b8a187a08773859083a8b260b2753285b18130738598b385b382b380b3b690b3108253a0b2b251b051 box21995_12_gram146_run0_eq (run_from_eq row21995Orientation.signs 32 18 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1 box21995_12_gram146_run32_eq (box21995_12_gram146_run64_eq))

def box21995_12_gram146 : Tree 12 := .close 82 0x753275b1b781813071ba73b8a164813280328271b751a6b071baa087a164a8327532a0b17051b721a6b0a3b071baa0877385a164b7327532a0b1a891b7817051a6b0a1b071baa0877385a16461b2a832b7327532a0b1a6b0a3b0b6907385a1647532a0b1a091a6b07385a164a2b361b260b27532a6b091b0b690a3b8a187a08773859083a8b260b2753285b18130738598b385b382b380b3b690b3108253a0b2b251b051
private theorem box21995_12_gram146_checked : box21995_12_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram146_run (by decide +kernel)

private def box21995_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram145_right.bind (run row21995Orientation.signs 32 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0b690738560b27532a0917385a164a2b361b27532a6b091b0b690a3b8a187a08773859083a8b260b2b69098b385b382b380b360b2b690b3108253a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram147_run0 : Option (Grid 12) := box21995_12_gram147_run0Rows.map Grid.ofRows
private theorem box21995_12_gram147_run0_eq : (box21995_12_gram145_right.bind (run row21995Orientation.signs 32 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0b690738560b27532a0917385a164a2b361b27532a6b091b0b690a3b8a187a08773859083a8b260b2b69098b385b382b380b360b2b690b3108253a0b2b251b051)) = box21995_12_gram147_run0 := by decide +kernel

private def box21995_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram147_run0.bind (run row21995Orientation.signs 32 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0))).map Grid.toRows)
private def box21995_12_gram147_run32 : Option (Grid 12) := box21995_12_gram147_run32Rows.map Grid.ofRows
private theorem box21995_12_gram147_run32_eq : (box21995_12_gram147_run0.bind (run row21995Orientation.signs 32 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0)) = box21995_12_gram147_run32 := by decide +kernel

private def box21995_12_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram147_run32.bind (run row21995Orientation.signs 22 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b781))).map Grid.toRows)
private def box21995_12_gram147_run64 : Option (Grid 12) := box21995_12_gram147_run64Rows.map Grid.ofRows
private theorem box21995_12_gram147_run64_eq : (box21995_12_gram147_run32.bind (run row21995Orientation.signs 22 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b781)) = box21995_12_gram147_run64 := by decide +kernel

private theorem box21995_12_gram147_run : box21995_12_gram145_right.bind (run row21995Orientation.signs 86 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0b690738560b27532a0917385a164a2b361b27532a6b091b0b690a3b8a187a08773859083a8b260b2b69098b385b382b380b360b2b690b3108253a0b2b251b051) = box21995_12_gram147_run64 :=
  run_from_eq row21995Orientation.signs 32 54 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0b690738560b27532a0917385a164a2b361b27532a6b091b0b690a3b8a187a08773859083a8b260b2b69098b385b382b380b360b2b690b3108253a0b2b251b051 box21995_12_gram147_run0_eq (run_from_eq row21995Orientation.signs 32 22 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0 box21995_12_gram147_run32_eq (box21995_12_gram147_run64_eq))

def box21995_12_gram147 : Tree 12 := .close 86 0xb753b38253727352753275b1b781b281827171ba73b8a16481328271b721a6b071baa087a164a893a0b1b7817051b721a6b0a3b071baa087a164b7327532a0b1a8917051a6b071baa0877385a164a832b7327532a6b0a3b0a1b073857532a0b1a0917385a16461b27532a6b0b690738560b27532a0917385a164a2b361b27532a6b091b0b690a3b8a187a08773859083a8b260b2b69098b385b382b380b360b2b690b3108253a0b2b251b051
private theorem box21995_12_gram147_checked : box21995_12_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram147_run (by decide +kernel)

def box21995_12_gram145 : Tree 12 := .split 15 0x705275327385753271327032712032107385908380537032325021505310 1 11 (101298914517016) box21995_12_gram146 box21995_12_gram147
private theorem box21995_12_gram145_checked : box21995_12_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram137_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram145_run box21995_12_gram145_left_eq box21995_12_gram145_right_eq box21995_12_gram146_checked box21995_12_gram147_checked

def box21995_12_gram137 : Tree 12 := .split 3 0x98b3b310b051 0 5 (181738590257781) box21995_12_gram138 box21995_12_gram145
private theorem box21995_12_gram137_checked : box21995_12_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram129_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram137_run box21995_12_gram137_left_eq box21995_12_gram137_right_eq box21995_12_gram138_checked box21995_12_gram145_checked

def box21995_12_gram129 : Tree 12 := .split 2 0x70327385 1 11 (98531849589884) box21995_12_gram130 box21995_12_gram137
theorem box21995_12_gram129_checked : box21995_12_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram129_run box21995_12_gram129_left_eq box21995_12_gram129_right_eq box21995_12_gram130_checked box21995_12_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
