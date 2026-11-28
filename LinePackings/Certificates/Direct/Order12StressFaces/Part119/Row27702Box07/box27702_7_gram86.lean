module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram0_right.bind (run row27702Orientation.signs 7 0xa1b5b184849398b143b1ba81b041))).map Grid.toRows)
private def box27702_7_gram86_run0 : Option (Grid 12) := box27702_7_gram86_run0Rows.map Grid.ofRows
private theorem box27702_7_gram86_run0_eq : (box27702_7_gram0_right.bind (run row27702Orientation.signs 7 0xa1b5b184849398b143b1ba81b041)) = box27702_7_gram86_run0 := by decide +kernel

private theorem box27702_7_gram86_run : box27702_7_gram0_right.bind (run row27702Orientation.signs 7 0xa1b5b184849398b143b1ba81b041) = box27702_7_gram86_run0 :=
  box27702_7_gram86_run0_eq

private def box27702_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram86_run0 0 0 3 11 (-99737808591973) false).map Grid.toRows)
private def box27702_7_gram86_left : Option (Grid 12) := box27702_7_gram86_leftRows.map Grid.ofRows
private theorem box27702_7_gram86_left_eq : splitChild? row27702Orientation.signs box27702_7_gram86_run0 0 0 3 11 (-99737808591973) false = box27702_7_gram86_left := by decide +kernel

private def box27702_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram86_run0 0 0 3 11 (-99737808591973) true).map Grid.toRows)
private def box27702_7_gram86_right : Option (Grid 12) := box27702_7_gram86_rightRows.map Grid.ofRows
private theorem box27702_7_gram86_right_eq : splitChild? row27702Orientation.signs box27702_7_gram86_run0 0 0 3 11 (-99737808591973) true = box27702_7_gram86_right := by decide +kernel

private def box27702_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram86_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_7_gram87_run0 : Option (Grid 12) := box27702_7_gram87_run0Rows.map Grid.ofRows
private theorem box27702_7_gram87_run0_eq : (box27702_7_gram86_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_7_gram87_run0 := by decide +kernel

private theorem box27702_7_gram87_run : box27702_7_gram86_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_7_gram87_run0 :=
  box27702_7_gram87_run0_eq

def box27702_7_gram87 : Tree 12 := .close 1 0xb031
private theorem box27702_7_gram87_checked : box27702_7_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram87_run (by decide +kernel)

private theorem box27702_7_gram88_run : box27702_7_gram86_right.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram86_right :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram86_right

private def box27702_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram86_right 0 0 1 11 (140565361684711) false).map Grid.toRows)
private def box27702_7_gram88_left : Option (Grid 12) := box27702_7_gram88_leftRows.map Grid.ofRows
private theorem box27702_7_gram88_left_eq : splitChild? row27702Orientation.signs box27702_7_gram86_right 0 0 1 11 (140565361684711) false = box27702_7_gram88_left := by decide +kernel

private def box27702_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram86_right 0 0 1 11 (140565361684711) true).map Grid.toRows)
private def box27702_7_gram88_right : Option (Grid 12) := box27702_7_gram88_rightRows.map Grid.ofRows
private theorem box27702_7_gram88_right_eq : splitChild? row27702Orientation.signs box27702_7_gram86_right 0 0 1 11 (140565361684711) true = box27702_7_gram88_right := by decide +kernel

private theorem box27702_7_gram89_run : box27702_7_gram88_left.bind (run row27702Orientation.signs 0 0x0) = box27702_7_gram88_left :=
  run_from_zero row27702Orientation.signs 0 box27702_7_gram88_left

private def box27702_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram88_left 0 0 3 11 (-73354597815171) false).map Grid.toRows)
private def box27702_7_gram89_left : Option (Grid 12) := box27702_7_gram89_leftRows.map Grid.ofRows
private theorem box27702_7_gram89_left_eq : splitChild? row27702Orientation.signs box27702_7_gram88_left 0 0 3 11 (-73354597815171) false = box27702_7_gram89_left := by decide +kernel

private def box27702_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram88_left 0 0 3 11 (-73354597815171) true).map Grid.toRows)
private def box27702_7_gram89_right : Option (Grid 12) := box27702_7_gram89_rightRows.map Grid.ofRows
private theorem box27702_7_gram89_right_eq : splitChild? row27702Orientation.signs box27702_7_gram88_left 0 0 3 11 (-73354597815171) true = box27702_7_gram89_right := by decide +kernel

private def box27702_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram89_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031))).map Grid.toRows)
private def box27702_7_gram90_run0 : Option (Grid 12) := box27702_7_gram90_run0Rows.map Grid.ofRows
private theorem box27702_7_gram90_run0_eq : (box27702_7_gram89_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031)) = box27702_7_gram90_run0 := by decide +kernel

private theorem box27702_7_gram90_run : box27702_7_gram89_left.bind (run row27702Orientation.signs 4 0x549043b150b1b031) = box27702_7_gram90_run0 :=
  box27702_7_gram90_run0_eq

private def box27702_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram90_run0 0 0 1 11 (123266424219705) false).map Grid.toRows)
private def box27702_7_gram90_left : Option (Grid 12) := box27702_7_gram90_leftRows.map Grid.ofRows
private theorem box27702_7_gram90_left_eq : splitChild? row27702Orientation.signs box27702_7_gram90_run0 0 0 1 11 (123266424219705) false = box27702_7_gram90_left := by decide +kernel

private def box27702_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram90_run0 0 0 1 11 (123266424219705) true).map Grid.toRows)
private def box27702_7_gram90_right : Option (Grid 12) := box27702_7_gram90_rightRows.map Grid.ofRows
private theorem box27702_7_gram90_right_eq : splitChild? row27702Orientation.signs box27702_7_gram90_run0 0 0 1 11 (123266424219705) true = box27702_7_gram90_right := by decide +kernel

private def box27702_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram90_left.bind (run row27702Orientation.signs 4 0x321021b054b1b031))).map Grid.toRows)
private def box27702_7_gram91_run0 : Option (Grid 12) := box27702_7_gram91_run0Rows.map Grid.ofRows
private theorem box27702_7_gram91_run0_eq : (box27702_7_gram90_left.bind (run row27702Orientation.signs 4 0x321021b054b1b031)) = box27702_7_gram91_run0 := by decide +kernel

private theorem box27702_7_gram91_run : box27702_7_gram90_left.bind (run row27702Orientation.signs 4 0x321021b054b1b031) = box27702_7_gram91_run0 :=
  box27702_7_gram91_run0_eq

private def box27702_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram91_run0 0 0 3 11 (-86546203203572) false).map Grid.toRows)
private def box27702_7_gram91_left : Option (Grid 12) := box27702_7_gram91_leftRows.map Grid.ofRows
private theorem box27702_7_gram91_left_eq : splitChild? row27702Orientation.signs box27702_7_gram91_run0 0 0 3 11 (-86546203203572) false = box27702_7_gram91_left := by decide +kernel

private def box27702_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram91_run0 0 0 3 11 (-86546203203572) true).map Grid.toRows)
private def box27702_7_gram91_right : Option (Grid 12) := box27702_7_gram91_rightRows.map Grid.ofRows
private theorem box27702_7_gram91_right_eq : splitChild? row27702Orientation.signs box27702_7_gram91_run0 0 0 3 11 (-86546203203572) true = box27702_7_gram91_right := by decide +kernel

private def box27702_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram91_left.bind (run row27702Orientation.signs 29 0xb42042a7b263a29132b021b092b6b263a981b26191403210a9b8a4b881b4618464b361b38493ba53534121b063b9a3b898b391b3b49343b1b031))).map Grid.toRows)
private def box27702_7_gram92_run0 : Option (Grid 12) := box27702_7_gram92_run0Rows.map Grid.ofRows
private theorem box27702_7_gram92_run0_eq : (box27702_7_gram91_left.bind (run row27702Orientation.signs 29 0xb42042a7b263a29132b021b092b6b263a981b26191403210a9b8a4b881b4618464b361b38493ba53534121b063b9a3b898b391b3b49343b1b031)) = box27702_7_gram92_run0 := by decide +kernel

private theorem box27702_7_gram92_run : box27702_7_gram91_left.bind (run row27702Orientation.signs 29 0xb42042a7b263a29132b021b092b6b263a981b26191403210a9b8a4b881b4618464b361b38493ba53534121b063b9a3b898b391b3b49343b1b031) = box27702_7_gram92_run0 :=
  box27702_7_gram92_run0_eq

def box27702_7_gram92 : Tree 12 := .close 29 0xb42042a7b263a29132b021b092b6b263a981b26191403210a9b8a4b881b4618464b361b38493ba53534121b063b9a3b898b391b3b49343b1b031
private theorem box27702_7_gram92_checked : box27702_7_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram92_run (by decide +kernel)

private def box27702_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram91_right.bind (run row27702Orientation.signs 4 0x849363b998b386b3))).map Grid.toRows)
private def box27702_7_gram93_run0 : Option (Grid 12) := box27702_7_gram93_run0Rows.map Grid.ofRows
private theorem box27702_7_gram93_run0_eq : (box27702_7_gram91_right.bind (run row27702Orientation.signs 4 0x849363b998b386b3)) = box27702_7_gram93_run0 := by decide +kernel

private theorem box27702_7_gram93_run : box27702_7_gram91_right.bind (run row27702Orientation.signs 4 0x849363b998b386b3) = box27702_7_gram93_run0 :=
  box27702_7_gram93_run0_eq

private def box27702_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram93_run0 0 0 1 11 (114616955487202) false).map Grid.toRows)
private def box27702_7_gram93_left : Option (Grid 12) := box27702_7_gram93_leftRows.map Grid.ofRows
private theorem box27702_7_gram93_left_eq : splitChild? row27702Orientation.signs box27702_7_gram93_run0 0 0 1 11 (114616955487202) false = box27702_7_gram93_left := by decide +kernel

private def box27702_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram93_run0 0 0 1 11 (114616955487202) true).map Grid.toRows)
private def box27702_7_gram93_right : Option (Grid 12) := box27702_7_gram93_rightRows.map Grid.ofRows
private theorem box27702_7_gram93_right_eq : splitChild? row27702Orientation.signs box27702_7_gram93_run0 0 0 1 11 (114616955487202) true = box27702_7_gram93_right := by decide +kernel

private def box27702_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram93_left.bind (run row27702Orientation.signs 27 0xb2a4ba84a274a472a2b121b0b24042a7a2b1ba81a48142b021b081b3b2638163321061b321b061b565b3b2635341321054b1b03121b0))).map Grid.toRows)
private def box27702_7_gram94_run0 : Option (Grid 12) := box27702_7_gram94_run0Rows.map Grid.ofRows
private theorem box27702_7_gram94_run0_eq : (box27702_7_gram93_left.bind (run row27702Orientation.signs 27 0xb2a4ba84a274a472a2b121b0b24042a7a2b1ba81a48142b021b081b3b2638163321061b321b061b565b3b2635341321054b1b03121b0)) = box27702_7_gram94_run0 := by decide +kernel

private theorem box27702_7_gram94_run : box27702_7_gram93_left.bind (run row27702Orientation.signs 27 0xb2a4ba84a274a472a2b121b0b24042a7a2b1ba81a48142b021b081b3b2638163321061b321b061b565b3b2635341321054b1b03121b0) = box27702_7_gram94_run0 :=
  box27702_7_gram94_run0_eq

def box27702_7_gram94 : Tree 12 := .close 27 0xb2a4ba84a274a472a2b121b0b24042a7a2b1ba81a48142b021b081b3b2638163321061b321b061b565b3b2635341321054b1b03121b0
private theorem box27702_7_gram94_checked : box27702_7_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram94_run (by decide +kernel)

private def box27702_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram93_right.bind (run row27702Orientation.signs 28 0x43b1b42042a7b263a2b132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b140b1ba81b041b031))).map Grid.toRows)
private def box27702_7_gram95_run0 : Option (Grid 12) := box27702_7_gram95_run0Rows.map Grid.ofRows
private theorem box27702_7_gram95_run0_eq : (box27702_7_gram93_right.bind (run row27702Orientation.signs 28 0x43b1b42042a7b263a2b132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b140b1ba81b041b031)) = box27702_7_gram95_run0 := by decide +kernel

private theorem box27702_7_gram95_run : box27702_7_gram93_right.bind (run row27702Orientation.signs 28 0x43b1b42042a7b263a2b132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b140b1ba81b041b031) = box27702_7_gram95_run0 :=
  box27702_7_gram95_run0_eq

def box27702_7_gram95 : Tree 12 := .close 28 0x43b1b42042a7b263a2b132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b140b1ba81b041b031
private theorem box27702_7_gram95_checked : box27702_7_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram95_run (by decide +kernel)

def box27702_7_gram93 : Tree 12 := .split 4 0x849363b998b386b3 1 11 (114616955487202) box27702_7_gram94 box27702_7_gram95
private theorem box27702_7_gram93_checked : box27702_7_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram93_run box27702_7_gram93_left_eq box27702_7_gram93_right_eq box27702_7_gram94_checked box27702_7_gram95_checked

def box27702_7_gram91 : Tree 12 := .split 4 0x321021b054b1b031 3 11 (-86546203203572) box27702_7_gram92 box27702_7_gram93
private theorem box27702_7_gram91_checked : box27702_7_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram90_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram91_run box27702_7_gram91_left_eq box27702_7_gram91_right_eq box27702_7_gram92_checked box27702_7_gram93_checked

private def box27702_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram90_right.bind (run row27702Orientation.signs 18 0xb42042a7a291a981b43121b0b310a9b8a4b8a1b581b48493914343b1ba81b041b431b031))).map Grid.toRows)
private def box27702_7_gram96_run0 : Option (Grid 12) := box27702_7_gram96_run0Rows.map Grid.ofRows
private theorem box27702_7_gram96_run0_eq : (box27702_7_gram90_right.bind (run row27702Orientation.signs 18 0xb42042a7a291a981b43121b0b310a9b8a4b8a1b581b48493914343b1ba81b041b431b031)) = box27702_7_gram96_run0 := by decide +kernel

private theorem box27702_7_gram96_run : box27702_7_gram90_right.bind (run row27702Orientation.signs 18 0xb42042a7a291a981b43121b0b310a9b8a4b8a1b581b48493914343b1ba81b041b431b031) = box27702_7_gram96_run0 :=
  box27702_7_gram96_run0_eq

def box27702_7_gram96 : Tree 12 := .close 18 0xb42042a7a291a981b43121b0b310a9b8a4b8a1b581b48493914343b1ba81b041b431b031
private theorem box27702_7_gram96_checked : box27702_7_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram90_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram96_run (by decide +kernel)

def box27702_7_gram90 : Tree 12 := .split 4 0x549043b150b1b031 1 11 (123266424219705) box27702_7_gram91 box27702_7_gram96
private theorem box27702_7_gram90_checked : box27702_7_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram89_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram90_run box27702_7_gram90_left_eq box27702_7_gram90_right_eq box27702_7_gram91_checked box27702_7_gram96_checked

private def box27702_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram89_right.bind (run row27702Orientation.signs 7 0xb38686b998b3b38663b8a6b565b3))).map Grid.toRows)
private def box27702_7_gram97_run0 : Option (Grid 12) := box27702_7_gram97_run0Rows.map Grid.ofRows
private theorem box27702_7_gram97_run0_eq : (box27702_7_gram89_right.bind (run row27702Orientation.signs 7 0xb38686b998b3b38663b8a6b565b3)) = box27702_7_gram97_run0 := by decide +kernel

private theorem box27702_7_gram97_run : box27702_7_gram89_right.bind (run row27702Orientation.signs 7 0xb38686b998b3b38663b8a6b565b3) = box27702_7_gram97_run0 :=
  box27702_7_gram97_run0_eq

private def box27702_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram97_run0 0 0 1 11 (123266424219705) false).map Grid.toRows)
private def box27702_7_gram97_left : Option (Grid 12) := box27702_7_gram97_leftRows.map Grid.ofRows
private theorem box27702_7_gram97_left_eq : splitChild? row27702Orientation.signs box27702_7_gram97_run0 0 0 1 11 (123266424219705) false = box27702_7_gram97_left := by decide +kernel

private def box27702_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram97_run0 0 0 1 11 (123266424219705) true).map Grid.toRows)
private def box27702_7_gram97_right : Option (Grid 12) := box27702_7_gram97_rightRows.map Grid.ofRows
private theorem box27702_7_gram97_right_eq : splitChild? row27702Orientation.signs box27702_7_gram97_run0 0 0 1 11 (123266424219705) true = box27702_7_gram97_right := by decide +kernel

private def box27702_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram97_left.bind (run row27702Orientation.signs 8 0x21b0b26391403210403121b043b1b031))).map Grid.toRows)
private def box27702_7_gram98_run0 : Option (Grid 12) := box27702_7_gram98_run0Rows.map Grid.ofRows
private theorem box27702_7_gram98_run0_eq : (box27702_7_gram97_left.bind (run row27702Orientation.signs 8 0x21b0b26391403210403121b043b1b031)) = box27702_7_gram98_run0 := by decide +kernel

private theorem box27702_7_gram98_run : box27702_7_gram97_left.bind (run row27702Orientation.signs 8 0x21b0b26391403210403121b043b1b031) = box27702_7_gram98_run0 :=
  box27702_7_gram98_run0_eq

private def box27702_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram98_run0 0 0 3 11 (-64536611076703) false).map Grid.toRows)
private def box27702_7_gram98_left : Option (Grid 12) := box27702_7_gram98_leftRows.map Grid.ofRows
private theorem box27702_7_gram98_left_eq : splitChild? row27702Orientation.signs box27702_7_gram98_run0 0 0 3 11 (-64536611076703) false = box27702_7_gram98_left := by decide +kernel

private def box27702_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram98_run0 0 0 3 11 (-64536611076703) true).map Grid.toRows)
private def box27702_7_gram98_right : Option (Grid 12) := box27702_7_gram98_rightRows.map Grid.ofRows
private theorem box27702_7_gram98_right_eq : splitChild? row27702Orientation.signs box27702_7_gram98_run0 0 0 3 11 (-64536611076703) true = box27702_7_gram98_right := by decide +kernel

private def box27702_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram98_left.bind (run row27702Orientation.signs 32 0x924192402130321042a792b632b440b2a472a281826121b0b24042a7a472a481a281826161b842a781b361b38193a2b142b021b0a4b861b5ba8585b365b382b391b384938563b26353b143b1b0313210))).map Grid.toRows)
private def box27702_7_gram99_run0 : Option (Grid 12) := box27702_7_gram99_run0Rows.map Grid.ofRows
private theorem box27702_7_gram99_run0_eq : (box27702_7_gram98_left.bind (run row27702Orientation.signs 32 0x924192402130321042a792b632b440b2a472a281826121b0b24042a7a472a481a281826161b842a781b361b38193a2b142b021b0a4b861b5ba8585b365b382b391b384938563b26353b143b1b0313210)) = box27702_7_gram99_run0 := by decide +kernel

private def box27702_7_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram99_run0.bind (run row27702Orientation.signs 8 0x924192402130321042a792b632b440b2))).map Grid.toRows)
private def box27702_7_gram99_run32 : Option (Grid 12) := box27702_7_gram99_run32Rows.map Grid.ofRows
private theorem box27702_7_gram99_run32_eq : (box27702_7_gram99_run0.bind (run row27702Orientation.signs 8 0x924192402130321042a792b632b440b2)) = box27702_7_gram99_run32 := by decide +kernel

private theorem box27702_7_gram99_run : box27702_7_gram98_left.bind (run row27702Orientation.signs 40 0x924192402130321042a792b632b440b2a472a281826121b0b24042a7a472a481a281826161b842a781b361b38193a2b142b021b0a4b861b5ba8585b365b382b391b384938563b26353b143b1b0313210) = box27702_7_gram99_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x924192402130321042a792b632b440b2a472a281826121b0b24042a7a472a481a281826161b842a781b361b38193a2b142b021b0a4b861b5ba8585b365b382b391b384938563b26353b143b1b0313210 box27702_7_gram99_run0_eq (box27702_7_gram99_run32_eq)

def box27702_7_gram99 : Tree 12 := .close 40 0x924192402130321042a792b632b440b2a472a281826121b0b24042a7a472a481a281826161b842a781b361b38193a2b142b021b0a4b861b5ba8585b365b382b391b384938563b26353b143b1b0313210
private theorem box27702_7_gram99_checked : box27702_7_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram98_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram99_run (by decide +kernel)

private def box27702_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram98_right.bind (run row27702Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27702_7_gram100_run0 : Option (Grid 12) := box27702_7_gram100_run0Rows.map Grid.ofRows
private theorem box27702_7_gram100_run0_eq : (box27702_7_gram98_right.bind (run row27702Orientation.signs 1 0x98b3)) = box27702_7_gram100_run0 := by decide +kernel

private theorem box27702_7_gram100_run : box27702_7_gram98_right.bind (run row27702Orientation.signs 1 0x98b3) = box27702_7_gram100_run0 :=
  box27702_7_gram100_run0_eq

def box27702_7_gram100 : Tree 12 := .close 1 0x98b3
private theorem box27702_7_gram100_checked : box27702_7_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram98_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram100_run (by decide +kernel)

def box27702_7_gram98 : Tree 12 := .split 8 0x21b0b26391403210403121b043b1b031 3 11 (-64536611076703) box27702_7_gram99 box27702_7_gram100
private theorem box27702_7_gram98_checked : box27702_7_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram98_run box27702_7_gram98_left_eq box27702_7_gram98_right_eq box27702_7_gram99_checked box27702_7_gram100_checked

private def box27702_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram97_right.bind (run row27702Orientation.signs 32 0xb290b240924042a790838091b481a26142b021b0914081b4618464b3b263a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_7_gram101_run0 : Option (Grid 12) := box27702_7_gram101_run0Rows.map Grid.ofRows
private theorem box27702_7_gram101_run0_eq : (box27702_7_gram97_right.bind (run row27702Orientation.signs 32 0xb290b240924042a790838091b481a26142b021b0914081b4618464b3b263a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031)) = box27702_7_gram101_run0 := by decide +kernel

private def box27702_7_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram101_run0.bind (run row27702Orientation.signs 2 0xb290b240))).map Grid.toRows)
private def box27702_7_gram101_run32 : Option (Grid 12) := box27702_7_gram101_run32Rows.map Grid.ofRows
private theorem box27702_7_gram101_run32_eq : (box27702_7_gram101_run0.bind (run row27702Orientation.signs 2 0xb290b240)) = box27702_7_gram101_run32 := by decide +kernel

private theorem box27702_7_gram101_run : box27702_7_gram97_right.bind (run row27702Orientation.signs 34 0xb290b240924042a790838091b481a26142b021b0914081b4618464b3b263a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031) = box27702_7_gram101_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb290b240924042a790838091b481a26142b021b0914081b4618464b3b263a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031 box27702_7_gram101_run0_eq (box27702_7_gram101_run32_eq)

def box27702_7_gram101 : Tree 12 := .close 34 0xb290b240924042a790838091b481a26142b021b0914081b4618464b3b263a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_7_gram101_checked : box27702_7_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram101_run (by decide +kernel)

def box27702_7_gram97 : Tree 12 := .split 7 0xb38686b998b3b38663b8a6b565b3 1 11 (123266424219705) box27702_7_gram98 box27702_7_gram101
private theorem box27702_7_gram97_checked : box27702_7_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram89_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram97_run box27702_7_gram97_left_eq box27702_7_gram97_right_eq box27702_7_gram98_checked box27702_7_gram101_checked

def box27702_7_gram89 : Tree 12 := .split 0 0x0 3 11 (-73354597815171) box27702_7_gram90 box27702_7_gram97
private theorem box27702_7_gram89_checked : box27702_7_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram88_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram89_run box27702_7_gram89_left_eq box27702_7_gram89_right_eq box27702_7_gram90_checked box27702_7_gram97_checked

private def box27702_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram88_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_7_gram102_run0 : Option (Grid 12) := box27702_7_gram102_run0Rows.map Grid.ofRows
private theorem box27702_7_gram102_run0_eq : (box27702_7_gram88_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_7_gram102_run0 := by decide +kernel

private theorem box27702_7_gram102_run : box27702_7_gram88_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_7_gram102_run0 :=
  box27702_7_gram102_run0_eq

def box27702_7_gram102 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_7_gram102_checked : box27702_7_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram102_run (by decide +kernel)

def box27702_7_gram88 : Tree 12 := .split 0 0x0 1 11 (140565361684711) box27702_7_gram89 box27702_7_gram102
private theorem box27702_7_gram88_checked : box27702_7_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram88_run box27702_7_gram88_left_eq box27702_7_gram88_right_eq box27702_7_gram89_checked box27702_7_gram102_checked

def box27702_7_gram86 : Tree 12 := .split 7 0xa1b5b184849398b143b1ba81b041 3 11 (-99737808591973) box27702_7_gram87 box27702_7_gram88
theorem box27702_7_gram86_checked : box27702_7_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram86_run box27702_7_gram86_left_eq box27702_7_gram86_right_eq box27702_7_gram87_checked box27702_7_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
