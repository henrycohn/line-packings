module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_11_gram90_run0 : Option (Grid 12) := box27702_11_gram90_run0Rows.map Grid.ofRows
private theorem box27702_11_gram90_run0_eq : (box27702_11_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_11_gram90_run0 := by decide +kernel

private theorem box27702_11_gram90_run : box27702_11_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_11_gram90_run0 :=
  box27702_11_gram90_run0_eq

private def box27702_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram90_run0 0 0 3 11 (-96961414824947) false).map Grid.toRows)
private def box27702_11_gram90_left : Option (Grid 12) := box27702_11_gram90_leftRows.map Grid.ofRows
private theorem box27702_11_gram90_left_eq : splitChild? row27702Orientation.signs box27702_11_gram90_run0 0 0 3 11 (-96961414824947) false = box27702_11_gram90_left := by decide +kernel

private def box27702_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram90_run0 0 0 3 11 (-96961414824947) true).map Grid.toRows)
private def box27702_11_gram90_right : Option (Grid 12) := box27702_11_gram90_rightRows.map Grid.ofRows
private theorem box27702_11_gram90_right_eq : splitChild? row27702Orientation.signs box27702_11_gram90_run0 0 0 3 11 (-96961414824947) true = box27702_11_gram90_right := by decide +kernel

private def box27702_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram90_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_11_gram91_run0 : Option (Grid 12) := box27702_11_gram91_run0Rows.map Grid.ofRows
private theorem box27702_11_gram91_run0_eq : (box27702_11_gram90_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_11_gram91_run0 := by decide +kernel

private theorem box27702_11_gram91_run : box27702_11_gram90_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_11_gram91_run0 :=
  box27702_11_gram91_run0_eq

def box27702_11_gram91 : Tree 12 := .close 1 0xb031
private theorem box27702_11_gram91_checked : box27702_11_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram91_run (by decide +kernel)

private def box27702_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram90_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_11_gram92_run0 : Option (Grid 12) := box27702_11_gram92_run0Rows.map Grid.ofRows
private theorem box27702_11_gram92_run0_eq : (box27702_11_gram90_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_11_gram92_run0 := by decide +kernel

private theorem box27702_11_gram92_run : box27702_11_gram90_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_11_gram92_run0 :=
  box27702_11_gram92_run0_eq

private def box27702_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram92_run0 0 0 1 11 (134762532106682) false).map Grid.toRows)
private def box27702_11_gram92_left : Option (Grid 12) := box27702_11_gram92_leftRows.map Grid.ofRows
private theorem box27702_11_gram92_left_eq : splitChild? row27702Orientation.signs box27702_11_gram92_run0 0 0 1 11 (134762532106682) false = box27702_11_gram92_left := by decide +kernel

private def box27702_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram92_run0 0 0 1 11 (134762532106682) true).map Grid.toRows)
private def box27702_11_gram92_right : Option (Grid 12) := box27702_11_gram92_rightRows.map Grid.ofRows
private theorem box27702_11_gram92_right_eq : splitChild? row27702Orientation.signs box27702_11_gram92_run0 0 0 1 11 (134762532106682) true = box27702_11_gram92_right := by decide +kernel

private theorem box27702_11_gram93_run : box27702_11_gram92_left.bind (run row27702Orientation.signs 0 0x0) = box27702_11_gram92_left :=
  run_from_zero row27702Orientation.signs 0 box27702_11_gram92_left

private def box27702_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram92_left 0 0 3 11 (-73667910941446) false).map Grid.toRows)
private def box27702_11_gram93_left : Option (Grid 12) := box27702_11_gram93_leftRows.map Grid.ofRows
private theorem box27702_11_gram93_left_eq : splitChild? row27702Orientation.signs box27702_11_gram92_left 0 0 3 11 (-73667910941446) false = box27702_11_gram93_left := by decide +kernel

private def box27702_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram92_left 0 0 3 11 (-73667910941446) true).map Grid.toRows)
private def box27702_11_gram93_right : Option (Grid 12) := box27702_11_gram93_rightRows.map Grid.ofRows
private theorem box27702_11_gram93_right_eq : splitChild? row27702Orientation.signs box27702_11_gram92_left 0 0 3 11 (-73667910941446) true = box27702_11_gram93_right := by decide +kernel

private def box27702_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram93_left.bind (run row27702Orientation.signs 7 0xa6b565b3403163b9a4b8849343b1))).map Grid.toRows)
private def box27702_11_gram94_run0 : Option (Grid 12) := box27702_11_gram94_run0Rows.map Grid.ofRows
private theorem box27702_11_gram94_run0_eq : (box27702_11_gram93_left.bind (run row27702Orientation.signs 7 0xa6b565b3403163b9a4b8849343b1)) = box27702_11_gram94_run0 := by decide +kernel

private theorem box27702_11_gram94_run : box27702_11_gram93_left.bind (run row27702Orientation.signs 7 0xa6b565b3403163b9a4b8849343b1) = box27702_11_gram94_run0 :=
  box27702_11_gram94_run0_eq

private def box27702_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram94_run0 0 0 1 11 (120685220840684) false).map Grid.toRows)
private def box27702_11_gram94_left : Option (Grid 12) := box27702_11_gram94_leftRows.map Grid.ofRows
private theorem box27702_11_gram94_left_eq : splitChild? row27702Orientation.signs box27702_11_gram94_run0 0 0 1 11 (120685220840684) false = box27702_11_gram94_left := by decide +kernel

private def box27702_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram94_run0 0 0 1 11 (120685220840684) true).map Grid.toRows)
private def box27702_11_gram94_right : Option (Grid 12) := box27702_11_gram94_rightRows.map Grid.ofRows
private theorem box27702_11_gram94_right_eq : splitChild? row27702Orientation.signs box27702_11_gram94_run0 0 0 1 11 (120685220840684) true = box27702_11_gram94_right := by decide +kernel

private def box27702_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram94_left.bind (run row27702Orientation.signs 5 0x321021b0541050b1b031))).map Grid.toRows)
private def box27702_11_gram95_run0 : Option (Grid 12) := box27702_11_gram95_run0Rows.map Grid.ofRows
private theorem box27702_11_gram95_run0_eq : (box27702_11_gram94_left.bind (run row27702Orientation.signs 5 0x321021b0541050b1b031)) = box27702_11_gram95_run0 := by decide +kernel

private theorem box27702_11_gram95_run : box27702_11_gram94_left.bind (run row27702Orientation.signs 5 0x321021b0541050b1b031) = box27702_11_gram95_run0 :=
  box27702_11_gram95_run0_eq

private def box27702_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram95_run0 0 0 3 11 (-85314662883197) false).map Grid.toRows)
private def box27702_11_gram95_left : Option (Grid 12) := box27702_11_gram95_leftRows.map Grid.ofRows
private theorem box27702_11_gram95_left_eq : splitChild? row27702Orientation.signs box27702_11_gram95_run0 0 0 3 11 (-85314662883197) false = box27702_11_gram95_left := by decide +kernel

private def box27702_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram95_run0 0 0 3 11 (-85314662883197) true).map Grid.toRows)
private def box27702_11_gram95_right : Option (Grid 12) := box27702_11_gram95_rightRows.map Grid.ofRows
private theorem box27702_11_gram95_right_eq : splitChild? row27702Orientation.signs box27702_11_gram95_run0 0 0 3 11 (-85314662883197) true = box27702_11_gram95_right := by decide +kernel

private def box27702_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram95_left.bind (run row27702Orientation.signs 27 0xb42042a7a263a653a2b1b26132b021b0a4b8618465b361b38493b263ba53b261534163b9a3b8618498b364b361b354b143b1b431b031))).map Grid.toRows)
private def box27702_11_gram96_run0 : Option (Grid 12) := box27702_11_gram96_run0Rows.map Grid.ofRows
private theorem box27702_11_gram96_run0_eq : (box27702_11_gram95_left.bind (run row27702Orientation.signs 27 0xb42042a7a263a653a2b1b26132b021b0a4b8618465b361b38493b263ba53b261534163b9a3b8618498b364b361b354b143b1b431b031)) = box27702_11_gram96_run0 := by decide +kernel

private theorem box27702_11_gram96_run : box27702_11_gram95_left.bind (run row27702Orientation.signs 27 0xb42042a7a263a653a2b1b26132b021b0a4b8618465b361b38493b263ba53b261534163b9a3b8618498b364b361b354b143b1b431b031) = box27702_11_gram96_run0 :=
  box27702_11_gram96_run0_eq

def box27702_11_gram96 : Tree 12 := .close 27 0xb42042a7a263a653a2b1b26132b021b0a4b8618465b361b38493b263ba53b261534163b9a3b8618498b364b361b354b143b1b431b031
private theorem box27702_11_gram96_checked : box27702_11_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram96_run (by decide +kernel)

private def box27702_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram95_right.bind (run row27702Orientation.signs 12 0x9140823086b361b39083809163b9618498b364b391b380b3))).map Grid.toRows)
private def box27702_11_gram97_run0 : Option (Grid 12) := box27702_11_gram97_run0Rows.map Grid.ofRows
private theorem box27702_11_gram97_run0_eq : (box27702_11_gram95_right.bind (run row27702Orientation.signs 12 0x9140823086b361b39083809163b9618498b364b391b380b3)) = box27702_11_gram97_run0 := by decide +kernel

private theorem box27702_11_gram97_run : box27702_11_gram95_right.bind (run row27702Orientation.signs 12 0x9140823086b361b39083809163b9618498b364b391b380b3) = box27702_11_gram97_run0 :=
  box27702_11_gram97_run0_eq

private def box27702_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram97_run0 0 0 1 11 (113646565207685) false).map Grid.toRows)
private def box27702_11_gram97_left : Option (Grid 12) := box27702_11_gram97_leftRows.map Grid.ofRows
private theorem box27702_11_gram97_left_eq : splitChild? row27702Orientation.signs box27702_11_gram97_run0 0 0 1 11 (113646565207685) false = box27702_11_gram97_left := by decide +kernel

private def box27702_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram97_run0 0 0 1 11 (113646565207685) true).map Grid.toRows)
private def box27702_11_gram97_right : Option (Grid 12) := box27702_11_gram97_rightRows.map Grid.ofRows
private theorem box27702_11_gram97_right_eq : splitChild? row27702Orientation.signs box27702_11_gram97_run0 0 0 1 11 (113646565207685) true = box27702_11_gram97_right := by decide +kernel

private def box27702_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram97_left.bind (run row27702Orientation.signs 32 0x924192b021b0b240924042a7a274a472a281826142b021b0b24042a781b38163a281a261826121b061b3b263a681321061b565b38193534121b091b3b26354b1b261b031))).map Grid.toRows)
private def box27702_11_gram98_run0 : Option (Grid 12) := box27702_11_gram98_run0Rows.map Grid.ofRows
private theorem box27702_11_gram98_run0_eq : (box27702_11_gram97_left.bind (run row27702Orientation.signs 32 0x924192b021b0b240924042a7a274a472a281826142b021b0b24042a781b38163a281a261826121b061b3b263a681321061b565b38193534121b091b3b26354b1b261b031)) = box27702_11_gram98_run0 := by decide +kernel

private def box27702_11_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram98_run0.bind (run row27702Orientation.signs 2 0x924192b0))).map Grid.toRows)
private def box27702_11_gram98_run32 : Option (Grid 12) := box27702_11_gram98_run32Rows.map Grid.ofRows
private theorem box27702_11_gram98_run32_eq : (box27702_11_gram98_run0.bind (run row27702Orientation.signs 2 0x924192b0)) = box27702_11_gram98_run32 := by decide +kernel

private theorem box27702_11_gram98_run : box27702_11_gram97_left.bind (run row27702Orientation.signs 34 0x924192b021b0b240924042a7a274a472a281826142b021b0b24042a781b38163a281a261826121b061b3b263a681321061b565b38193534121b091b3b26354b1b261b031) = box27702_11_gram98_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x924192b021b0b240924042a7a274a472a281826142b021b0b24042a781b38163a281a261826121b061b3b263a681321061b565b38193534121b091b3b26354b1b261b031 box27702_11_gram98_run0_eq (box27702_11_gram98_run32_eq)

def box27702_11_gram98 : Tree 12 := .close 34 0x924192b021b0b240924042a7a274a472a281826142b021b0b24042a781b38163a281a261826121b061b3b263a681321061b565b38193534121b091b3b26354b1b261b031
private theorem box27702_11_gram98_checked : box27702_11_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram97_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram98_run (by decide +kernel)

private def box27702_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram97_right.bind (run row27702Orientation.signs 24 0xb42042a7b263a281a261826132b021b0a681b26121b0a4b8a1b581b4618464b361b3849384b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_11_gram99_run0 : Option (Grid 12) := box27702_11_gram99_run0Rows.map Grid.ofRows
private theorem box27702_11_gram99_run0_eq : (box27702_11_gram97_right.bind (run row27702Orientation.signs 24 0xb42042a7b263a281a261826132b021b0a681b26121b0a4b8a1b581b4618464b361b3849384b143b1ba81b041b431b031)) = box27702_11_gram99_run0 := by decide +kernel

private theorem box27702_11_gram99_run : box27702_11_gram97_right.bind (run row27702Orientation.signs 24 0xb42042a7b263a281a261826132b021b0a681b26121b0a4b8a1b581b4618464b361b3849384b143b1ba81b041b431b031) = box27702_11_gram99_run0 :=
  box27702_11_gram99_run0_eq

def box27702_11_gram99 : Tree 12 := .close 24 0xb42042a7b263a281a261826132b021b0a681b26121b0a4b8a1b581b4618464b361b3849384b143b1ba81b041b431b031
private theorem box27702_11_gram99_checked : box27702_11_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram99_run (by decide +kernel)

def box27702_11_gram97 : Tree 12 := .split 12 0x9140823086b361b39083809163b9618498b364b391b380b3 1 11 (113646565207685) box27702_11_gram98 box27702_11_gram99
private theorem box27702_11_gram97_checked : box27702_11_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram95_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram97_run box27702_11_gram97_left_eq box27702_11_gram97_right_eq box27702_11_gram98_checked box27702_11_gram99_checked

def box27702_11_gram95 : Tree 12 := .split 5 0x321021b0541050b1b031 3 11 (-85314662883197) box27702_11_gram96 box27702_11_gram97
private theorem box27702_11_gram95_checked : box27702_11_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram95_run box27702_11_gram95_left_eq box27702_11_gram95_right_eq box27702_11_gram96_checked box27702_11_gram97_checked

private def box27702_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram94_right.bind (run row27702Orientation.signs 32 0x106360a2a082a06282a1a091a981a681a281a081826121b0b260821086b961b960b9a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_11_gram100_run0 : Option (Grid 12) := box27702_11_gram100_run0Rows.map Grid.ofRows
private theorem box27702_11_gram100_run0_eq : (box27702_11_gram94_right.bind (run row27702Orientation.signs 32 0x106360a2a082a06282a1a091a981a681a281a081826121b0b260821086b961b960b9a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031)) = box27702_11_gram100_run0 := by decide +kernel

private theorem box27702_11_gram100_run : box27702_11_gram94_right.bind (run row27702Orientation.signs 32 0x106360a2a082a06282a1a091a981a681a281a081826121b0b260821086b961b960b9a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031) = box27702_11_gram100_run0 :=
  box27702_11_gram100_run0_eq

def box27702_11_gram100 : Tree 12 := .close 32 0x106360a2a082a06282a1a091a981a681a281a081826121b0b260821086b961b960b9a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031
private theorem box27702_11_gram100_checked : box27702_11_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram100_run (by decide +kernel)

def box27702_11_gram94 : Tree 12 := .split 7 0xa6b565b3403163b9a4b8849343b1 1 11 (120685220840684) box27702_11_gram95 box27702_11_gram100
private theorem box27702_11_gram94_checked : box27702_11_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram94_run box27702_11_gram94_left_eq box27702_11_gram94_right_eq box27702_11_gram95_checked box27702_11_gram100_checked

private def box27702_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram93_right.bind (run row27702Orientation.signs 17 0xb031403186b9b386618498b364b3849343b186b961b8b38663b8a6b598b386b365b3))).map Grid.toRows)
private def box27702_11_gram101_run0 : Option (Grid 12) := box27702_11_gram101_run0Rows.map Grid.ofRows
private theorem box27702_11_gram101_run0_eq : (box27702_11_gram93_right.bind (run row27702Orientation.signs 17 0xb031403186b9b386618498b364b3849343b186b961b8b38663b8a6b598b386b365b3)) = box27702_11_gram101_run0 := by decide +kernel

private theorem box27702_11_gram101_run : box27702_11_gram93_right.bind (run row27702Orientation.signs 17 0xb031403186b9b386618498b364b3849343b186b961b8b38663b8a6b598b386b365b3) = box27702_11_gram101_run0 :=
  box27702_11_gram101_run0_eq

private def box27702_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram101_run0 0 0 1 11 (120685220840684) false).map Grid.toRows)
private def box27702_11_gram101_left : Option (Grid 12) := box27702_11_gram101_leftRows.map Grid.ofRows
private theorem box27702_11_gram101_left_eq : splitChild? row27702Orientation.signs box27702_11_gram101_run0 0 0 1 11 (120685220840684) false = box27702_11_gram101_left := by decide +kernel

private def box27702_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram101_run0 0 0 1 11 (120685220840684) true).map Grid.toRows)
private def box27702_11_gram101_right : Option (Grid 12) := box27702_11_gram101_rightRows.map Grid.ofRows
private theorem box27702_11_gram101_right_eq : splitChild? row27702Orientation.signs box27702_11_gram101_run0 0 0 1 11 (120685220840684) true = box27702_11_gram101_right := by decide +kernel

private def box27702_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram101_left.bind (run row27702Orientation.signs 32 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263816343b1a481a2818261b031403121b0321086b961b8b38698b38493b263816343b1b261a2613261b03121b08230321086b9b38698b361b3a681b03121b09140))).map Grid.toRows)
private def box27702_11_gram102_run0 : Option (Grid 12) := box27702_11_gram102_run0Rows.map Grid.ofRows
private theorem box27702_11_gram102_run0_eq : (box27702_11_gram101_left.bind (run row27702Orientation.signs 32 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263816343b1a481a2818261b031403121b0321086b961b8b38698b38493b263816343b1b261a2613261b03121b08230321086b9b38698b361b3a681b03121b09140)) = box27702_11_gram102_run0 := by decide +kernel

private def box27702_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram102_run0.bind (run row27702Orientation.signs 28 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263))).map Grid.toRows)
private def box27702_11_gram102_run32 : Option (Grid 12) := box27702_11_gram102_run32Rows.map Grid.ofRows
private theorem box27702_11_gram102_run32_eq : (box27702_11_gram102_run0.bind (run row27702Orientation.signs 28 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263)) = box27702_11_gram102_run32 := by decide +kernel

private theorem box27702_11_gram102_run : box27702_11_gram101_left.bind (run row27702Orientation.signs 60 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263816343b1a481a2818261b031403121b0321086b961b8b38698b38493b263816343b1b261a2613261b03121b08230321086b9b38698b361b3a681b03121b09140) = box27702_11_gram102_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263816343b1a481a2818261b031403121b0321086b961b8b38698b38493b263816343b1b261a2613261b03121b08230321086b9b38698b361b3a681b03121b09140 box27702_11_gram102_run0_eq (box27702_11_gram102_run32_eq)

def box27702_11_gram102 : Tree 12 := .close 60 0x924192402130321042a732b4a28121b0b240824042a792b69083a47282a18091a481a281826142b021b0b24061b842a791b380b38493b263816343b1a481a2818261b031403121b0321086b961b8b38698b38493b263816343b1b261a2613261b03121b08230321086b9b38698b361b3a681b03121b09140
private theorem box27702_11_gram102_checked : box27702_11_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram101_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram102_run (by decide +kernel)

private def box27702_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram101_right.bind (run row27702Orientation.signs 22 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b480946184849384b143b1ba81a681b041b031))).map Grid.toRows)
private def box27702_11_gram103_run0 : Option (Grid 12) := box27702_11_gram103_run0Rows.map Grid.ofRows
private theorem box27702_11_gram103_run0_eq : (box27702_11_gram101_right.bind (run row27702Orientation.signs 22 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b480946184849384b143b1ba81a681b041b031)) = box27702_11_gram103_run0 := by decide +kernel

private theorem box27702_11_gram103_run : box27702_11_gram101_right.bind (run row27702Orientation.signs 22 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b480946184849384b143b1ba81a681b041b031) = box27702_11_gram103_run0 :=
  box27702_11_gram103_run0_eq

def box27702_11_gram103 : Tree 12 := .close 22 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b480946184849384b143b1ba81a681b041b031
private theorem box27702_11_gram103_checked : box27702_11_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram103_run (by decide +kernel)

def box27702_11_gram101 : Tree 12 := .split 17 0xb031403186b9b386618498b364b3849343b186b961b8b38663b8a6b598b386b365b3 1 11 (120685220840684) box27702_11_gram102 box27702_11_gram103
private theorem box27702_11_gram101_checked : box27702_11_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram101_run box27702_11_gram101_left_eq box27702_11_gram101_right_eq box27702_11_gram102_checked box27702_11_gram103_checked

def box27702_11_gram93 : Tree 12 := .split 0 0x0 3 11 (-73667910941446) box27702_11_gram94 box27702_11_gram101
private theorem box27702_11_gram93_checked : box27702_11_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram93_run box27702_11_gram93_left_eq box27702_11_gram93_right_eq box27702_11_gram94_checked box27702_11_gram101_checked

private def box27702_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram92_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_11_gram104_run0 : Option (Grid 12) := box27702_11_gram104_run0Rows.map Grid.ofRows
private theorem box27702_11_gram104_run0_eq : (box27702_11_gram92_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_11_gram104_run0 := by decide +kernel

private theorem box27702_11_gram104_run : box27702_11_gram92_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_11_gram104_run0 :=
  box27702_11_gram104_run0_eq

def box27702_11_gram104 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_11_gram104_checked : box27702_11_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram104_run (by decide +kernel)

def box27702_11_gram92 : Tree 12 := .split 1 0xb386 1 11 (134762532106682) box27702_11_gram93 box27702_11_gram104
private theorem box27702_11_gram92_checked : box27702_11_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram92_run box27702_11_gram92_left_eq box27702_11_gram92_right_eq box27702_11_gram93_checked box27702_11_gram104_checked

def box27702_11_gram90 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-96961414824947) box27702_11_gram91 box27702_11_gram92
theorem box27702_11_gram90_checked : box27702_11_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram90_run box27702_11_gram90_left_eq box27702_11_gram90_right_eq box27702_11_gram91_checked box27702_11_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
