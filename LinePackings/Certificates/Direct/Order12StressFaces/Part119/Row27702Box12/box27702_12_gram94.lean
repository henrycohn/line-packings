module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12.Bounds

/-! # Gram checks for row 27702 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_12_gram94_run0 : Option (Grid 12) := box27702_12_gram94_run0Rows.map Grid.ofRows
private theorem box27702_12_gram94_run0_eq : (box27702_12_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_12_gram94_run0 := by decide +kernel

private theorem box27702_12_gram94_run : box27702_12_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_12_gram94_run0 :=
  box27702_12_gram94_run0_eq

private def box27702_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram94_run0 0 0 3 11 (-95707258298187) false).map Grid.toRows)
private def box27702_12_gram94_left : Option (Grid 12) := box27702_12_gram94_leftRows.map Grid.ofRows
private theorem box27702_12_gram94_left_eq : splitChild? row27702Orientation.signs box27702_12_gram94_run0 0 0 3 11 (-95707258298187) false = box27702_12_gram94_left := by decide +kernel

private def box27702_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram94_run0 0 0 3 11 (-95707258298187) true).map Grid.toRows)
private def box27702_12_gram94_right : Option (Grid 12) := box27702_12_gram94_rightRows.map Grid.ofRows
private theorem box27702_12_gram94_right_eq : splitChild? row27702Orientation.signs box27702_12_gram94_run0 0 0 3 11 (-95707258298187) true = box27702_12_gram94_right := by decide +kernel

private def box27702_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram94_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_12_gram95_run0 : Option (Grid 12) := box27702_12_gram95_run0Rows.map Grid.ofRows
private theorem box27702_12_gram95_run0_eq : (box27702_12_gram94_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_12_gram95_run0 := by decide +kernel

private theorem box27702_12_gram95_run : box27702_12_gram94_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_12_gram95_run0 :=
  box27702_12_gram95_run0_eq

def box27702_12_gram95 : Tree 12 := .close 1 0x43b1
private theorem box27702_12_gram95_checked : box27702_12_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram95_run (by decide +kernel)

private def box27702_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram94_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_12_gram96_run0 : Option (Grid 12) := box27702_12_gram96_run0Rows.map Grid.ofRows
private theorem box27702_12_gram96_run0_eq : (box27702_12_gram94_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_12_gram96_run0 := by decide +kernel

private theorem box27702_12_gram96_run : box27702_12_gram94_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_12_gram96_run0 :=
  box27702_12_gram96_run0_eq

private def box27702_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram96_run0 0 0 1 11 (133171637191215) false).map Grid.toRows)
private def box27702_12_gram96_left : Option (Grid 12) := box27702_12_gram96_leftRows.map Grid.ofRows
private theorem box27702_12_gram96_left_eq : splitChild? row27702Orientation.signs box27702_12_gram96_run0 0 0 1 11 (133171637191215) false = box27702_12_gram96_left := by decide +kernel

private def box27702_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram96_run0 0 0 1 11 (133171637191215) true).map Grid.toRows)
private def box27702_12_gram96_right : Option (Grid 12) := box27702_12_gram96_rightRows.map Grid.ofRows
private theorem box27702_12_gram96_right_eq : splitChild? row27702Orientation.signs box27702_12_gram96_run0 0 0 1 11 (133171637191215) true = box27702_12_gram96_right := by decide +kernel

private theorem box27702_12_gram97_run : box27702_12_gram96_left.bind (run row27702Orientation.signs 0 0x0) = box27702_12_gram96_left :=
  run_from_zero row27702Orientation.signs 0 box27702_12_gram96_left

private def box27702_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram96_left 0 0 3 11 (-73687121356766) false).map Grid.toRows)
private def box27702_12_gram97_left : Option (Grid 12) := box27702_12_gram97_leftRows.map Grid.ofRows
private theorem box27702_12_gram97_left_eq : splitChild? row27702Orientation.signs box27702_12_gram96_left 0 0 3 11 (-73687121356766) false = box27702_12_gram97_left := by decide +kernel

private def box27702_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram96_left 0 0 3 11 (-73687121356766) true).map Grid.toRows)
private def box27702_12_gram97_right : Option (Grid 12) := box27702_12_gram97_rightRows.map Grid.ofRows
private theorem box27702_12_gram97_right_eq : splitChild? row27702Orientation.signs box27702_12_gram96_left 0 0 3 11 (-73687121356766) true = box27702_12_gram97_right := by decide +kernel

private def box27702_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram97_left.bind (run row27702Orientation.signs 10 0x82308091a6b565b3403163b9a4b891b3849343b1))).map Grid.toRows)
private def box27702_12_gram98_run0 : Option (Grid 12) := box27702_12_gram98_run0Rows.map Grid.ofRows
private theorem box27702_12_gram98_run0_eq : (box27702_12_gram97_left.bind (run row27702Orientation.signs 10 0x82308091a6b565b3403163b9a4b891b3849343b1)) = box27702_12_gram98_run0 := by decide +kernel

private theorem box27702_12_gram98_run : box27702_12_gram97_left.bind (run row27702Orientation.signs 10 0x82308091a6b565b3403163b9a4b891b3849343b1) = box27702_12_gram98_run0 :=
  box27702_12_gram98_run0_eq

private def box27702_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram98_run0 0 0 1 11 (119962932009522) false).map Grid.toRows)
private def box27702_12_gram98_left : Option (Grid 12) := box27702_12_gram98_leftRows.map Grid.ofRows
private theorem box27702_12_gram98_left_eq : splitChild? row27702Orientation.signs box27702_12_gram98_run0 0 0 1 11 (119962932009522) false = box27702_12_gram98_left := by decide +kernel

private def box27702_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram98_run0 0 0 1 11 (119962932009522) true).map Grid.toRows)
private def box27702_12_gram98_right : Option (Grid 12) := box27702_12_gram98_rightRows.map Grid.ofRows
private theorem box27702_12_gram98_right_eq : splitChild? row27702Orientation.signs box27702_12_gram98_run0 0 0 1 11 (119962932009522) true = box27702_12_gram98_right := by decide +kernel

private def box27702_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram98_left.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_12_gram99_run0 : Option (Grid 12) := box27702_12_gram99_run0Rows.map Grid.ofRows
private theorem box27702_12_gram99_run0_eq : (box27702_12_gram98_left.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_12_gram99_run0 := by decide +kernel

private theorem box27702_12_gram99_run : box27702_12_gram98_left.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_12_gram99_run0 :=
  box27702_12_gram99_run0_eq

private def box27702_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram99_run0 0 0 3 11 (-84697189827477) false).map Grid.toRows)
private def box27702_12_gram99_left : Option (Grid 12) := box27702_12_gram99_leftRows.map Grid.ofRows
private theorem box27702_12_gram99_left_eq : splitChild? row27702Orientation.signs box27702_12_gram99_run0 0 0 3 11 (-84697189827477) false = box27702_12_gram99_left := by decide +kernel

private def box27702_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram99_run0 0 0 3 11 (-84697189827477) true).map Grid.toRows)
private def box27702_12_gram99_right : Option (Grid 12) := box27702_12_gram99_rightRows.map Grid.ofRows
private theorem box27702_12_gram99_right_eq : splitChild? row27702Orientation.signs box27702_12_gram99_run0 0 0 3 11 (-84697189827477) true = box27702_12_gram99_right := by decide +kernel

private def box27702_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram99_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a653a2b1a681b261534132b021b086b365b361b3b263ba5354b1b261534154b063b9a4b8a3b881b4618464b361b3b493849354b143b150b1b031))).map Grid.toRows)
private def box27702_12_gram100_run0 : Option (Grid 12) := box27702_12_gram100_run0Rows.map Grid.ofRows
private theorem box27702_12_gram100_run0_eq : (box27702_12_gram99_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a653a2b1a681b261534132b021b086b365b361b3b263ba5354b1b261534154b063b9a4b8a3b881b4618464b361b3b493849354b143b150b1b031)) = box27702_12_gram100_run0 := by decide +kernel

private def box27702_12_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram100_run0.bind (run row27702Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27702_12_gram100_run32 : Option (Grid 12) := box27702_12_gram100_run32Rows.map Grid.ofRows
private theorem box27702_12_gram100_run32_eq : (box27702_12_gram100_run0.bind (run row27702Orientation.signs 1 0xb420)) = box27702_12_gram100_run32 := by decide +kernel

private theorem box27702_12_gram100_run : box27702_12_gram99_left.bind (run row27702Orientation.signs 33 0xb42042a7b263a263a653a2b1a681b261534132b021b086b365b361b3b263ba5354b1b261534154b063b9a4b8a3b881b4618464b361b3b493849354b143b150b1b031) = box27702_12_gram100_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb42042a7b263a263a653a2b1a681b261534132b021b086b365b361b3b263ba5354b1b261534154b063b9a4b8a3b881b4618464b361b3b493849354b143b150b1b031 box27702_12_gram100_run0_eq (box27702_12_gram100_run32_eq)

def box27702_12_gram100 : Tree 12 := .close 33 0xb42042a7b263a263a653a2b1a681b261534132b021b086b365b361b3b263ba5354b1b261534154b063b9a4b8a3b881b4618464b361b3b493849354b143b150b1b031
private theorem box27702_12_gram100_checked : box27702_12_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram100_run (by decide +kernel)

private def box27702_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram99_right.bind (run row27702Orientation.signs 27 0xb263321021b0b263321021b0b263321021b08193b263a681b26121b0914086b361b390838091b26163b9618498b364b391b361b380b3))).map Grid.toRows)
private def box27702_12_gram101_run0 : Option (Grid 12) := box27702_12_gram101_run0Rows.map Grid.ofRows
private theorem box27702_12_gram101_run0_eq : (box27702_12_gram99_right.bind (run row27702Orientation.signs 27 0xb263321021b0b263321021b0b263321021b08193b263a681b26121b0914086b361b390838091b26163b9618498b364b391b361b380b3)) = box27702_12_gram101_run0 := by decide +kernel

private theorem box27702_12_gram101_run : box27702_12_gram99_right.bind (run row27702Orientation.signs 27 0xb263321021b0b263321021b0b263321021b08193b263a681b26121b0914086b361b390838091b26163b9618498b364b391b361b380b3) = box27702_12_gram101_run0 :=
  box27702_12_gram101_run0_eq

private def box27702_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram101_run0 0 0 1 11 (113358579418676) false).map Grid.toRows)
private def box27702_12_gram101_left : Option (Grid 12) := box27702_12_gram101_leftRows.map Grid.ofRows
private theorem box27702_12_gram101_left_eq : splitChild? row27702Orientation.signs box27702_12_gram101_run0 0 0 1 11 (113358579418676) false = box27702_12_gram101_left := by decide +kernel

private def box27702_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram101_run0 0 0 1 11 (113358579418676) true).map Grid.toRows)
private def box27702_12_gram101_right : Option (Grid 12) := box27702_12_gram101_rightRows.map Grid.ofRows
private theorem box27702_12_gram101_right_eq : splitChild? row27702Orientation.signs box27702_12_gram101_run0 0 0 1 11 (113358579418676) true = box27702_12_gram101_right := by decide +kernel

private def box27702_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram101_left.bind (run row27702Orientation.signs 31 0xb21021a8a274a472b042a2b182b1ba81826142b021b0b24042a781b38163a281826121b061b38193b263a2b182b121b0321061b565b391b353b1b03121b0))).map Grid.toRows)
private def box27702_12_gram102_run0 : Option (Grid 12) := box27702_12_gram102_run0Rows.map Grid.ofRows
private theorem box27702_12_gram102_run0_eq : (box27702_12_gram101_left.bind (run row27702Orientation.signs 31 0xb21021a8a274a472b042a2b182b1ba81826142b021b0b24042a781b38163a281826121b061b38193b263a2b182b121b0321061b565b391b353b1b03121b0)) = box27702_12_gram102_run0 := by decide +kernel

private theorem box27702_12_gram102_run : box27702_12_gram101_left.bind (run row27702Orientation.signs 31 0xb21021a8a274a472b042a2b182b1ba81826142b021b0b24042a781b38163a281826121b061b38193b263a2b182b121b0321061b565b391b353b1b03121b0) = box27702_12_gram102_run0 :=
  box27702_12_gram102_run0_eq

def box27702_12_gram102 : Tree 12 := .close 31 0xb21021a8a274a472b042a2b182b1ba81826142b021b0b24042a781b38163a281826121b061b38193b263a2b182b121b0321061b565b391b353b1b03121b0
private theorem box27702_12_gram102_checked : box27702_12_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram102_run (by decide +kernel)

private def box27702_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram101_right.bind (run row27702Orientation.signs 20 0x42a7a274a281a261826142b021b0a4b8a1b581b4618461b3b493849384b143b140b1ba81b041b031))).map Grid.toRows)
private def box27702_12_gram103_run0 : Option (Grid 12) := box27702_12_gram103_run0Rows.map Grid.ofRows
private theorem box27702_12_gram103_run0_eq : (box27702_12_gram101_right.bind (run row27702Orientation.signs 20 0x42a7a274a281a261826142b021b0a4b8a1b581b4618461b3b493849384b143b140b1ba81b041b031)) = box27702_12_gram103_run0 := by decide +kernel

private theorem box27702_12_gram103_run : box27702_12_gram101_right.bind (run row27702Orientation.signs 20 0x42a7a274a281a261826142b021b0a4b8a1b581b4618461b3b493849384b143b140b1ba81b041b031) = box27702_12_gram103_run0 :=
  box27702_12_gram103_run0_eq

def box27702_12_gram103 : Tree 12 := .close 20 0x42a7a274a281a261826142b021b0a4b8a1b581b4618461b3b493849384b143b140b1ba81b041b031
private theorem box27702_12_gram103_checked : box27702_12_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram103_run (by decide +kernel)

def box27702_12_gram101 : Tree 12 := .split 27 0xb263321021b0b263321021b0b263321021b08193b263a681b26121b0914086b361b390838091b26163b9618498b364b391b361b380b3 1 11 (113358579418676) box27702_12_gram102 box27702_12_gram103
private theorem box27702_12_gram101_checked : box27702_12_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram99_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram101_run box27702_12_gram101_left_eq box27702_12_gram101_right_eq box27702_12_gram102_checked box27702_12_gram103_checked

def box27702_12_gram99 : Tree 12 := .split 3 0x321021b0b031 3 11 (-84697189827477) box27702_12_gram100 box27702_12_gram101
private theorem box27702_12_gram99_checked : box27702_12_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram99_run box27702_12_gram99_left_eq box27702_12_gram99_right_eq box27702_12_gram100_checked box27702_12_gram101_checked

private def box27702_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram98_right.bind (run row27702Orientation.signs 29 0xa082a06282a1a091a981a681a281a081826121b0b26086b961b960b9a1b581b461b380b3849398439143904384b143b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_12_gram104_run0 : Option (Grid 12) := box27702_12_gram104_run0Rows.map Grid.ofRows
private theorem box27702_12_gram104_run0_eq : (box27702_12_gram98_right.bind (run row27702Orientation.signs 29 0xa082a06282a1a091a981a681a281a081826121b0b26086b961b960b9a1b581b461b380b3849398439143904384b143b140b1ba81b041b431b031)) = box27702_12_gram104_run0 := by decide +kernel

private theorem box27702_12_gram104_run : box27702_12_gram98_right.bind (run row27702Orientation.signs 29 0xa082a06282a1a091a981a681a281a081826121b0b26086b961b960b9a1b581b461b380b3849398439143904384b143b140b1ba81b041b431b031) = box27702_12_gram104_run0 :=
  box27702_12_gram104_run0_eq

def box27702_12_gram104 : Tree 12 := .close 29 0xa082a06282a1a091a981a681a281a081826121b0b26086b961b960b9a1b581b461b380b3849398439143904384b143b140b1ba81b041b431b031
private theorem box27702_12_gram104_checked : box27702_12_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram104_run (by decide +kernel)

def box27702_12_gram98 : Tree 12 := .split 10 0x82308091a6b565b3403163b9a4b891b3849343b1 1 11 (119962932009522) box27702_12_gram99 box27702_12_gram104
private theorem box27702_12_gram98_checked : box27702_12_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram98_run box27702_12_gram98_left_eq box27702_12_gram98_right_eq box27702_12_gram99_checked box27702_12_gram104_checked

private def box27702_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram97_right.bind (run row27702Orientation.signs 14 0x823086b961b8b386618498b364b3849343b163b8b386a6b586b365b3))).map Grid.toRows)
private def box27702_12_gram105_run0 : Option (Grid 12) := box27702_12_gram105_run0Rows.map Grid.ofRows
private theorem box27702_12_gram105_run0_eq : (box27702_12_gram97_right.bind (run row27702Orientation.signs 14 0x823086b961b8b386618498b364b3849343b163b8b386a6b586b365b3)) = box27702_12_gram105_run0 := by decide +kernel

private theorem box27702_12_gram105_run : box27702_12_gram97_right.bind (run row27702Orientation.signs 14 0x823086b961b8b386618498b364b3849343b163b8b386a6b586b365b3) = box27702_12_gram105_run0 :=
  box27702_12_gram105_run0_eq

private def box27702_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram105_run0 0 0 1 11 (119962932009522) false).map Grid.toRows)
private def box27702_12_gram105_left : Option (Grid 12) := box27702_12_gram105_leftRows.map Grid.ofRows
private theorem box27702_12_gram105_left_eq : splitChild? row27702Orientation.signs box27702_12_gram105_run0 0 0 1 11 (119962932009522) false = box27702_12_gram105_left := by decide +kernel

private def box27702_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_12_gram105_run0 0 0 1 11 (119962932009522) true).map Grid.toRows)
private def box27702_12_gram105_right : Option (Grid 12) := box27702_12_gram105_rightRows.map Grid.ofRows
private theorem box27702_12_gram105_right_eq : splitChild? row27702Orientation.signs box27702_12_gram105_run0 0 0 1 11 (119962932009522) true = box27702_12_gram105_right := by decide +kernel

private def box27702_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram105_left.bind (run row27702Orientation.signs 32 0x924192b021b0b290b240924042a79083a472b0428091a281826142b021b0b24042a78163a2818261b031403142b021b0a4b861b8b38691b380b38493816343b1b261b03121b086b9b38698b361b3b0319140))).map Grid.toRows)
private def box27702_12_gram106_run0 : Option (Grid 12) := box27702_12_gram106_run0Rows.map Grid.ofRows
private theorem box27702_12_gram106_run0_eq : (box27702_12_gram105_left.bind (run row27702Orientation.signs 32 0x924192b021b0b290b240924042a79083a472b0428091a281826142b021b0b24042a78163a2818261b031403142b021b0a4b861b8b38691b380b38493816343b1b261b03121b086b9b38698b361b3b0319140)) = box27702_12_gram106_run0 := by decide +kernel

private def box27702_12_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram106_run0.bind (run row27702Orientation.signs 9 0x924192b021b0b290b240924042a79083a472))).map Grid.toRows)
private def box27702_12_gram106_run32 : Option (Grid 12) := box27702_12_gram106_run32Rows.map Grid.ofRows
private theorem box27702_12_gram106_run32_eq : (box27702_12_gram106_run0.bind (run row27702Orientation.signs 9 0x924192b021b0b290b240924042a79083a472)) = box27702_12_gram106_run32 := by decide +kernel

private theorem box27702_12_gram106_run : box27702_12_gram105_left.bind (run row27702Orientation.signs 41 0x924192b021b0b290b240924042a79083a472b0428091a281826142b021b0b24042a78163a2818261b031403142b021b0a4b861b8b38691b380b38493816343b1b261b03121b086b9b38698b361b3b0319140) = box27702_12_gram106_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x924192b021b0b290b240924042a79083a472b0428091a281826142b021b0b24042a78163a2818261b031403142b021b0a4b861b8b38691b380b38493816343b1b261b03121b086b9b38698b361b3b0319140 box27702_12_gram106_run0_eq (box27702_12_gram106_run32_eq)

def box27702_12_gram106 : Tree 12 := .close 41 0x924192b021b0b290b240924042a79083a472b0428091a281826142b021b0b24042a78163a2818261b031403142b021b0a4b861b8b38691b380b38493816343b1b261b03121b086b9b38698b361b3b0319140
private theorem box27702_12_gram106_checked : box27702_12_gram106.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box27702_12_gram106_run (by decide +kernel)

private def box27702_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram105_right.bind (run row27702Orientation.signs 24 0xb42042a7b481a281b261a261826121b086b9a4b861b8a1b581b4618498b364b3b493849384b143b1ba81a681b041b031))).map Grid.toRows)
private def box27702_12_gram107_run0 : Option (Grid 12) := box27702_12_gram107_run0Rows.map Grid.ofRows
private theorem box27702_12_gram107_run0_eq : (box27702_12_gram105_right.bind (run row27702Orientation.signs 24 0xb42042a7b481a281b261a261826121b086b9a4b861b8a1b581b4618498b364b3b493849384b143b1ba81a681b041b031)) = box27702_12_gram107_run0 := by decide +kernel

private theorem box27702_12_gram107_run : box27702_12_gram105_right.bind (run row27702Orientation.signs 24 0xb42042a7b481a281b261a261826121b086b9a4b861b8a1b581b4618498b364b3b493849384b143b1ba81a681b041b031) = box27702_12_gram107_run0 :=
  box27702_12_gram107_run0_eq

def box27702_12_gram107 : Tree 12 := .close 24 0xb42042a7b481a281b261a261826121b086b9a4b861b8a1b581b4618498b364b3b493849384b143b1ba81a681b041b031
private theorem box27702_12_gram107_checked : box27702_12_gram107.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram107_run (by decide +kernel)

def box27702_12_gram105 : Tree 12 := .split 14 0x823086b961b8b386618498b364b3849343b163b8b386a6b586b365b3 1 11 (119962932009522) box27702_12_gram106 box27702_12_gram107
private theorem box27702_12_gram105_checked : box27702_12_gram105.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram105_run box27702_12_gram105_left_eq box27702_12_gram105_right_eq box27702_12_gram106_checked box27702_12_gram107_checked

def box27702_12_gram97 : Tree 12 := .split 0 0x0 3 11 (-73687121356766) box27702_12_gram98 box27702_12_gram105
private theorem box27702_12_gram97_checked : box27702_12_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box27702_12_gram97_run box27702_12_gram97_left_eq box27702_12_gram97_right_eq box27702_12_gram98_checked box27702_12_gram105_checked

private def box27702_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_12_gram96_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_12_gram108_run0 : Option (Grid 12) := box27702_12_gram108_run0Rows.map Grid.ofRows
private theorem box27702_12_gram108_run0_eq : (box27702_12_gram96_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_12_gram108_run0 := by decide +kernel

private theorem box27702_12_gram108_run : box27702_12_gram96_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_12_gram108_run0 :=
  box27702_12_gram108_run0_eq

def box27702_12_gram108 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_12_gram108_checked : box27702_12_gram108.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box27702_12_gram108_run (by decide +kernel)

def box27702_12_gram96 : Tree 12 := .split 1 0xb386 1 11 (133171637191215) box27702_12_gram97 box27702_12_gram108
private theorem box27702_12_gram96_checked : box27702_12_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram96_run box27702_12_gram96_left_eq box27702_12_gram96_right_eq box27702_12_gram97_checked box27702_12_gram108_checked

def box27702_12_gram94 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-95707258298187) box27702_12_gram95 box27702_12_gram96
theorem box27702_12_gram94_checked : box27702_12_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_12_gram94_run box27702_12_gram94_left_eq box27702_12_gram94_right_eq box27702_12_gram95_checked box27702_12_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
