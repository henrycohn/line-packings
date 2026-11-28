module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_13_gram98_run0 : Option (Grid 12) := box27702_13_gram98_run0Rows.map Grid.ofRows
private theorem box27702_13_gram98_run0_eq : (box27702_13_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_13_gram98_run0 := by decide +kernel

private theorem box27702_13_gram98_run : box27702_13_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_13_gram98_run0 :=
  box27702_13_gram98_run0_eq

private def box27702_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram98_run0 0 0 3 11 (-94433948635747) false).map Grid.toRows)
private def box27702_13_gram98_left : Option (Grid 12) := box27702_13_gram98_leftRows.map Grid.ofRows
private theorem box27702_13_gram98_left_eq : splitChild? row27702Orientation.signs box27702_13_gram98_run0 0 0 3 11 (-94433948635747) false = box27702_13_gram98_left := by decide +kernel

private def box27702_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram98_run0 0 0 3 11 (-94433948635747) true).map Grid.toRows)
private def box27702_13_gram98_right : Option (Grid 12) := box27702_13_gram98_rightRows.map Grid.ofRows
private theorem box27702_13_gram98_right_eq : splitChild? row27702Orientation.signs box27702_13_gram98_run0 0 0 3 11 (-94433948635747) true = box27702_13_gram98_right := by decide +kernel

private def box27702_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram98_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_13_gram99_run0 : Option (Grid 12) := box27702_13_gram99_run0Rows.map Grid.ofRows
private theorem box27702_13_gram99_run0_eq : (box27702_13_gram98_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_13_gram99_run0 := by decide +kernel

private theorem box27702_13_gram99_run : box27702_13_gram98_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_13_gram99_run0 :=
  box27702_13_gram99_run0_eq

def box27702_13_gram99 : Tree 12 := .close 1 0x43b1
private theorem box27702_13_gram99_checked : box27702_13_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram99_run (by decide +kernel)

private def box27702_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram98_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_13_gram100_run0 : Option (Grid 12) := box27702_13_gram100_run0Rows.map Grid.ofRows
private theorem box27702_13_gram100_run0_eq : (box27702_13_gram98_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_13_gram100_run0 := by decide +kernel

private theorem box27702_13_gram100_run : box27702_13_gram98_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_13_gram100_run0 :=
  box27702_13_gram100_run0_eq

private def box27702_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram100_run0 0 0 1 11 (131540225350529) false).map Grid.toRows)
private def box27702_13_gram100_left : Option (Grid 12) := box27702_13_gram100_leftRows.map Grid.ofRows
private theorem box27702_13_gram100_left_eq : splitChild? row27702Orientation.signs box27702_13_gram100_run0 0 0 1 11 (131540225350529) false = box27702_13_gram100_left := by decide +kernel

private def box27702_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram100_run0 0 0 1 11 (131540225350529) true).map Grid.toRows)
private def box27702_13_gram100_right : Option (Grid 12) := box27702_13_gram100_rightRows.map Grid.ofRows
private theorem box27702_13_gram100_right_eq : splitChild? row27702Orientation.signs box27702_13_gram100_run0 0 0 1 11 (131540225350529) true = box27702_13_gram100_right := by decide +kernel

private theorem box27702_13_gram101_run : box27702_13_gram100_left.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram100_left :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram100_left

private def box27702_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram100_left 0 0 3 11 (-73748788793588) false).map Grid.toRows)
private def box27702_13_gram101_left : Option (Grid 12) := box27702_13_gram101_leftRows.map Grid.ofRows
private theorem box27702_13_gram101_left_eq : splitChild? row27702Orientation.signs box27702_13_gram100_left 0 0 3 11 (-73748788793588) false = box27702_13_gram101_left := by decide +kernel

private def box27702_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram100_left 0 0 3 11 (-73748788793588) true).map Grid.toRows)
private def box27702_13_gram101_right : Option (Grid 12) := box27702_13_gram101_rightRows.map Grid.ofRows
private theorem box27702_13_gram101_right_eq : splitChild? row27702Orientation.signs box27702_13_gram100_left 0 0 3 11 (-73748788793588) true = box27702_13_gram101_right := by decide +kernel

private def box27702_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram101_left.bind (run row27702Orientation.signs 9 0x8230a6b565b38091403163b991b3849343b1))).map Grid.toRows)
private def box27702_13_gram102_run0 : Option (Grid 12) := box27702_13_gram102_run0Rows.map Grid.ofRows
private theorem box27702_13_gram102_run0_eq : (box27702_13_gram101_left.bind (run row27702Orientation.signs 9 0x8230a6b565b38091403163b991b3849343b1)) = box27702_13_gram102_run0 := by decide +kernel

private theorem box27702_13_gram102_run : box27702_13_gram101_left.bind (run row27702Orientation.signs 9 0x8230a6b565b38091403163b991b3849343b1) = box27702_13_gram102_run0 :=
  box27702_13_gram102_run0_eq

private def box27702_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram102_run0 0 0 1 11 (119217467206836) false).map Grid.toRows)
private def box27702_13_gram102_left : Option (Grid 12) := box27702_13_gram102_leftRows.map Grid.ofRows
private theorem box27702_13_gram102_left_eq : splitChild? row27702Orientation.signs box27702_13_gram102_run0 0 0 1 11 (119217467206836) false = box27702_13_gram102_left := by decide +kernel

private def box27702_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram102_run0 0 0 1 11 (119217467206836) true).map Grid.toRows)
private def box27702_13_gram102_right : Option (Grid 12) := box27702_13_gram102_rightRows.map Grid.ofRows
private theorem box27702_13_gram102_right_eq : splitChild? row27702Orientation.signs box27702_13_gram102_run0 0 0 1 11 (119217467206836) true = box27702_13_gram102_right := by decide +kernel

private def box27702_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram102_left.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_13_gram103_run0 : Option (Grid 12) := box27702_13_gram103_run0Rows.map Grid.ofRows
private theorem box27702_13_gram103_run0_eq : (box27702_13_gram102_left.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_13_gram103_run0 := by decide +kernel

private theorem box27702_13_gram103_run : box27702_13_gram102_left.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_13_gram103_run0 :=
  box27702_13_gram103_run0_eq

private def box27702_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram103_run0 0 0 3 11 (-84091368714668) false).map Grid.toRows)
private def box27702_13_gram103_left : Option (Grid 12) := box27702_13_gram103_leftRows.map Grid.ofRows
private theorem box27702_13_gram103_left_eq : splitChild? row27702Orientation.signs box27702_13_gram103_run0 0 0 3 11 (-84091368714668) false = box27702_13_gram103_left := by decide +kernel

private def box27702_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram103_run0 0 0 3 11 (-84091368714668) true).map Grid.toRows)
private def box27702_13_gram103_right : Option (Grid 12) := box27702_13_gram103_rightRows.map Grid.ofRows
private theorem box27702_13_gram103_right_eq : splitChild? row27702Orientation.signs box27702_13_gram103_run0 0 0 3 11 (-84091368714668) true = box27702_13_gram103_right := by decide +kernel

private def box27702_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram103_left.bind (run row27702Orientation.signs 32 0xb42042a7a281a261826121b0a280a4b8a0b5a09582b481b4618461b384939083b263ba81a981a6814281b261826142b021b0914063b9a9b881b4618498b386b364b361b380b3b493849343b150b1b031))).map Grid.toRows)
private def box27702_13_gram104_run0 : Option (Grid 12) := box27702_13_gram104_run0Rows.map Grid.ofRows
private theorem box27702_13_gram104_run0_eq : (box27702_13_gram103_left.bind (run row27702Orientation.signs 32 0xb42042a7a281a261826121b0a280a4b8a0b5a09582b481b4618461b384939083b263ba81a981a6814281b261826142b021b0914063b9a9b881b4618498b386b364b361b380b3b493849343b150b1b031)) = box27702_13_gram104_run0 := by decide +kernel

private def box27702_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram104_run0.bind (run row27702Orientation.signs 8 0xb42042a7a281a261826121b0a280a4b8))).map Grid.toRows)
private def box27702_13_gram104_run32 : Option (Grid 12) := box27702_13_gram104_run32Rows.map Grid.ofRows
private theorem box27702_13_gram104_run32_eq : (box27702_13_gram104_run0.bind (run row27702Orientation.signs 8 0xb42042a7a281a261826121b0a280a4b8)) = box27702_13_gram104_run32 := by decide +kernel

private theorem box27702_13_gram104_run : box27702_13_gram103_left.bind (run row27702Orientation.signs 40 0xb42042a7a281a261826121b0a280a4b8a0b5a09582b481b4618461b384939083b263ba81a981a6814281b261826142b021b0914063b9a9b881b4618498b386b364b361b380b3b493849343b150b1b031) = box27702_13_gram104_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb42042a7a281a261826121b0a280a4b8a0b5a09582b481b4618461b384939083b263ba81a981a6814281b261826142b021b0914063b9a9b881b4618498b386b364b361b380b3b493849343b150b1b031 box27702_13_gram104_run0_eq (box27702_13_gram104_run32_eq)

def box27702_13_gram104 : Tree 12 := .close 40 0xb42042a7a281a261826121b0a280a4b8a0b5a09582b481b4618461b384939083b263ba81a981a6814281b261826142b021b0914063b9a9b881b4618498b386b364b361b380b3b493849343b150b1b031
private theorem box27702_13_gram104_checked : box27702_13_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram104_run (by decide +kernel)

private def box27702_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram103_right.bind (run row27702Orientation.signs 25 0x21b0b263321021b0b2633210819321b091409083b2638091a6819140b26163b9a4b8618498b386b364b391b361b380b3b493))).map Grid.toRows)
private def box27702_13_gram105_run0 : Option (Grid 12) := box27702_13_gram105_run0Rows.map Grid.ofRows
private theorem box27702_13_gram105_run0_eq : (box27702_13_gram103_right.bind (run row27702Orientation.signs 25 0x21b0b263321021b0b2633210819321b091409083b2638091a6819140b26163b9a4b8618498b386b364b391b361b380b3b493)) = box27702_13_gram105_run0 := by decide +kernel

private theorem box27702_13_gram105_run : box27702_13_gram103_right.bind (run row27702Orientation.signs 25 0x21b0b263321021b0b2633210819321b091409083b2638091a6819140b26163b9a4b8618498b386b364b391b361b380b3b493) = box27702_13_gram105_run0 :=
  box27702_13_gram105_run0_eq

private def box27702_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram105_run0 0 0 1 11 (113056088134989) false).map Grid.toRows)
private def box27702_13_gram105_left : Option (Grid 12) := box27702_13_gram105_leftRows.map Grid.ofRows
private theorem box27702_13_gram105_left_eq : splitChild? row27702Orientation.signs box27702_13_gram105_run0 0 0 1 11 (113056088134989) false = box27702_13_gram105_left := by decide +kernel

private def box27702_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram105_run0 0 0 1 11 (113056088134989) true).map Grid.toRows)
private def box27702_13_gram105_right : Option (Grid 12) := box27702_13_gram105_rightRows.map Grid.ofRows
private theorem box27702_13_gram105_right_eq : splitChild? row27702Orientation.signs box27702_13_gram105_run0 0 0 1 11 (113056088134989) true = box27702_13_gram105_right := by decide +kernel

private def box27702_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram105_left.bind (run row27702Orientation.signs 24 0x421021a842a7a274a47282a1a281826142b021b0b24042a781b38163a281a261826121b061b3b26382b1b03121b03210))).map Grid.toRows)
private def box27702_13_gram106_run0 : Option (Grid 12) := box27702_13_gram106_run0Rows.map Grid.ofRows
private theorem box27702_13_gram106_run0_eq : (box27702_13_gram105_left.bind (run row27702Orientation.signs 24 0x421021a842a7a274a47282a1a281826142b021b0b24042a781b38163a281a261826121b061b3b26382b1b03121b03210)) = box27702_13_gram106_run0 := by decide +kernel

private theorem box27702_13_gram106_run : box27702_13_gram105_left.bind (run row27702Orientation.signs 24 0x421021a842a7a274a47282a1a281826142b021b0b24042a781b38163a281a261826121b061b3b26382b1b03121b03210) = box27702_13_gram106_run0 :=
  box27702_13_gram106_run0_eq

def box27702_13_gram106 : Tree 12 := .close 24 0x421021a842a7a274a47282a1a281826142b021b0b24042a781b38163a281a261826121b061b3b26382b1b03121b03210
private theorem box27702_13_gram106_checked : box27702_13_gram106.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram106_run (by decide +kernel)

private def box27702_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram105_right.bind (run row27702Orientation.signs 19 0x42a7a281a261826142b021b0a4b8a1b581b4618464b361b3b493849343b182b1ba81b041b031))).map Grid.toRows)
private def box27702_13_gram107_run0 : Option (Grid 12) := box27702_13_gram107_run0Rows.map Grid.ofRows
private theorem box27702_13_gram107_run0_eq : (box27702_13_gram105_right.bind (run row27702Orientation.signs 19 0x42a7a281a261826142b021b0a4b8a1b581b4618464b361b3b493849343b182b1ba81b041b031)) = box27702_13_gram107_run0 := by decide +kernel

private theorem box27702_13_gram107_run : box27702_13_gram105_right.bind (run row27702Orientation.signs 19 0x42a7a281a261826142b021b0a4b8a1b581b4618464b361b3b493849343b182b1ba81b041b031) = box27702_13_gram107_run0 :=
  box27702_13_gram107_run0_eq

def box27702_13_gram107 : Tree 12 := .close 19 0x42a7a281a261826142b021b0a4b8a1b581b4618464b361b3b493849343b182b1ba81b041b031
private theorem box27702_13_gram107_checked : box27702_13_gram107.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram107_run (by decide +kernel)

def box27702_13_gram105 : Tree 12 := .split 25 0x21b0b263321021b0b2633210819321b091409083b2638091a6819140b26163b9a4b8618498b386b364b391b361b380b3b493 1 11 (113056088134989) box27702_13_gram106 box27702_13_gram107
private theorem box27702_13_gram105_checked : box27702_13_gram105.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram105_run box27702_13_gram105_left_eq box27702_13_gram105_right_eq box27702_13_gram106_checked box27702_13_gram107_checked

def box27702_13_gram103 : Tree 12 := .split 3 0x321021b0b031 3 11 (-84091368714668) box27702_13_gram104 box27702_13_gram105
private theorem box27702_13_gram103_checked : box27702_13_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram103_run box27702_13_gram103_left_eq box27702_13_gram103_right_eq box27702_13_gram104_checked box27702_13_gram105_checked

private def box27702_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram102_right.bind (run row27702Orientation.signs 31 0xa082a06260b182a1a091a981a681a281a0818261a23132b021b0b26061b960b9a9b8a3b861b8a1b581b480b484939143904343b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_13_gram108_run0 : Option (Grid 12) := box27702_13_gram108_run0Rows.map Grid.ofRows
private theorem box27702_13_gram108_run0_eq : (box27702_13_gram102_right.bind (run row27702Orientation.signs 31 0xa082a06260b182a1a091a981a681a281a0818261a23132b021b0b26061b960b9a9b8a3b861b8a1b581b480b484939143904343b140b1ba81b041b431b031)) = box27702_13_gram108_run0 := by decide +kernel

private theorem box27702_13_gram108_run : box27702_13_gram102_right.bind (run row27702Orientation.signs 31 0xa082a06260b182a1a091a981a681a281a0818261a23132b021b0b26061b960b9a9b8a3b861b8a1b581b480b484939143904343b140b1ba81b041b431b031) = box27702_13_gram108_run0 :=
  box27702_13_gram108_run0_eq

def box27702_13_gram108 : Tree 12 := .close 31 0xa082a06260b182a1a091a981a681a281a0818261a23132b021b0b26061b960b9a9b8a3b861b8a1b581b480b484939143904343b140b1ba81b041b431b031
private theorem box27702_13_gram108_checked : box27702_13_gram108.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram108_run (by decide +kernel)

def box27702_13_gram102 : Tree 12 := .split 9 0x8230a6b565b38091403163b991b3849343b1 1 11 (119217467206836) box27702_13_gram103 box27702_13_gram108
private theorem box27702_13_gram102_checked : box27702_13_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram102_run box27702_13_gram102_left_eq box27702_13_gram102_right_eq box27702_13_gram103_checked box27702_13_gram108_checked

private def box27702_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram101_right.bind (run row27702Orientation.signs 32 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a6819140823086b963b961b8b398618498b364b391b380b384939083816343b18091403161b8b398618498b386b364b391b380b3849343b163b8b398a6b598b365b3))).map Grid.toRows)
private def box27702_13_gram109_run0 : Option (Grid 12) := box27702_13_gram109_run0Rows.map Grid.ofRows
private theorem box27702_13_gram109_run0_eq : (box27702_13_gram101_right.bind (run row27702Orientation.signs 32 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a6819140823086b963b961b8b398618498b364b391b380b384939083816343b18091403161b8b398618498b386b364b391b380b3849343b163b8b398a6b598b365b3)) = box27702_13_gram109_run0 := by decide +kernel

private def box27702_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram109_run0.bind (run row27702Orientation.signs 32 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a681))).map Grid.toRows)
private def box27702_13_gram109_run32 : Option (Grid 12) := box27702_13_gram109_run32Rows.map Grid.ofRows
private theorem box27702_13_gram109_run32_eq : (box27702_13_gram109_run0.bind (run row27702Orientation.signs 32 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a681)) = box27702_13_gram109_run32 := by decide +kernel

private def box27702_13_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram109_run32.bind (run row27702Orientation.signs 32 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b263))).map Grid.toRows)
private def box27702_13_gram109_run64 : Option (Grid 12) := box27702_13_gram109_run64Rows.map Grid.ofRows
private theorem box27702_13_gram109_run64_eq : (box27702_13_gram109_run32.bind (run row27702Orientation.signs 32 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b263)) = box27702_13_gram109_run64 := by decide +kernel

private def box27702_13_gram109_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram109_run64.bind (run row27702Orientation.signs 17 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b091403210))).map Grid.toRows)
private def box27702_13_gram109_run96 : Option (Grid 12) := box27702_13_gram109_run96Rows.map Grid.ofRows
private theorem box27702_13_gram109_run96_eq : (box27702_13_gram109_run64.bind (run row27702Orientation.signs 17 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b091403210)) = box27702_13_gram109_run96 := by decide +kernel

private theorem box27702_13_gram109_run : box27702_13_gram101_right.bind (run row27702Orientation.signs 113 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a6819140823086b963b961b8b398618498b364b391b380b384939083816343b18091403161b8b398618498b386b364b391b380b3849343b163b8b398a6b598b365b3) = box27702_13_gram109_run96 :=
  run_from_eq row27702Orientation.signs 32 81 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a6819140823086b963b961b8b398618498b364b391b380b384939083816343b18091403161b8b398618498b386b364b391b380b3849343b163b8b398a6b598b365b3 box27702_13_gram109_run0_eq (run_from_eq row27702Orientation.signs 32 49 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a681 box27702_13_gram109_run32_eq (run_from_eq row27702Orientation.signs 32 17 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b263 box27702_13_gram109_run64_eq (box27702_13_gram109_run96_eq)))

private def box27702_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram109_run96 0 0 1 11 (119217467206836) false).map Grid.toRows)
private def box27702_13_gram109_left : Option (Grid 12) := box27702_13_gram109_leftRows.map Grid.ofRows
private theorem box27702_13_gram109_left_eq : splitChild? row27702Orientation.signs box27702_13_gram109_run96 0 0 1 11 (119217467206836) false = box27702_13_gram109_left := by decide +kernel

private def box27702_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram109_run96 0 0 1 11 (119217467206836) true).map Grid.toRows)
private def box27702_13_gram109_right : Option (Grid 12) := box27702_13_gram109_rightRows.map Grid.ofRows
private theorem box27702_13_gram109_right_eq : splitChild? row27702Orientation.signs box27702_13_gram109_run96 0 0 1 11 (119217467206836) true = box27702_13_gram109_right := by decide +kernel

private def box27702_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram109_left.bind (run row27702Orientation.signs 17 0x924042a792869083a472a281826142b021b061b842a781b361b380b3a2818261b031))).map Grid.toRows)
private def box27702_13_gram110_run0 : Option (Grid 12) := box27702_13_gram110_run0Rows.map Grid.ofRows
private theorem box27702_13_gram110_run0_eq : (box27702_13_gram109_left.bind (run row27702Orientation.signs 17 0x924042a792869083a472a281826142b021b061b842a781b361b380b3a2818261b031)) = box27702_13_gram110_run0 := by decide +kernel

private theorem box27702_13_gram110_run : box27702_13_gram109_left.bind (run row27702Orientation.signs 17 0x924042a792869083a472a281826142b021b061b842a781b361b380b3a2818261b031) = box27702_13_gram110_run0 :=
  box27702_13_gram110_run0_eq

def box27702_13_gram110 : Tree 12 := .close 17 0x924042a792869083a472a281826142b021b061b842a781b361b380b3a2818261b031
private theorem box27702_13_gram110_checked : box27702_13_gram110.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram110_run (by decide +kernel)

private def box27702_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram109_right.bind (run row27702Orientation.signs 26 0xa472a281826142b021b086b9a4b842a7a1b581b4618498b364b361b3b4938493b26384b143b1ba81a2818261b041b03121b03210))).map Grid.toRows)
private def box27702_13_gram111_run0 : Option (Grid 12) := box27702_13_gram111_run0Rows.map Grid.ofRows
private theorem box27702_13_gram111_run0_eq : (box27702_13_gram109_right.bind (run row27702Orientation.signs 26 0xa472a281826142b021b086b9a4b842a7a1b581b4618498b364b361b3b4938493b26384b143b1ba81a2818261b041b03121b03210)) = box27702_13_gram111_run0 := by decide +kernel

private theorem box27702_13_gram111_run : box27702_13_gram109_right.bind (run row27702Orientation.signs 26 0xa472a281826142b021b086b9a4b842a7a1b581b4618498b364b361b3b4938493b26384b143b1ba81a2818261b041b03121b03210) = box27702_13_gram111_run0 :=
  box27702_13_gram111_run0_eq

def box27702_13_gram111 : Tree 12 := .close 26 0xa472a281826142b021b086b9a4b842a7a1b581b4618498b364b361b3b4938493b26384b143b1ba81a2818261b041b03121b03210
private theorem box27702_13_gram111_checked : box27702_13_gram111.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram111_run (by decide +kernel)

def box27702_13_gram109 : Tree 12 := .split 113 0x86b963b9a4b8b398618498b364b361b3849364938193b26343b1b03121b09140321086b963b9b39898b391b39083b2638091b031403121b09140321063b9b39898b391b380b39083b26343b18091b031403121b091403210b39898b391b380b3b26343b1b031403121b0321063b9b39898b3a261b03121b0b39898b3b263b031321063b9b39898b3216061b8b398618498b364b3849364936083816343b18091a6819140823086b963b961b8b398618498b364b391b380b384939083816343b18091403161b8b398618498b386b364b391b380b3849343b163b8b398a6b598b365b3 1 11 (119217467206836) box27702_13_gram110 box27702_13_gram111
private theorem box27702_13_gram109_checked : box27702_13_gram109.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram109_run box27702_13_gram109_left_eq box27702_13_gram109_right_eq box27702_13_gram110_checked box27702_13_gram111_checked

def box27702_13_gram101 : Tree 12 := .split 0 0x0 3 11 (-73748788793588) box27702_13_gram102 box27702_13_gram109
private theorem box27702_13_gram101_checked : box27702_13_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram101_run box27702_13_gram101_left_eq box27702_13_gram101_right_eq box27702_13_gram102_checked box27702_13_gram109_checked

private def box27702_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram100_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_13_gram112_run0 : Option (Grid 12) := box27702_13_gram112_run0Rows.map Grid.ofRows
private theorem box27702_13_gram112_run0_eq : (box27702_13_gram100_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_13_gram112_run0 := by decide +kernel

private theorem box27702_13_gram112_run : box27702_13_gram100_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_13_gram112_run0 :=
  box27702_13_gram112_run0_eq

def box27702_13_gram112 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_13_gram112_checked : box27702_13_gram112.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram112_run (by decide +kernel)

def box27702_13_gram100 : Tree 12 := .split 1 0xb386 1 11 (131540225350529) box27702_13_gram101 box27702_13_gram112
private theorem box27702_13_gram100_checked : box27702_13_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram98_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram100_run box27702_13_gram100_left_eq box27702_13_gram100_right_eq box27702_13_gram101_checked box27702_13_gram112_checked

def box27702_13_gram98 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-94433948635747) box27702_13_gram99 box27702_13_gram100
theorem box27702_13_gram98_checked : box27702_13_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram98_run box27702_13_gram98_left_eq box27702_13_gram98_right_eq box27702_13_gram99_checked box27702_13_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
