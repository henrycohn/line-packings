module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram589_right.bind (run row30328Orientation.signs 17 0x72b56372b2a0a2b572b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150))).map Grid.toRows)
private def box30328_28_gram599_run0 : Option (Grid 12) := box30328_28_gram599_run0Rows.map Grid.ofRows
private theorem box30328_28_gram599_run0_eq : (box30328_28_gram589_right.bind (run row30328Orientation.signs 17 0x72b56372b2a0a2b572b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150)) = box30328_28_gram599_run0 := by decide +kernel

private theorem box30328_28_gram599_run : box30328_28_gram589_right.bind (run row30328Orientation.signs 17 0x72b56372b2a0a2b572b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150) = box30328_28_gram599_run0 :=
  box30328_28_gram599_run0_eq

private def box30328_28_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram599_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram599_left : Option (Grid 12) := box30328_28_gram599_leftRows.map Grid.ofRows
private theorem box30328_28_gram599_left_eq : splitChild? row30328Orientation.signs box30328_28_gram599_run0 0 0 0 7 (85142843986937) false = box30328_28_gram599_left := by decide +kernel

private def box30328_28_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram599_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram599_right : Option (Grid 12) := box30328_28_gram599_rightRows.map Grid.ofRows
private theorem box30328_28_gram599_right_eq : splitChild? row30328Orientation.signs box30328_28_gram599_run0 0 0 0 7 (85142843986937) true = box30328_28_gram599_right := by decide +kernel

private def box30328_28_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram599_left.bind (run row30328Orientation.signs 5 0x63706372607232707250))).map Grid.toRows)
private def box30328_28_gram600_run0 : Option (Grid 12) := box30328_28_gram600_run0Rows.map Grid.ofRows
private theorem box30328_28_gram600_run0_eq : (box30328_28_gram599_left.bind (run row30328Orientation.signs 5 0x63706372607232707250)) = box30328_28_gram600_run0 := by decide +kernel

private theorem box30328_28_gram600_run : box30328_28_gram599_left.bind (run row30328Orientation.signs 5 0x63706372607232707250) = box30328_28_gram600_run0 :=
  box30328_28_gram600_run0_eq

private def box30328_28_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram600_run0 0 0 5 7 (-138766686591765) false).map Grid.toRows)
private def box30328_28_gram600_left : Option (Grid 12) := box30328_28_gram600_leftRows.map Grid.ofRows
private theorem box30328_28_gram600_left_eq : splitChild? row30328Orientation.signs box30328_28_gram600_run0 0 0 5 7 (-138766686591765) false = box30328_28_gram600_left := by decide +kernel

private def box30328_28_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram600_run0 0 0 5 7 (-138766686591765) true).map Grid.toRows)
private def box30328_28_gram600_right : Option (Grid 12) := box30328_28_gram600_rightRows.map Grid.ofRows
private theorem box30328_28_gram600_right_eq : splitChild? row30328Orientation.signs box30328_28_gram600_run0 0 0 5 7 (-138766686591765) true = box30328_28_gram600_right := by decide +kernel

private def box30328_28_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram600_left.bind (run row30328Orientation.signs 32 0x70867683867380736073875380a2873263708730531063b882b68673b3a280a2607282a0637032703170312063b8a8b7b3a782b6a2b572b5b3a571a5ba75b275a07586738073a8538753a372a17260725370327072507150))).map Grid.toRows)
private def box30328_28_gram601_run0 : Option (Grid 12) := box30328_28_gram601_run0Rows.map Grid.ofRows
private theorem box30328_28_gram601_run0_eq : (box30328_28_gram600_left.bind (run row30328Orientation.signs 32 0x70867683867380736073875380a2873263708730531063b882b68673b3a280a2607282a0637032703170312063b8a8b7b3a782b6a2b572b5b3a571a5ba75b275a07586738073a8538753a372a17260725370327072507150)) = box30328_28_gram601_run0 := by decide +kernel

private def box30328_28_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram601_run0.bind (run row30328Orientation.signs 12 0x70867683867380736073875380a2873263708730531063b8))).map Grid.toRows)
private def box30328_28_gram601_run32 : Option (Grid 12) := box30328_28_gram601_run32Rows.map Grid.ofRows
private theorem box30328_28_gram601_run32_eq : (box30328_28_gram601_run0.bind (run row30328Orientation.signs 12 0x70867683867380736073875380a2873263708730531063b8)) = box30328_28_gram601_run32 := by decide +kernel

private theorem box30328_28_gram601_run : box30328_28_gram600_left.bind (run row30328Orientation.signs 44 0x70867683867380736073875380a2873263708730531063b882b68673b3a280a2607282a0637032703170312063b8a8b7b3a782b6a2b572b5b3a571a5ba75b275a07586738073a8538753a372a17260725370327072507150) = box30328_28_gram601_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x70867683867380736073875380a2873263708730531063b882b68673b3a280a2607282a0637032703170312063b8a8b7b3a782b6a2b572b5b3a571a5ba75b275a07586738073a8538753a372a17260725370327072507150 box30328_28_gram601_run0_eq (box30328_28_gram601_run32_eq)

def box30328_28_gram601 : Tree 12 := .close 44 0x70867683867380736073875380a2873263708730531063b882b68673b3a280a2607282a0637032703170312063b8a8b7b3a782b6a2b572b5b3a571a5ba75b275a07586738073a8538753a372a17260725370327072507150
private theorem box30328_28_gram601_checked : box30328_28_gram601.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram600_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram601_run (by decide +kernel)

private def box30328_28_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram600_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5b1a58765867380736072a152b251637032706520721063b8b376a2b5b1a571a586736072a152b2a063b865b7b3a7b0a7b376a2b572b5b0a5ba75867387535370))).map Grid.toRows)
private def box30328_28_gram602_run0 : Option (Grid 12) := box30328_28_gram602_run0Rows.map Grid.ofRows
private theorem box30328_28_gram602_run0_eq : (box30328_28_gram600_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5b1a58765867380736072a152b251637032706520721063b8b376a2b5b1a571a586736072a152b2a063b865b7b3a7b0a7b376a2b572b5b0a5ba75867387535370)) = box30328_28_gram602_run0 := by decide +kernel

private def box30328_28_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram602_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5))).map Grid.toRows)
private def box30328_28_gram602_run32 : Option (Grid 12) := box30328_28_gram602_run32Rows.map Grid.ofRows
private theorem box30328_28_gram602_run32_eq : (box30328_28_gram602_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5)) = box30328_28_gram602_run32 := by decide +kernel

private def box30328_28_gram602_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram602_run32.bind (run row30328Orientation.signs 28 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5))).map Grid.toRows)
private def box30328_28_gram602_run64 : Option (Grid 12) := box30328_28_gram602_run64Rows.map Grid.ofRows
private theorem box30328_28_gram602_run64_eq : (box30328_28_gram602_run32.bind (run row30328Orientation.signs 28 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5)) = box30328_28_gram602_run64 := by decide +kernel

private theorem box30328_28_gram602_run : box30328_28_gram600_right.bind (run row30328Orientation.signs 92 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5b1a58765867380736072a152b251637032706520721063b8b376a2b5b1a571a586736072a152b2a063b865b7b3a7b0a7b376a2b572b5b0a5ba75867387535370) = box30328_28_gram602_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5b1a58765867380736072a152b251637032706520721063b8b376a2b5b1a571a586736072a152b2a063b865b7b3a7b0a7b376a2b572b5b0a5ba75867387535370 box30328_28_gram602_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5 box30328_28_gram602_run32_eq (box30328_28_gram602_run64_eq))

private def box30328_28_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram602_run64 0 0 0 5 (203508255616216) false).map Grid.toRows)
private def box30328_28_gram602_left : Option (Grid 12) := box30328_28_gram602_leftRows.map Grid.ofRows
private theorem box30328_28_gram602_left_eq : splitChild? row30328Orientation.signs box30328_28_gram602_run64 0 0 0 5 (203508255616216) false = box30328_28_gram602_left := by decide +kernel

private def box30328_28_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram602_run64 0 0 0 5 (203508255616216) true).map Grid.toRows)
private def box30328_28_gram602_right : Option (Grid 12) := box30328_28_gram602_rightRows.map Grid.ofRows
private theorem box30328_28_gram602_right_eq : splitChild? row30328Orientation.signs box30328_28_gram602_run64 0 0 0 5 (203508255616216) true = box30328_28_gram602_right := by decide +kernel

private def box30328_28_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram602_left.bind (run row30328Orientation.signs 32 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a06370327087307120721063b8a8b782b692a6b376a2b5a0b5b0a587658673a85380a2a3726072a152b052b2517251a05182a05370327072507150215087306520))).map Grid.toRows)
private def box30328_28_gram603_run0 : Option (Grid 12) := box30328_28_gram603_run0Rows.map Grid.ofRows
private theorem box30328_28_gram603_run0_eq : (box30328_28_gram602_left.bind (run row30328Orientation.signs 32 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a06370327087307120721063b8a8b782b692a6b376a2b5a0b5b0a587658673a85380a2a3726072a152b052b2517251a05182a05370327072507150215087306520)) = box30328_28_gram603_run0 := by decide +kernel

private def box30328_28_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram603_run0.bind (run row30328Orientation.signs 32 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a0))).map Grid.toRows)
private def box30328_28_gram603_run32 : Option (Grid 12) := box30328_28_gram603_run32Rows.map Grid.ofRows
private theorem box30328_28_gram603_run32_eq : (box30328_28_gram603_run0.bind (run row30328Orientation.signs 32 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a0)) = box30328_28_gram603_run32 := by decide +kernel

private def box30328_28_gram603_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram603_run32.bind (run row30328Orientation.signs 23 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052))).map Grid.toRows)
private def box30328_28_gram603_run64 : Option (Grid 12) := box30328_28_gram603_run64Rows.map Grid.ofRows
private theorem box30328_28_gram603_run64_eq : (box30328_28_gram603_run32.bind (run row30328Orientation.signs 23 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052)) = box30328_28_gram603_run64 := by decide +kernel

private theorem box30328_28_gram603_run : box30328_28_gram602_left.bind (run row30328Orientation.signs 87 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a06370327087307120721063b8a8b782b692a6b376a2b5a0b5b0a587658673a85380a2a3726072a152b052b2517251a05182a05370327072507150215087306520) = box30328_28_gram603_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a06370327087307120721063b8a8b782b692a6b376a2b5a0b5b0a587658673a85380a2a3726072a152b052b2517251a05182a05370327072507150215087306520 box30328_28_gram603_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a0 box30328_28_gram603_run32_eq (box30328_28_gram603_run64_eq))

def box30328_28_gram603 : Tree 12 := .close 87 0x918498729172817281528732984182a081303210a8b782b692a6a0b5876586738073a85397a280a2a6729172b052a832b251a05187b082a06370317087306520531063b8a8b782b692a6b376a2b5b1a5b0a5b275a17586738073a85397a280a2a672a37231726072a05187b082a06370327087307120721063b8a8b782b692a6b376a2b5a0b5b0a587658673a85380a2a3726072a152b052b2517251a05182a05370327072507150215087306520
private theorem box30328_28_gram603_checked : box30328_28_gram603.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram602_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram603_run (by decide +kernel)

private def box30328_28_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram602_right.bind (run row30328Orientation.signs 32 0x70868765768386738073875380a2a8328732653282a087305310321063b882b6b376a2b5a0b586738073b25187b063703170b0a5a3723172607253703270725071502150))).map Grid.toRows)
private def box30328_28_gram604_run0 : Option (Grid 12) := box30328_28_gram604_run0Rows.map Grid.ofRows
private theorem box30328_28_gram604_run0_eq : (box30328_28_gram602_right.bind (run row30328Orientation.signs 32 0x70868765768386738073875380a2a8328732653282a087305310321063b882b6b376a2b5a0b586738073b25187b063703170b0a5a3723172607253703270725071502150)) = box30328_28_gram604_run0 := by decide +kernel

private def box30328_28_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram604_run0.bind (run row30328Orientation.signs 2 0x70868765))).map Grid.toRows)
private def box30328_28_gram604_run32 : Option (Grid 12) := box30328_28_gram604_run32Rows.map Grid.ofRows
private theorem box30328_28_gram604_run32_eq : (box30328_28_gram604_run0.bind (run row30328Orientation.signs 2 0x70868765)) = box30328_28_gram604_run32 := by decide +kernel

private theorem box30328_28_gram604_run : box30328_28_gram602_right.bind (run row30328Orientation.signs 34 0x70868765768386738073875380a2a8328732653282a087305310321063b882b6b376a2b5a0b586738073b25187b063703170b0a5a3723172607253703270725071502150) = box30328_28_gram604_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x70868765768386738073875380a2a8328732653282a087305310321063b882b6b376a2b5a0b586738073b25187b063703170b0a5a3723172607253703270725071502150 box30328_28_gram604_run0_eq (box30328_28_gram604_run32_eq)

def box30328_28_gram604 : Tree 12 := .close 34 0x70868765768386738073875380a2a8328732653282a087305310321063b882b6b376a2b5a0b586738073b25187b063703170b0a5a3723172607253703270725071502150
private theorem box30328_28_gram604_checked : box30328_28_gram604.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram602_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram604_run (by decide +kernel)

def box30328_28_gram602 : Tree 12 := .split 92 0x63b8a8b7b376a2b580a2a152b25182a0873063b8a8b782b6b376a2b5a0b5b1a5867380a2a152b052b25182a0873063b8a8b782b6b376a2b5b1a58673807380a2a152b25182a0873063b8a8b780a282b6b376a2b5a0b5b1a5876586738073a853a372a152b052b25182a06370652063b8a8b782b6b376a2b5b1a58765867380736072a152b251637032706520721063b8b376a2b5b1a571a586736072a152b2a063b865b7b3a7b0a7b376a2b572b5b0a5ba75867387535370 0 5 (203508255616216) box30328_28_gram603 box30328_28_gram604
private theorem box30328_28_gram602_checked : box30328_28_gram602.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram600_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram602_run box30328_28_gram602_left_eq box30328_28_gram602_right_eq box30328_28_gram603_checked box30328_28_gram604_checked

def box30328_28_gram600 : Tree 12 := .split 5 0x63706372607232707250 5 7 (-138766686591765) box30328_28_gram601 box30328_28_gram602
private theorem box30328_28_gram600_checked : box30328_28_gram600.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram599_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram600_run box30328_28_gram600_left_eq box30328_28_gram600_right_eq box30328_28_gram601_checked box30328_28_gram602_checked

private def box30328_28_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram599_right.bind (run row30328Orientation.signs 32 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b882b6b376a2b5b3a5b1a5b0a5a372a172b2a086706370317065203120a8b7a2b5a0b571a5b0a5b275b075a0738073a85387536572a17260725370327072507150))).map Grid.toRows)
private def box30328_28_gram605_run0 : Option (Grid 12) := box30328_28_gram605_run0Rows.map Grid.ofRows
private theorem box30328_28_gram605_run0_eq : (box30328_28_gram599_right.bind (run row30328Orientation.signs 32 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b882b6b376a2b5b3a5b1a5b0a5a372a172b2a086706370317065203120a8b7a2b5a0b571a5b0a5b275b075a0738073a85387536572a17260725370327072507150)) = box30328_28_gram605_run0 := by decide +kernel

private def box30328_28_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram605_run0.bind (run row30328Orientation.signs 25 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b8))).map Grid.toRows)
private def box30328_28_gram605_run32 : Option (Grid 12) := box30328_28_gram605_run32Rows.map Grid.ofRows
private theorem box30328_28_gram605_run32_eq : (box30328_28_gram605_run0.bind (run row30328Orientation.signs 25 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b8)) = box30328_28_gram605_run32 := by decide +kernel

private theorem box30328_28_gram605_run : box30328_28_gram599_right.bind (run row30328Orientation.signs 57 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b882b6b376a2b5b3a5b1a5b0a5a372a172b2a086706370317065203120a8b7a2b5a0b571a5b0a5b275b075a0738073a85387536572a17260725370327072507150) = box30328_28_gram605_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b882b6b376a2b5b3a5b1a5b0a5a372a172b2a086706370317065203120a8b7a2b5a0b571a5b0a5b275b075a0738073a85387536572a17260725370327072507150 box30328_28_gram605_run0_eq (box30328_28_gram605_run32_eq)

def box30328_28_gram605 : Tree 12 := .close 57 0xa82082b6a2b5b2658673807380a2a8326532876063b882b6a2b5b3a586738073a853875380a2a372b2a082a0b310531063b882b6b376a2b5b3a5b1a5b0a5a372a172b2a086706370317065203120a8b7a2b5a0b571a5b0a5b275b075a0738073a85387536572a17260725370327072507150
private theorem box30328_28_gram605_checked : box30328_28_gram605.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram599_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram605_run (by decide +kernel)

def box30328_28_gram599 : Tree 12 := .split 17 0x72b56372b2a0a2b572b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150 0 7 (85142843986937) box30328_28_gram600 box30328_28_gram605
theorem box30328_28_gram599_checked : box30328_28_gram599.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram589_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram599_run box30328_28_gram599_left_eq box30328_28_gram599_right_eq box30328_28_gram600_checked box30328_28_gram605_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
