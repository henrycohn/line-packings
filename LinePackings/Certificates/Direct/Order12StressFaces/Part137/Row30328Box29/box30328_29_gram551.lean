module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram547_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_29_gram551_run0 : Option (Grid 12) := box30328_29_gram551_run0Rows.map Grid.ofRows
private theorem box30328_29_gram551_run0_eq : (box30328_29_gram547_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_29_gram551_run0 := by decide +kernel

private theorem box30328_29_gram551_run : box30328_29_gram547_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_29_gram551_run0 :=
  box30328_29_gram551_run0_eq

private def box30328_29_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram551_run0 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram551_left : Option (Grid 12) := box30328_29_gram551_leftRows.map Grid.ofRows
private theorem box30328_29_gram551_left_eq : splitChild? row30328Orientation.signs box30328_29_gram551_run0 0 0 5 7 (-139431499210143) false = box30328_29_gram551_left := by decide +kernel

private def box30328_29_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram551_run0 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram551_right : Option (Grid 12) := box30328_29_gram551_rightRows.map Grid.ofRows
private theorem box30328_29_gram551_right_eq : splitChild? row30328Orientation.signs box30328_29_gram551_run0 0 0 5 7 (-139431499210143) true = box30328_29_gram551_right := by decide +kernel

private def box30328_29_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram551_left.bind (run row30328Orientation.signs 32 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a07260727152b052b0717251a051a2b572b5b1a571a5b275a17571527251712072b571a56372a1b0b2a0a0b7b3a7b0a772b5a0b5b0a5ba75b052b2715370327072507150))).map Grid.toRows)
private def box30328_29_gram552_run0 : Option (Grid 12) := box30328_29_gram552_run0Rows.map Grid.ofRows
private theorem box30328_29_gram552_run0_eq : (box30328_29_gram551_left.bind (run row30328Orientation.signs 32 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a07260727152b052b0717251a051a2b572b5b1a571a5b275a17571527251712072b571a56372a1b0b2a0a0b7b3a7b0a772b5a0b5b0a5ba75b052b2715370327072507150)) = box30328_29_gram552_run0 := by decide +kernel

private def box30328_29_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram552_run0.bind (run row30328Orientation.signs 21 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a0726072))).map Grid.toRows)
private def box30328_29_gram552_run32 : Option (Grid 12) := box30328_29_gram552_run32Rows.map Grid.ofRows
private theorem box30328_29_gram552_run32_eq : (box30328_29_gram552_run0.bind (run row30328Orientation.signs 21 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a0726072)) = box30328_29_gram552_run32 := by decide +kernel

private theorem box30328_29_gram552_run : box30328_29_gram551_left.bind (run row30328Orientation.signs 53 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a07260727152b052b0717251a051a2b572b5b1a571a5b275a17571527251712072b571a56372a1b0b2a0a0b7b3a7b0a772b5a0b5b0a5ba75b052b2715370327072507150) = box30328_29_gram552_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a07260727152b052b0717251a051a2b572b5b1a571a5b275a17571527251712072b571a56372a1b0b2a0a0b7b3a7b0a772b5a0b5b0a5ba75b052b2715370327072507150 box30328_29_gram552_run0_eq (box30328_29_gram552_run32_eq)

private def box30328_29_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram552_run32 0 0 0 5 (203704349958797) false).map Grid.toRows)
private def box30328_29_gram552_left : Option (Grid 12) := box30328_29_gram552_leftRows.map Grid.ofRows
private theorem box30328_29_gram552_left_eq : splitChild? row30328Orientation.signs box30328_29_gram552_run32 0 0 0 5 (203704349958797) false = box30328_29_gram552_left := by decide +kernel

private def box30328_29_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram552_run32 0 0 0 5 (203704349958797) true).map Grid.toRows)
private def box30328_29_gram552_right : Option (Grid 12) := box30328_29_gram552_rightRows.map Grid.ofRows
private theorem box30328_29_gram552_right_eq : splitChild? row30328Orientation.signs box30328_29_gram552_run32 0 0 0 5 (203704349958797) true = box30328_29_gram552_right := by decide +kernel

private def box30328_29_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram552_left.bind (run row30328Orientation.signs 32 0x918498729172817287328730321081b782b68673807397a280a2a0516370317063b8b3a782b692a6a2b5b275a17587658673a6726572a3723172607282a0327071207210a8b78765a05121506520))).map Grid.toRows)
private def box30328_29_gram553_run0 : Option (Grid 12) := box30328_29_gram553_run0Rows.map Grid.ofRows
private theorem box30328_29_gram553_run0_eq : (box30328_29_gram552_left.bind (run row30328Orientation.signs 32 0x918498729172817287328730321081b782b68673807397a280a2a0516370317063b8b3a782b692a6a2b5b275a17587658673a6726572a3723172607282a0327071207210a8b78765a05121506520)) = box30328_29_gram553_run0 := by decide +kernel

private def box30328_29_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram553_run0.bind (run row30328Orientation.signs 7 0x9184987291728172873287303210))).map Grid.toRows)
private def box30328_29_gram553_run32 : Option (Grid 12) := box30328_29_gram553_run32Rows.map Grid.ofRows
private theorem box30328_29_gram553_run32_eq : (box30328_29_gram553_run0.bind (run row30328Orientation.signs 7 0x9184987291728172873287303210)) = box30328_29_gram553_run32 := by decide +kernel

private theorem box30328_29_gram553_run : box30328_29_gram552_left.bind (run row30328Orientation.signs 39 0x918498729172817287328730321081b782b68673807397a280a2a0516370317063b8b3a782b692a6a2b5b275a17587658673a6726572a3723172607282a0327071207210a8b78765a05121506520) = box30328_29_gram553_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x918498729172817287328730321081b782b68673807397a280a2a0516370317063b8b3a782b692a6a2b5b275a17587658673a6726572a3723172607282a0327071207210a8b78765a05121506520 box30328_29_gram553_run0_eq (box30328_29_gram553_run32_eq)

def box30328_29_gram553 : Tree 12 := .close 39 0x918498729172817287328730321081b782b68673807397a280a2a0516370317063b8b3a782b692a6a2b5b275a17587658673a6726572a3723172607282a0327071207210a8b78765a05121506520
private theorem box30328_29_gram553_checked : box30328_29_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram552_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram553_run (by decide +kernel)

private def box30328_29_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram552_right.bind (run row30328Orientation.signs 32 0x91849872917281728152873272518730321082b68673825397a280a271527251a051637032703170312063b8a8b7b3a782b692a6a2b5b3a5b275a17586738753a672a37260727152725182a053703270725071502150))).map Grid.toRows)
private def box30328_29_gram554_run0 : Option (Grid 12) := box30328_29_gram554_run0Rows.map Grid.ofRows
private theorem box30328_29_gram554_run0_eq : (box30328_29_gram552_right.bind (run row30328Orientation.signs 32 0x91849872917281728152873272518730321082b68673825397a280a271527251a051637032703170312063b8a8b7b3a782b692a6a2b5b3a5b275a17586738753a672a37260727152725182a053703270725071502150)) = box30328_29_gram554_run0 := by decide +kernel

private def box30328_29_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram554_run0.bind (run row30328Orientation.signs 11 0x91849872917281728152873272518730321082b68673))).map Grid.toRows)
private def box30328_29_gram554_run32 : Option (Grid 12) := box30328_29_gram554_run32Rows.map Grid.ofRows
private theorem box30328_29_gram554_run32_eq : (box30328_29_gram554_run0.bind (run row30328Orientation.signs 11 0x91849872917281728152873272518730321082b68673)) = box30328_29_gram554_run32 := by decide +kernel

private theorem box30328_29_gram554_run : box30328_29_gram552_right.bind (run row30328Orientation.signs 43 0x91849872917281728152873272518730321082b68673825397a280a271527251a051637032703170312063b8a8b7b3a782b692a6a2b5b3a5b275a17586738753a672a37260727152725182a053703270725071502150) = box30328_29_gram554_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x91849872917281728152873272518730321082b68673825397a280a271527251a051637032703170312063b8a8b7b3a782b692a6a2b5b3a5b275a17586738753a672a37260727152725182a053703270725071502150 box30328_29_gram554_run0_eq (box30328_29_gram554_run32_eq)

def box30328_29_gram554 : Tree 12 := .close 43 0x91849872917281728152873272518730321082b68673825397a280a271527251a051637032703170312063b8a8b7b3a782b692a6a2b5b3a5b275a17586738753a672a37260727152725182a053703270725071502150
private theorem box30328_29_gram554_checked : box30328_29_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram552_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram554_run (by decide +kernel)

def box30328_29_gram552 : Tree 12 := .split 53 0x63b882b6b37686738073a853a051a1b0a8b78765a072b0527251a051a1b0b2a0637065206572a07260727152b052b0717251a051a2b572b5b1a571a5b275a17571527251712072b571a56372a1b0b2a0a0b7b3a7b0a772b5a0b5b0a5ba75b052b2715370327072507150 0 5 (203704349958797) box30328_29_gram553 box30328_29_gram554
private theorem box30328_29_gram552_checked : box30328_29_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram551_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram552_run box30328_29_gram552_left_eq box30328_29_gram552_right_eq box30328_29_gram553_checked box30328_29_gram554_checked

private def box30328_29_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram551_right.bind (run row30328Orientation.signs 32 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370327065203120721063b8b3a7b1a571a58675a17587656572a3726072652071207210a2b572b571a5b2756372a1726072b052327071207210b2a672b571a5ba75))).map Grid.toRows)
private def box30328_29_gram555_run0 : Option (Grid 12) := box30328_29_gram555_run0Rows.map Grid.ofRows
private theorem box30328_29_gram555_run0_eq : (box30328_29_gram551_right.bind (run row30328Orientation.signs 32 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370327065203120721063b8b3a7b1a571a58675a17587656572a3726072652071207210a2b572b571a5b2756372a1726072b052327071207210b2a672b571a5ba75)) = box30328_29_gram555_run0 := by decide +kernel

private def box30328_29_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram555_run0.bind (run row30328Orientation.signs 30 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370))).map Grid.toRows)
private def box30328_29_gram555_run32 : Option (Grid 12) := box30328_29_gram555_run32Rows.map Grid.ofRows
private theorem box30328_29_gram555_run32_eq : (box30328_29_gram555_run0.bind (run row30328Orientation.signs 30 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370)) = box30328_29_gram555_run32 := by decide +kernel

private theorem box30328_29_gram555_run : box30328_29_gram551_right.bind (run row30328Orientation.signs 62 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370327065203120721063b8b3a7b1a571a58675a17587656572a3726072652071207210a2b572b571a5b2756372a1726072b052327071207210b2a672b571a5ba75) = box30328_29_gram555_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370327065203120721063b8b3a7b1a571a58675a17587656572a3726072652071207210a2b572b571a5b2756372a1726072b052327071207210b2a672b571a5ba75 box30328_29_gram555_run0_eq (box30328_29_gram555_run32_eq)

private def box30328_29_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram555_run32 0 0 0 5 (203704349958797) false).map Grid.toRows)
private def box30328_29_gram555_left : Option (Grid 12) := box30328_29_gram555_leftRows.map Grid.ofRows
private theorem box30328_29_gram555_left_eq : splitChild? row30328Orientation.signs box30328_29_gram555_run32 0 0 0 5 (203704349958797) false = box30328_29_gram555_left := by decide +kernel

private def box30328_29_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram555_run32 0 0 0 5 (203704349958797) true).map Grid.toRows)
private def box30328_29_gram555_right : Option (Grid 12) := box30328_29_gram555_rightRows.map Grid.ofRows
private theorem box30328_29_gram555_right_eq : splitChild? row30328Orientation.signs box30328_29_gram555_run32 0 0 0 5 (203704349958797) true = box30328_29_gram555_right := by decide +kernel

private def box30328_29_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram555_left.bind (run row30328Orientation.signs 32 0x853282a0a86053103210a8b782b68673807380a2a872a672a072607287528732a05182a03270317087307120721063b8a8b782b6b376a2b58765867380a23172a152b251a051215087306520))).map Grid.toRows)
private def box30328_29_gram556_run0 : Option (Grid 12) := box30328_29_gram556_run0Rows.map Grid.ofRows
private theorem box30328_29_gram556_run0_eq : (box30328_29_gram555_left.bind (run row30328Orientation.signs 32 0x853282a0a86053103210a8b782b68673807380a2a872a672a072607287528732a05182a03270317087307120721063b8a8b782b6b376a2b58765867380a23172a152b251a051215087306520)) = box30328_29_gram556_run0 := by decide +kernel

private def box30328_29_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram556_run0.bind (run row30328Orientation.signs 6 0x853282a0a86053103210a8b7))).map Grid.toRows)
private def box30328_29_gram556_run32 : Option (Grid 12) := box30328_29_gram556_run32Rows.map Grid.ofRows
private theorem box30328_29_gram556_run32_eq : (box30328_29_gram556_run0.bind (run row30328Orientation.signs 6 0x853282a0a86053103210a8b7)) = box30328_29_gram556_run32 := by decide +kernel

private theorem box30328_29_gram556_run : box30328_29_gram555_left.bind (run row30328Orientation.signs 38 0x853282a0a86053103210a8b782b68673807380a2a872a672a072607287528732a05182a03270317087307120721063b8a8b782b6b376a2b58765867380a23172a152b251a051215087306520) = box30328_29_gram556_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x853282a0a86053103210a8b782b68673807380a2a872a672a072607287528732a05182a03270317087307120721063b8a8b782b6b376a2b58765867380a23172a152b251a051215087306520 box30328_29_gram556_run0_eq (box30328_29_gram556_run32_eq)

def box30328_29_gram556 : Tree 12 := .close 38 0x853282a0a86053103210a8b782b68673807380a2a872a672a072607287528732a05182a03270317087307120721063b8a8b782b6b376a2b58765867380a23172a152b251a051215087306520
private theorem box30328_29_gram556_checked : box30328_29_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram555_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram556_run (by decide +kernel)

private def box30328_29_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram555_right.bind (run row30328Orientation.signs 31 0x918498a2987291728172a832873282a08730321082b686738073a85397a280a263703170531092a6a2b5b2758765a6726572a37231726072327072102150))).map Grid.toRows)
private def box30328_29_gram557_run0 : Option (Grid 12) := box30328_29_gram557_run0Rows.map Grid.ofRows
private theorem box30328_29_gram557_run0_eq : (box30328_29_gram555_right.bind (run row30328Orientation.signs 31 0x918498a2987291728172a832873282a08730321082b686738073a85397a280a263703170531092a6a2b5b2758765a6726572a37231726072327072102150)) = box30328_29_gram557_run0 := by decide +kernel

private theorem box30328_29_gram557_run : box30328_29_gram555_right.bind (run row30328Orientation.signs 31 0x918498a2987291728172a832873282a08730321082b686738073a85397a280a263703170531092a6a2b5b2758765a6726572a37231726072327072102150) = box30328_29_gram557_run0 :=
  box30328_29_gram557_run0_eq

def box30328_29_gram557 : Tree 12 := .close 31 0x918498a2987291728172a832873282a08730321082b686738073a85397a280a263703170531092a6a2b5b2758765a6726572a37231726072327072102150
private theorem box30328_29_gram557_checked : box30328_29_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram555_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram557_run (by decide +kernel)

def box30328_29_gram555 : Tree 12 := .split 62 0x63b882b6b3768673807380a282a063b8a8b782b6b37687658673807363706520b31063b8b376a2b5b27587658673a0726072b052b071b251a0516370327065203120721063b8b3a7b1a571a58675a17587656572a3726072652071207210a2b572b571a5b2756372a1726072b052327071207210b2a672b571a5ba75 0 5 (203704349958797) box30328_29_gram556 box30328_29_gram557
private theorem box30328_29_gram555_checked : box30328_29_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram551_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram555_run box30328_29_gram555_left_eq box30328_29_gram555_right_eq box30328_29_gram556_checked box30328_29_gram557_checked

def box30328_29_gram551 : Tree 12 := .split 1 0xa073 5 7 (-139431499210143) box30328_29_gram552 box30328_29_gram555
theorem box30328_29_gram551_checked : box30328_29_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram547_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram551_run box30328_29_gram551_left_eq box30328_29_gram551_right_eq box30328_29_gram552_checked box30328_29_gram555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
