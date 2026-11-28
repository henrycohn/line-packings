module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram71_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_19_gram72_run0 : Option (Grid 12) := box30328_19_gram72_run0Rows.map Grid.ofRows
private theorem box30328_19_gram72_run0_eq : (box30328_19_gram71_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_19_gram72_run0 := by decide +kernel

private theorem box30328_19_gram72_run : box30328_19_gram71_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_19_gram72_run0 :=
  box30328_19_gram72_run0_eq

private def box30328_19_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram72_run0 0 0 0 5 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram72_left : Option (Grid 12) := box30328_19_gram72_leftRows.map Grid.ofRows
private theorem box30328_19_gram72_left_eq : splitChild? row30328Orientation.signs box30328_19_gram72_run0 0 0 0 5 (92719166090920) false = box30328_19_gram72_left := by decide +kernel

private def box30328_19_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram72_run0 0 0 0 5 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram72_right : Option (Grid 12) := box30328_19_gram72_rightRows.map Grid.ofRows
private theorem box30328_19_gram72_right_eq : splitChild? row30328Orientation.signs box30328_19_gram72_run0 0 0 0 5 (92719166090920) true = box30328_19_gram72_right := by decide +kernel

private def box30328_19_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram72_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram73_run0 : Option (Grid 12) := box30328_19_gram73_run0Rows.map Grid.ofRows
private theorem box30328_19_gram73_run0_eq : (box30328_19_gram72_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram73_run0 := by decide +kernel

private theorem box30328_19_gram73_run : box30328_19_gram72_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram73_run0 :=
  box30328_19_gram73_run0_eq

private def box30328_19_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram73_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram73_left : Option (Grid 12) := box30328_19_gram73_leftRows.map Grid.ofRows
private theorem box30328_19_gram73_left_eq : splitChild? row30328Orientation.signs box30328_19_gram73_run0 0 0 0 7 (138624396537688) false = box30328_19_gram73_left := by decide +kernel

private def box30328_19_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram73_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram73_right : Option (Grid 12) := box30328_19_gram73_rightRows.map Grid.ofRows
private theorem box30328_19_gram73_right_eq : splitChild? row30328Orientation.signs box30328_19_gram73_run0 0 0 0 7 (138624396537688) true = box30328_19_gram73_right := by decide +kernel

private theorem box30328_19_gram74_run : box30328_19_gram73_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram73_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram73_left

private def box30328_19_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram73_left 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram74_left : Option (Grid 12) := box30328_19_gram74_leftRows.map Grid.ofRows
private theorem box30328_19_gram74_left_eq : splitChild? row30328Orientation.signs box30328_19_gram73_left 0 0 5 7 (-186226320703543) false = box30328_19_gram74_left := by decide +kernel

private def box30328_19_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram73_left 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram74_right : Option (Grid 12) := box30328_19_gram74_rightRows.map Grid.ofRows
private theorem box30328_19_gram74_right_eq : splitChild? row30328Orientation.signs box30328_19_gram73_left 0 0 5 7 (-186226320703543) true = box30328_19_gram74_right := by decide +kernel

private def box30328_19_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram74_left.bind (run row30328Orientation.signs 32 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320b210321063b853b731b772b571a5b0738053a372b052b3a032a086505320a1203120b21053b7b3a7b073b3a26572a372a0726072b0523270712072b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram75_run0 : Option (Grid 12) := box30328_19_gram75_run0Rows.map Grid.ofRows
private theorem box30328_19_gram75_run0_eq : (box30328_19_gram74_left.bind (run row30328Orientation.signs 32 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320b210321063b853b731b772b571a5b0738053a372b052b3a032a086505320a1203120b21053b7b3a7b073b3a26572a372a0726072b0523270712072b5b2a5ba75)) = box30328_19_gram75_run0 := by decide +kernel

private def box30328_19_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram75_run0.bind (run row30328Orientation.signs 32 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320))).map Grid.toRows)
private def box30328_19_gram75_run32 : Option (Grid 12) := box30328_19_gram75_run32Rows.map Grid.ofRows
private theorem box30328_19_gram75_run32_eq : (box30328_19_gram75_run0.bind (run row30328Orientation.signs 32 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320)) = box30328_19_gram75_run32 := by decide +kernel

private def box30328_19_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram75_run32.bind (run row30328Orientation.signs 8 0x20766073726370636372607270627632))).map Grid.toRows)
private def box30328_19_gram75_run64 : Option (Grid 12) := box30328_19_gram75_run64Rows.map Grid.ofRows
private theorem box30328_19_gram75_run64_eq : (box30328_19_gram75_run32.bind (run row30328Orientation.signs 8 0x20766073726370636372607270627632)) = box30328_19_gram75_run64 := by decide +kernel

private theorem box30328_19_gram75_run : box30328_19_gram74_left.bind (run row30328Orientation.signs 72 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320b210321063b853b731b772b571a5b0738053a372b052b3a032a086505320a1203120b21053b7b3a7b073b3a26572a372a0726072b0523270712072b5b2a5ba75) = box30328_19_gram75_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320b210321063b853b731b772b571a5b0738053a372b052b3a032a086505320a1203120b21053b7b3a7b073b3a26572a372a0726072b0523270712072b5b2a5ba75 box30328_19_gram75_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320 box30328_19_gram75_run32_eq (box30328_19_gram75_run64_eq))

def box30328_19_gram75 : Tree 12 := .close 72 0x2076607372637063637260727062763272607630321063b8b38731a560738653a37263726072873265b0a1b05320321063b853b782b672b531a5b0738653a3726372a072b05265b0a1b0b3a082305320b210321063b853b731b772b571a5b0738053a372b052b3a032a086505320a1203120b21053b7b3a7b073b3a26572a372a0726072b0523270712072b5b2a5ba75
private theorem box30328_19_gram75_checked : box30328_19_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram75_run (by decide +kernel)

private def box30328_19_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram74_right.bind (run row30328Orientation.signs 9 0xb073b3a7a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram76_run0 : Option (Grid 12) := box30328_19_gram76_run0Rows.map Grid.ofRows
private theorem box30328_19_gram76_run0_eq : (box30328_19_gram74_right.bind (run row30328Orientation.signs 9 0xb073b3a7a372a072b052327072b5b2a5ba75)) = box30328_19_gram76_run0 := by decide +kernel

private theorem box30328_19_gram76_run : box30328_19_gram74_right.bind (run row30328Orientation.signs 9 0xb073b3a7a372a072b052327072b5b2a5ba75) = box30328_19_gram76_run0 :=
  box30328_19_gram76_run0_eq

private def box30328_19_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram76_run0 0 0 0 5 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram76_left : Option (Grid 12) := box30328_19_gram76_leftRows.map Grid.ofRows
private theorem box30328_19_gram76_left_eq : splitChild? row30328Orientation.signs box30328_19_gram76_run0 0 0 0 5 (81242858479228) false = box30328_19_gram76_left := by decide +kernel

private def box30328_19_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram76_run0 0 0 0 5 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram76_right : Option (Grid 12) := box30328_19_gram76_rightRows.map Grid.ofRows
private theorem box30328_19_gram76_right_eq : splitChild? row30328Orientation.signs box30328_19_gram76_run0 0 0 0 5 (81242858479228) true = box30328_19_gram76_right := by decide +kernel

private theorem box30328_19_gram77_run : box30328_19_gram76_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram76_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram76_left

private def box30328_19_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram76_left 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram77_left : Option (Grid 12) := box30328_19_gram77_leftRows.map Grid.ofRows
private theorem box30328_19_gram77_left_eq : splitChild? row30328Orientation.signs box30328_19_gram76_left 0 0 0 7 (127148088925996) false = box30328_19_gram77_left := by decide +kernel

private def box30328_19_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram76_left 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram77_right : Option (Grid 12) := box30328_19_gram77_rightRows.map Grid.ofRows
private theorem box30328_19_gram77_right_eq : splitChild? row30328Orientation.signs box30328_19_gram76_left 0 0 0 7 (127148088925996) true = box30328_19_gram77_right := by decide +kernel

private def box30328_19_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram77_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250))).map Grid.toRows)
private def box30328_19_gram78_run0 : Option (Grid 12) := box30328_19_gram78_run0Rows.map Grid.ofRows
private theorem box30328_19_gram78_run0_eq : (box30328_19_gram77_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250)) = box30328_19_gram78_run0 := by decide +kernel

private theorem box30328_19_gram78_run : box30328_19_gram77_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250) = box30328_19_gram78_run0 :=
  box30328_19_gram78_run0_eq

def box30328_19_gram78 : Tree 12 := .close 7 0xb0a5b075b073b3a2a07232707250
private theorem box30328_19_gram78_checked : box30328_19_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram77_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram78_run (by decide +kernel)

private def box30328_19_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram77_right.bind (run row30328Orientation.signs 12 0xb0a5b075a075b073a072b3a072a0a073a372a07232707230))).map Grid.toRows)
private def box30328_19_gram79_run0 : Option (Grid 12) := box30328_19_gram79_run0Rows.map Grid.ofRows
private theorem box30328_19_gram79_run0_eq : (box30328_19_gram77_right.bind (run row30328Orientation.signs 12 0xb0a5b075a075b073a072b3a072a0a073a372a07232707230)) = box30328_19_gram79_run0 := by decide +kernel

private theorem box30328_19_gram79_run : box30328_19_gram77_right.bind (run row30328Orientation.signs 12 0xb0a5b075a075b073a072b3a072a0a073a372a07232707230) = box30328_19_gram79_run0 :=
  box30328_19_gram79_run0_eq

def box30328_19_gram79 : Tree 12 := .close 12 0xb0a5b075a075b073a072b3a072a0a073a372a07232707230
private theorem box30328_19_gram79_checked : box30328_19_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram77_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram79_run (by decide +kernel)

def box30328_19_gram77 : Tree 12 := .split 0 0x0 0 7 (127148088925996) box30328_19_gram78 box30328_19_gram79
private theorem box30328_19_gram77_checked : box30328_19_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram76_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram77_run box30328_19_gram77_left_eq box30328_19_gram77_right_eq box30328_19_gram78_checked box30328_19_gram79_checked

private def box30328_19_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram76_right.bind (run row30328Orientation.signs 32 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320b21053b772b5b073b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150))).map Grid.toRows)
private def box30328_19_gram80_run0 : Option (Grid 12) := box30328_19_gram80_run0Rows.map Grid.ofRows
private theorem box30328_19_gram80_run0_eq : (box30328_19_gram76_right.bind (run row30328Orientation.signs 32 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320b21053b772b5b073b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150)) = box30328_19_gram80_run0 := by decide +kernel

private def box30328_19_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram80_run0.bind (run row30328Orientation.signs 32 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320))).map Grid.toRows)
private def box30328_19_gram80_run32 : Option (Grid 12) := box30328_19_gram80_run32Rows.map Grid.ofRows
private theorem box30328_19_gram80_run32_eq : (box30328_19_gram80_run0.bind (run row30328Orientation.signs 32 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320)) = box30328_19_gram80_run32 := by decide +kernel

private def box30328_19_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram80_run32.bind (run row30328Orientation.signs 9 0x503131503120321053b7b352325031505320))).map Grid.toRows)
private def box30328_19_gram80_run64 : Option (Grid 12) := box30328_19_gram80_run64Rows.map Grid.ofRows
private theorem box30328_19_gram80_run64_eq : (box30328_19_gram80_run32.bind (run row30328Orientation.signs 9 0x503131503120321053b7b352325031505320)) = box30328_19_gram80_run64 := by decide +kernel

private theorem box30328_19_gram80_run : box30328_19_gram76_right.bind (run row30328Orientation.signs 73 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320b21053b772b5b073b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150) = box30328_19_gram80_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320b21053b772b5b073b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150 box30328_19_gram80_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320 box30328_19_gram80_run32_eq (box30328_19_gram80_run64_eq))

def box30328_19_gram80 : Tree 12 := .close 73 0x503131503120321053b7b352325031505320321053b731a5a372a132b3a0325053203120321053b731b772b571a5b073a372a072a132b3a03250532071203120b21072b5b073a372a072b052b3a032505320b21053b772b5b073b3a0b210b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150
private theorem box30328_19_gram80_checked : box30328_19_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram80_run (by decide +kernel)

def box30328_19_gram76 : Tree 12 := .split 9 0xb073b3a7a372a072b052327072b5b2a5ba75 0 5 (81242858479228) box30328_19_gram77 box30328_19_gram80
private theorem box30328_19_gram76_checked : box30328_19_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram74_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram76_run box30328_19_gram76_left_eq box30328_19_gram76_right_eq box30328_19_gram77_checked box30328_19_gram80_checked

def box30328_19_gram74 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram75 box30328_19_gram76
private theorem box30328_19_gram74_checked : box30328_19_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram74_run box30328_19_gram74_left_eq box30328_19_gram74_right_eq box30328_19_gram75_checked box30328_19_gram76_checked

private def box30328_19_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram73_right.bind (run row30328Orientation.signs 32 0x76306320607363b886536372607265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_19_gram81_run0 : Option (Grid 12) := box30328_19_gram81_run0Rows.map Grid.ofRows
private theorem box30328_19_gram81_run0_eq : (box30328_19_gram73_right.bind (run row30328Orientation.signs 32 0x76306320607363b886536372607265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230)) = box30328_19_gram81_run0 := by decide +kernel

private def box30328_19_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram81_run0.bind (run row30328Orientation.signs 3 0x763063206073))).map Grid.toRows)
private def box30328_19_gram81_run32 : Option (Grid 12) := box30328_19_gram81_run32Rows.map Grid.ofRows
private theorem box30328_19_gram81_run32_eq : (box30328_19_gram81_run0.bind (run row30328Orientation.signs 3 0x763063206073)) = box30328_19_gram81_run32 := by decide +kernel

private theorem box30328_19_gram81_run : box30328_19_gram73_right.bind (run row30328Orientation.signs 35 0x76306320607363b886536372607265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230) = box30328_19_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x76306320607363b886536372607265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230 box30328_19_gram81_run0_eq (box30328_19_gram81_run32_eq)

def box30328_19_gram81 : Tree 12 := .close 35 0x76306320607363b886536372607265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230
private theorem box30328_19_gram81_checked : box30328_19_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram81_run (by decide +kernel)

def box30328_19_gram73 : Tree 12 := .split 1 0x2150 0 7 (138624396537688) box30328_19_gram74 box30328_19_gram81
private theorem box30328_19_gram73_checked : box30328_19_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram73_run box30328_19_gram73_left_eq box30328_19_gram73_right_eq box30328_19_gram74_checked box30328_19_gram81_checked

private def box30328_19_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram72_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_19_gram82_run0 : Option (Grid 12) := box30328_19_gram82_run0Rows.map Grid.ofRows
private theorem box30328_19_gram82_run0_eq : (box30328_19_gram72_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_19_gram82_run0 := by decide +kernel

private theorem box30328_19_gram82_run : box30328_19_gram72_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_19_gram82_run0 :=
  box30328_19_gram82_run0_eq

private def box30328_19_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram82_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram82_left : Option (Grid 12) := box30328_19_gram82_leftRows.map Grid.ofRows
private theorem box30328_19_gram82_left_eq : splitChild? row30328Orientation.signs box30328_19_gram82_run0 0 0 0 7 (138624396537688) false = box30328_19_gram82_left := by decide +kernel

private def box30328_19_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram82_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram82_right : Option (Grid 12) := box30328_19_gram82_rightRows.map Grid.ofRows
private theorem box30328_19_gram82_right_eq : splitChild? row30328Orientation.signs box30328_19_gram82_run0 0 0 0 7 (138624396537688) true = box30328_19_gram82_right := by decide +kernel

private theorem box30328_19_gram83_run : box30328_19_gram82_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram82_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram82_left

private def box30328_19_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram82_left 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram83_left : Option (Grid 12) := box30328_19_gram83_leftRows.map Grid.ofRows
private theorem box30328_19_gram83_left_eq : splitChild? row30328Orientation.signs box30328_19_gram82_left 0 0 5 7 (-186226320703543) false = box30328_19_gram83_left := by decide +kernel

private def box30328_19_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram82_left 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram83_right : Option (Grid 12) := box30328_19_gram83_rightRows.map Grid.ofRows
private theorem box30328_19_gram83_right_eq : splitChild? row30328Orientation.signs box30328_19_gram82_left 0 0 5 7 (-186226320703543) true = box30328_19_gram83_right := by decide +kernel

private def box30328_19_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram83_left.bind (run row30328Orientation.signs 32 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5a0726052a051a1b053b772b5b073a6726572a372b052b3a032a0b21072b5b073b052b3a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_19_gram84_run0 : Option (Grid 12) := box30328_19_gram84_run0Rows.map Grid.ofRows
private theorem box30328_19_gram84_run0_eq : (box30328_19_gram83_left.bind (run row30328Orientation.signs 32 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5a0726052a051a1b053b772b5b073a6726572a372b052b3a032a0b21072b5b073b052b3a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250)) = box30328_19_gram84_run0 := by decide +kernel

private def box30328_19_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram84_run0.bind (run row30328Orientation.signs 24 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5))).map Grid.toRows)
private def box30328_19_gram84_run32 : Option (Grid 12) := box30328_19_gram84_run32Rows.map Grid.ofRows
private theorem box30328_19_gram84_run32_eq : (box30328_19_gram84_run0.bind (run row30328Orientation.signs 24 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5)) = box30328_19_gram84_run32 := by decide +kernel

private theorem box30328_19_gram84_run : box30328_19_gram83_left.bind (run row30328Orientation.signs 56 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5a0726052a051a1b053b772b5b073a6726572a372b052b3a032a0b21072b5b073b052b3a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250) = box30328_19_gram84_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5a0726052a051a1b053b772b5b073a6726572a372b052b3a032a0b21072b5b073b052b3a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250 box30328_19_gram84_run0_eq (box30328_19_gram84_run32_eq)

private def box30328_19_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram84_run32 0 0 0 5 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram84_left : Option (Grid 12) := box30328_19_gram84_leftRows.map Grid.ofRows
private theorem box30328_19_gram84_left_eq : splitChild? row30328Orientation.signs box30328_19_gram84_run32 0 0 0 5 (104195473702612) false = box30328_19_gram84_left := by decide +kernel

private def box30328_19_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram84_run32 0 0 0 5 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram84_right : Option (Grid 12) := box30328_19_gram84_rightRows.map Grid.ofRows
private theorem box30328_19_gram84_right_eq : splitChild? row30328Orientation.signs box30328_19_gram84_run32 0 0 0 5 (104195473702612) true = box30328_19_gram84_right := by decide +kernel

private def box30328_19_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram84_left.bind (run row30328Orientation.signs 18 0x20656583607385636372763265325320321063b872b58653637265b0b250315021505320))).map Grid.toRows)
private def box30328_19_gram85_run0 : Option (Grid 12) := box30328_19_gram85_run0Rows.map Grid.ofRows
private theorem box30328_19_gram85_run0_eq : (box30328_19_gram84_left.bind (run row30328Orientation.signs 18 0x20656583607385636372763265325320321063b872b58653637265b0b250315021505320)) = box30328_19_gram85_run0 := by decide +kernel

private theorem box30328_19_gram85_run : box30328_19_gram84_left.bind (run row30328Orientation.signs 18 0x20656583607385636372763265325320321063b872b58653637265b0b250315021505320) = box30328_19_gram85_run0 :=
  box30328_19_gram85_run0_eq

def box30328_19_gram85 : Tree 12 := .close 18 0x20656583607385636372763265325320321063b872b58653637265b0b250315021505320
private theorem box30328_19_gram85_checked : box30328_19_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram85_run (by decide +kernel)

private def box30328_19_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram84_right.bind (run row30328Orientation.signs 19 0x6520658360736372605276325320321063b872b531a58653a372637265b0b250215053203210))).map Grid.toRows)
private def box30328_19_gram86_run0 : Option (Grid 12) := box30328_19_gram86_run0Rows.map Grid.ofRows
private theorem box30328_19_gram86_run0_eq : (box30328_19_gram84_right.bind (run row30328Orientation.signs 19 0x6520658360736372605276325320321063b872b531a58653a372637265b0b250215053203210)) = box30328_19_gram86_run0 := by decide +kernel

private theorem box30328_19_gram86_run : box30328_19_gram84_right.bind (run row30328Orientation.signs 19 0x6520658360736372605276325320321063b872b531a58653a372637265b0b250215053203210) = box30328_19_gram86_run0 :=
  box30328_19_gram86_run0_eq

def box30328_19_gram86 : Tree 12 := .close 19 0x6520658360736372605276325320321063b872b531a58653a372637265b0b250215053203210
private theorem box30328_19_gram86_checked : box30328_19_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram86_run (by decide +kernel)

def box30328_19_gram84 : Tree 12 := .split 56 0x63b831a5a37286a05320321031a5a853a3725320321031a5a3725320321031a5a3725320321031a5a3725320321031a5a0726052a051a1b053b772b5b073a6726572a372b052b3a032a0b21072b5b073b052b3a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250 0 5 (104195473702612) box30328_19_gram85 box30328_19_gram86
private theorem box30328_19_gram84_checked : box30328_19_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram84_run box30328_19_gram84_left_eq box30328_19_gram84_right_eq box30328_19_gram85_checked box30328_19_gram86_checked

private def box30328_19_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram83_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram87_run0 : Option (Grid 12) := box30328_19_gram87_run0Rows.map Grid.ofRows
private theorem box30328_19_gram87_run0_eq : (box30328_19_gram83_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75)) = box30328_19_gram87_run0 := by decide +kernel

private theorem box30328_19_gram87_run : box30328_19_gram83_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75) = box30328_19_gram87_run0 :=
  box30328_19_gram87_run0_eq

private def box30328_19_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram87_run0 0 0 0 5 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram87_left : Option (Grid 12) := box30328_19_gram87_leftRows.map Grid.ofRows
private theorem box30328_19_gram87_left_eq : splitChild? row30328Orientation.signs box30328_19_gram87_run0 0 0 0 5 (104195473702612) false = box30328_19_gram87_left := by decide +kernel

private def box30328_19_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram87_run0 0 0 0 5 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram87_right : Option (Grid 12) := box30328_19_gram87_rightRows.map Grid.ofRows
private theorem box30328_19_gram87_right_eq : splitChild? row30328Orientation.signs box30328_19_gram87_run0 0 0 0 5 (104195473702612) true = box30328_19_gram87_right := by decide +kernel

private def box30328_19_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram87_left.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150))).map Grid.toRows)
private def box30328_19_gram88_run0 : Option (Grid 12) := box30328_19_gram88_run0Rows.map Grid.ofRows
private theorem box30328_19_gram88_run0_eq : (box30328_19_gram87_left.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150)) = box30328_19_gram88_run0 := by decide +kernel

private def box30328_19_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram88_run0.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073))).map Grid.toRows)
private def box30328_19_gram88_run32 : Option (Grid 12) := box30328_19_gram88_run32Rows.map Grid.ofRows
private theorem box30328_19_gram88_run32_eq : (box30328_19_gram88_run0.bind (run row30328Orientation.signs 32 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073)) = box30328_19_gram88_run32 := by decide +kernel

private def box30328_19_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram88_run32.bind (run row30328Orientation.signs 11 0x7632321063b886536372b35265b031505320321063b8))).map Grid.toRows)
private def box30328_19_gram88_run64 : Option (Grid 12) := box30328_19_gram88_run64Rows.map Grid.ofRows
private theorem box30328_19_gram88_run64_eq : (box30328_19_gram88_run32.bind (run row30328Orientation.signs 11 0x7632321063b886536372b35265b031505320321063b8)) = box30328_19_gram88_run64 := by decide +kernel

private theorem box30328_19_gram88_run : box30328_19_gram87_left.bind (run row30328Orientation.signs 75 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150) = box30328_19_gram88_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150 box30328_19_gram88_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073 box30328_19_gram88_run32_eq (box30328_19_gram88_run64_eq))

def box30328_19_gram88 : Tree 12 := .close 75 0x7632321063b886536372b35265b031505320321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b052b3a0b250b210321031b772b571a5b073a372a172a072b052b3a071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150
private theorem box30328_19_gram88_checked : box30328_19_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram88_run (by decide +kernel)

private def box30328_19_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram87_right.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120b0522150))).map Grid.toRows)
private def box30328_19_gram89_run0 : Option (Grid 12) := box30328_19_gram89_run0Rows.map Grid.ofRows
private theorem box30328_19_gram89_run0_eq : (box30328_19_gram87_right.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120b0522150)) = box30328_19_gram89_run0 := by decide +kernel

private def box30328_19_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram89_run0.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5))).map Grid.toRows)
private def box30328_19_gram89_run32 : Option (Grid 12) := box30328_19_gram89_run32Rows.map Grid.ofRows
private theorem box30328_19_gram89_run32_eq : (box30328_19_gram89_run0.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5)) = box30328_19_gram89_run32 := by decide +kernel

private def box30328_19_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram89_run32.bind (run row30328Orientation.signs 15 0x85636372763265325320321063b872b58650b25031505320321053b731a5))).map Grid.toRows)
private def box30328_19_gram89_run64 : Option (Grid 12) := box30328_19_gram89_run64Rows.map Grid.ofRows
private theorem box30328_19_gram89_run64_eq : (box30328_19_gram89_run32.bind (run row30328Orientation.signs 15 0x85636372763265325320321063b872b58650b25031505320321053b731a5)) = box30328_19_gram89_run64 := by decide +kernel

private theorem box30328_19_gram89_run : box30328_19_gram87_right.bind (run row30328Orientation.signs 79 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120b0522150) = box30328_19_gram89_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120b0522150 box30328_19_gram89_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5 box30328_19_gram89_run32_eq (box30328_19_gram89_run64_eq))

def box30328_19_gram89 : Tree 12 := .close 79 0x85636372763265325320321063b872b58650b25031505320321053b731a5b07380536072a132b3a05320321053b731b772b571a5b073a3726372a172a051b3a0b250321031b772b571a5b0736572a372a172a072b3a03270b25072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120b0522150
private theorem box30328_19_gram89_checked : box30328_19_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram89_run (by decide +kernel)

def box30328_19_gram87 : Tree 12 := .split 14 0xb073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75 0 5 (104195473702612) box30328_19_gram88 box30328_19_gram89
private theorem box30328_19_gram87_checked : box30328_19_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram87_run box30328_19_gram87_left_eq box30328_19_gram87_right_eq box30328_19_gram88_checked box30328_19_gram89_checked

def box30328_19_gram83 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram84 box30328_19_gram87
private theorem box30328_19_gram83_checked : box30328_19_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram83_run box30328_19_gram83_left_eq box30328_19_gram83_right_eq box30328_19_gram84_checked box30328_19_gram87_checked

private def box30328_19_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram82_right.bind (run row30328Orientation.signs 32 0xa23032878276867587656572a37275623270726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a08230b2a7b0a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_19_gram90_run0 : Option (Grid 12) := box30328_19_gram90_run0Rows.map Grid.ofRows
private theorem box30328_19_gram90_run0_eq : (box30328_19_gram82_right.bind (run row30328Orientation.signs 32 0xa23032878276867587656572a37275623270726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a08230b2a7b0a7b0a5a07380736572a3726372a07232707230)) = box30328_19_gram90_run0 := by decide +kernel

private def box30328_19_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram90_run0.bind (run row30328Orientation.signs 8 0xa23032878276867587656572a3727562))).map Grid.toRows)
private def box30328_19_gram90_run32 : Option (Grid 12) := box30328_19_gram90_run32Rows.map Grid.ofRows
private theorem box30328_19_gram90_run32_eq : (box30328_19_gram90_run0.bind (run row30328Orientation.signs 8 0xa23032878276867587656572a3727562)) = box30328_19_gram90_run32 := by decide +kernel

private theorem box30328_19_gram90_run : box30328_19_gram82_right.bind (run row30328Orientation.signs 40 0xa23032878276867587656572a37275623270726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a08230b2a7b0a7b0a5a07380736572a3726372a07232707230) = box30328_19_gram90_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa23032878276867587656572a37275623270726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a08230b2a7b0a7b0a5a07380736572a3726372a07232707230 box30328_19_gram90_run0_eq (box30328_19_gram90_run32_eq)

def box30328_19_gram90 : Tree 12 := .close 40 0xa23032878276867587656572a37275623270726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a08230b2a7b0a7b0a5a07380736572a3726372a07232707230
private theorem box30328_19_gram90_checked : box30328_19_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram90_run (by decide +kernel)

def box30328_19_gram82 : Tree 12 := .split 2 0x31202150 0 7 (138624396537688) box30328_19_gram83 box30328_19_gram90
private theorem box30328_19_gram82_checked : box30328_19_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram82_run box30328_19_gram82_left_eq box30328_19_gram82_right_eq box30328_19_gram83_checked box30328_19_gram90_checked

def box30328_19_gram72 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (92719166090920) box30328_19_gram73 box30328_19_gram82
theorem box30328_19_gram72_checked : box30328_19_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram72_run box30328_19_gram72_left_eq box30328_19_gram72_right_eq box30328_19_gram73_checked box30328_19_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
