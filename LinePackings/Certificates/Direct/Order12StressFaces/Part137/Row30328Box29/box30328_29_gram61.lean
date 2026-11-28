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
private def box30328_29_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram60_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_29_gram61_run0 : Option (Grid 12) := box30328_29_gram61_run0Rows.map Grid.ofRows
private theorem box30328_29_gram61_run0_eq : (box30328_29_gram60_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_29_gram61_run0 := by decide +kernel

private theorem box30328_29_gram61_run : box30328_29_gram60_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_29_gram61_run0 :=
  box30328_29_gram61_run0_eq

private def box30328_29_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram61_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram61_left : Option (Grid 12) := box30328_29_gram61_leftRows.map Grid.ofRows
private theorem box30328_29_gram61_left_eq : splitChild? row30328Orientation.signs box30328_29_gram61_run0 0 0 0 7 (85577842500922) false = box30328_29_gram61_left := by decide +kernel

private def box30328_29_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram61_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram61_right : Option (Grid 12) := box30328_29_gram61_rightRows.map Grid.ofRows
private theorem box30328_29_gram61_right_eq : splitChild? row30328Orientation.signs box30328_29_gram61_run0 0 0 0 7 (85577842500922) true = box30328_29_gram61_right := by decide +kernel

private def box30328_29_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram61_left.bind (run row30328Orientation.signs 9 0xa051712072b571a5a172b052b27171207210))).map Grid.toRows)
private def box30328_29_gram62_run0 : Option (Grid 12) := box30328_29_gram62_run0Rows.map Grid.ofRows
private theorem box30328_29_gram62_run0_eq : (box30328_29_gram61_left.bind (run row30328Orientation.signs 9 0xa051712072b571a5a172b052b27171207210)) = box30328_29_gram62_run0 := by decide +kernel

private theorem box30328_29_gram62_run : box30328_29_gram61_left.bind (run row30328Orientation.signs 9 0xa051712072b571a5a172b052b27171207210) = box30328_29_gram62_run0 :=
  box30328_29_gram62_run0_eq

private def box30328_29_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram62_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram62_left : Option (Grid 12) := box30328_29_gram62_leftRows.map Grid.ofRows
private theorem box30328_29_gram62_left_eq : splitChild? row30328Orientation.signs box30328_29_gram62_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram62_left := by decide +kernel

private def box30328_29_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram62_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram62_right : Option (Grid 12) := box30328_29_gram62_rightRows.map Grid.ofRows
private theorem box30328_29_gram62_right_eq : splitChild? row30328Orientation.signs box30328_29_gram62_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram62_right := by decide +kernel

private def box30328_29_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram62_left.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075))).map Grid.toRows)
private def box30328_29_gram63_run0 : Option (Grid 12) := box30328_29_gram63_run0Rows.map Grid.ofRows
private theorem box30328_29_gram63_run0_eq : (box30328_29_gram62_left.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075)) = box30328_29_gram63_run0 := by decide +kernel

private theorem box30328_29_gram63_run : box30328_29_gram62_left.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075) = box30328_29_gram63_run0 :=
  box30328_29_gram63_run0_eq

def box30328_29_gram63 : Tree 12 := .close 4 0xb0a7ba75b075a075
private theorem box30328_29_gram63_checked : box30328_29_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram63_run (by decide +kernel)

private def box30328_29_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram62_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram64_run0 : Option (Grid 12) := box30328_29_gram64_run0Rows.map Grid.ofRows
private theorem box30328_29_gram64_run0_eq : (box30328_29_gram62_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram64_run0 := by decide +kernel

private theorem box30328_29_gram64_run : box30328_29_gram62_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram64_run0 :=
  box30328_29_gram64_run0_eq

def box30328_29_gram64 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram64_checked : box30328_29_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram64_run (by decide +kernel)

def box30328_29_gram62 : Tree 12 := .split 9 0xa051712072b571a5a172b052b27171207210 5 7 (-199344004237883) box30328_29_gram63 box30328_29_gram64
private theorem box30328_29_gram62_checked : box30328_29_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram62_run box30328_29_gram62_left_eq box30328_29_gram62_right_eq box30328_29_gram63_checked box30328_29_gram64_checked

private def box30328_29_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram61_right.bind (run row30328Orientation.signs 25 0xb052a120b210a072b071a051b073b3a0a370a1207120721071a5b073a072a051a1207210b3a7a372a0723270723071207210))).map Grid.toRows)
private def box30328_29_gram65_run0 : Option (Grid 12) := box30328_29_gram65_run0Rows.map Grid.ofRows
private theorem box30328_29_gram65_run0_eq : (box30328_29_gram61_right.bind (run row30328Orientation.signs 25 0xb052a120b210a072b071a051b073b3a0a370a1207120721071a5b073a072a051a1207210b3a7a372a0723270723071207210)) = box30328_29_gram65_run0 := by decide +kernel

private theorem box30328_29_gram65_run : box30328_29_gram61_right.bind (run row30328Orientation.signs 25 0xb052a120b210a072b071a051b073b3a0a370a1207120721071a5b073a072a051a1207210b3a7a372a0723270723071207210) = box30328_29_gram65_run0 :=
  box30328_29_gram65_run0_eq

private def box30328_29_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram65_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram65_left : Option (Grid 12) := box30328_29_gram65_leftRows.map Grid.ofRows
private theorem box30328_29_gram65_left_eq : splitChild? row30328Orientation.signs box30328_29_gram65_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram65_left := by decide +kernel

private def box30328_29_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram65_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram65_right : Option (Grid 12) := box30328_29_gram65_rightRows.map Grid.ofRows
private theorem box30328_29_gram65_right_eq : splitChild? row30328Orientation.signs box30328_29_gram65_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram65_right := by decide +kernel

private def box30328_29_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram65_left.bind (run row30328Orientation.signs 32 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7b073a372b3a03120321031b7b073a372a072b3a031207210321031b7b073a372a072b3a03270712031207210a372a072b071327071207210a8b572b571a5ba75))).map Grid.toRows)
private def box30328_29_gram66_run0 : Option (Grid 12) := box30328_29_gram66_run0Rows.map Grid.ofRows
private theorem box30328_29_gram66_run0_eq : (box30328_29_gram65_left.bind (run row30328Orientation.signs 32 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7b073a372b3a03120321031b7b073a372a072b3a031207210321031b7b073a372a072b3a03270712031207210a372a072b071327071207210a8b572b571a5ba75)) = box30328_29_gram66_run0 := by decide +kernel

private def box30328_29_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram66_run0.bind (run row30328Orientation.signs 17 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7))).map Grid.toRows)
private def box30328_29_gram66_run32 : Option (Grid 12) := box30328_29_gram66_run32Rows.map Grid.ofRows
private theorem box30328_29_gram66_run32_eq : (box30328_29_gram66_run0.bind (run row30328Orientation.signs 17 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7)) = box30328_29_gram66_run32 := by decide +kernel

private theorem box30328_29_gram66_run : box30328_29_gram65_left.bind (run row30328Orientation.signs 49 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7b073a372b3a03120321031b7b073a372a072b3a031207210321031b7b073a372a072b3a03270712031207210a372a072b071327071207210a8b572b571a5ba75) = box30328_29_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7b073a372b3a03120321031b7b073a372a072b3a031207210321031b7b073a372a072b3a03270712031207210a372a072b071327071207210a8b572b571a5ba75 box30328_29_gram66_run0_eq (box30328_29_gram66_run32_eq)

private def box30328_29_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram66_run32 0 0 0 5 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram66_left : Option (Grid 12) := box30328_29_gram66_leftRows.map Grid.ofRows
private theorem box30328_29_gram66_left_eq : splitChild? row30328Orientation.signs box30328_29_gram66_run32 0 0 0 5 (102453057852047) false = box30328_29_gram66_left := by decide +kernel

private def box30328_29_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram66_run32 0 0 0 5 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram66_right : Option (Grid 12) := box30328_29_gram66_rightRows.map Grid.ofRows
private theorem box30328_29_gram66_right_eq : splitChild? row30328Orientation.signs box30328_29_gram66_run32 0 0 0 5 (102453057852047) true = box30328_29_gram66_right := by decide +kernel

private def box30328_29_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram66_left.bind (run row30328Orientation.signs 32 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210321063b882b68653a2538253a37263724231403165b08230713053203120321086ba8073a8538753a6726572a37260723150721053b731b77120312042512150))).map Grid.toRows)
private def box30328_29_gram67_run0 : Option (Grid 12) := box30328_29_gram67_run0Rows.map Grid.ofRows
private theorem box30328_29_gram67_run0_eq : (box30328_29_gram66_left.bind (run row30328Orientation.signs 32 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210321063b882b68653a2538253a37263724231403165b08230713053203120321086ba8073a8538753a6726572a37260723150721053b731b77120312042512150)) = box30328_29_gram67_run0 := by decide +kernel

private def box30328_29_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram67_run0.bind (run row30328Orientation.signs 32 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210))).map Grid.toRows)
private def box30328_29_gram67_run32 : Option (Grid 12) := box30328_29_gram67_run32Rows.map Grid.ofRows
private theorem box30328_29_gram67_run32_eq : (box30328_29_gram67_run0.bind (run row30328Orientation.signs 32 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210)) = box30328_29_gram67_run32 := by decide +kernel

private def box30328_29_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram67_run32.bind (run row30328Orientation.signs 12 0x4362634264324271746164a963b8865374a243a274824382))).map Grid.toRows)
private def box30328_29_gram67_run64 : Option (Grid 12) := box30328_29_gram67_run64Rows.map Grid.ofRows
private theorem box30328_29_gram67_run64_eq : (box30328_29_gram67_run32.bind (run row30328Orientation.signs 12 0x4362634264324271746164a963b8865374a243a274824382)) = box30328_29_gram67_run64 := by decide +kernel

private theorem box30328_29_gram67_run : box30328_29_gram66_left.bind (run row30328Orientation.signs 76 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210321063b882b68653a2538253a37263724231403165b08230713053203120321086ba8073a8538753a6726572a37260723150721053b731b77120312042512150) = box30328_29_gram67_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210321063b882b68653a2538253a37263724231403165b08230713053203120321086ba8073a8538753a6726572a37260723150721053b731b77120312042512150 box30328_29_gram67_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210 box30328_29_gram67_run32_eq (box30328_29_gram67_run64_eq))

def box30328_29_gram67 : Tree 12 := .close 76 0x4362634264324271746164a963b8865374a243a27482438263726172a632a43274324271423163b8865343a2748243828732653274324271423163b843b882b674838653a25343a2a3728732653242715320b41074107210321063b882b68653a2538253a37263724231403165b08230713053203120321086ba8073a8538753a6726572a37260723150721053b731b77120312042512150
private theorem box30328_29_gram67_checked : box30328_29_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram67_run (by decide +kernel)

private def box30328_29_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram66_right.bind (run row30328Orientation.signs 5 0x8073875353b742512150))).map Grid.toRows)
private def box30328_29_gram68_run0 : Option (Grid 12) := box30328_29_gram68_run0Rows.map Grid.ofRows
private theorem box30328_29_gram68_run0_eq : (box30328_29_gram66_right.bind (run row30328Orientation.signs 5 0x8073875353b742512150)) = box30328_29_gram68_run0 := by decide +kernel

private theorem box30328_29_gram68_run : box30328_29_gram66_right.bind (run row30328Orientation.signs 5 0x8073875353b742512150) = box30328_29_gram68_run0 :=
  box30328_29_gram68_run0_eq

private def box30328_29_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram68_run0 0 0 0 7 (91202914284630) false).map Grid.toRows)
private def box30328_29_gram68_left : Option (Grid 12) := box30328_29_gram68_leftRows.map Grid.ofRows
private theorem box30328_29_gram68_left_eq : splitChild? row30328Orientation.signs box30328_29_gram68_run0 0 0 0 7 (91202914284630) false = box30328_29_gram68_left := by decide +kernel

private def box30328_29_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram68_run0 0 0 0 7 (91202914284630) true).map Grid.toRows)
private def box30328_29_gram68_right : Option (Grid 12) := box30328_29_gram68_rightRows.map Grid.ofRows
private theorem box30328_29_gram68_right_eq : splitChild? row30328Orientation.signs box30328_29_gram68_run0 0 0 0 7 (91202914284630) true = box30328_29_gram68_right := by decide +kernel

private def box30328_29_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram68_left.bind (run row30328Orientation.signs 32 0x634164a963b843a2438286728732a632a43242714231748071303120321063b882b674838073a253805343a243828672a37261728052873282b68653a2538253a37263724231403165b0823053203120721032106072b071317071207210))).map Grid.toRows)
private def box30328_29_gram69_run0 : Option (Grid 12) := box30328_29_gram69_run0Rows.map Grid.ofRows
private theorem box30328_29_gram69_run0_eq : (box30328_29_gram68_left.bind (run row30328Orientation.signs 32 0x634164a963b843a2438286728732a632a43242714231748071303120321063b882b674838073a253805343a243828672a37261728052873282b68653a2538253a37263724231403165b0823053203120721032106072b071317071207210)) = box30328_29_gram69_run0 := by decide +kernel

private def box30328_29_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram69_run0.bind (run row30328Orientation.signs 15 0x634164a963b843a2438286728732a632a432427142317480713031203210))).map Grid.toRows)
private def box30328_29_gram69_run32 : Option (Grid 12) := box30328_29_gram69_run32Rows.map Grid.ofRows
private theorem box30328_29_gram69_run32_eq : (box30328_29_gram69_run0.bind (run row30328Orientation.signs 15 0x634164a963b843a2438286728732a632a432427142317480713031203210)) = box30328_29_gram69_run32 := by decide +kernel

private theorem box30328_29_gram69_run : box30328_29_gram68_left.bind (run row30328Orientation.signs 47 0x634164a963b843a2438286728732a632a43242714231748071303120321063b882b674838073a253805343a243828672a37261728052873282b68653a2538253a37263724231403165b0823053203120721032106072b071317071207210) = box30328_29_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x634164a963b843a2438286728732a632a43242714231748071303120321063b882b674838073a253805343a243828672a37261728052873282b68653a2538253a37263724231403165b0823053203120721032106072b071317071207210 box30328_29_gram69_run0_eq (box30328_29_gram69_run32_eq)

def box30328_29_gram69 : Tree 12 := .close 47 0x634164a963b843a2438286728732a632a43242714231748071303120321063b882b674838073a253805343a243828672a37261728052873282b68653a2538253a37263724231403165b0823053203120721032106072b071317071207210
private theorem box30328_29_gram69_checked : box30328_29_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram69_run (by decide +kernel)

private def box30328_29_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram68_right.bind (run row30328Orientation.signs 32 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a3726372873265324271423140315320312074107210321063b843b882b68653a25382538053a3726372403165b08230713053203120b4107210321086bab0738073a853a37260724031b370317072307120))).map Grid.toRows)
private def box30328_29_gram70_run0 : Option (Grid 12) := box30328_29_gram70_run0Rows.map Grid.ofRows
private theorem box30328_29_gram70_run0_eq : (box30328_29_gram68_right.bind (run row30328Orientation.signs 32 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a3726372873265324271423140315320312074107210321063b843b882b68653a25382538053a3726372403165b08230713053203120b4107210321086bab0738073a853a37260724031b370317072307120)) = box30328_29_gram70_run0 := by decide +kernel

private def box30328_29_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram70_run0.bind (run row30328Orientation.signs 32 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a37263728732653242714231403153203120))).map Grid.toRows)
private def box30328_29_gram70_run32 : Option (Grid 12) := box30328_29_gram70_run32Rows.map Grid.ofRows
private theorem box30328_29_gram70_run32_eq : (box30328_29_gram70_run0.bind (run row30328Orientation.signs 32 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a37263728732653242714231403153203120)) = box30328_29_gram70_run32 := by decide +kernel

private def box30328_29_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram70_run32.bind (run row30328Orientation.signs 7 0x43a2a37243626432427174614361))).map Grid.toRows)
private def box30328_29_gram70_run64 : Option (Grid 12) := box30328_29_gram70_run64Rows.map Grid.ofRows
private theorem box30328_29_gram70_run64_eq : (box30328_29_gram70_run32.bind (run row30328Orientation.signs 7 0x43a2a37243626432427174614361)) = box30328_29_gram70_run64 := by decide +kernel

private theorem box30328_29_gram70_run : box30328_29_gram68_right.bind (run row30328Orientation.signs 71 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a3726372873265324271423140315320312074107210321063b843b882b68653a25382538053a3726372403165b08230713053203120b4107210321086bab0738073a853a37260724031b370317072307120) = box30328_29_gram70_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a3726372873265324271423140315320312074107210321063b843b882b68653a25382538053a3726372403165b08230713053203120b4107210321086bab0738073a853a37260724031b370317072307120 box30328_29_gram70_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a37263728732653242714231403153203120 box30328_29_gram70_run32_eq (box30328_29_gram70_run64_eq))

def box30328_29_gram70 : Tree 12 := .close 71 0x43a2a37243626432427174614361423164a963b8865343a2748243826172a6326532a432743242714231748063b88276748380738653a25343a24382a3726372873265324271423140315320312074107210321063b843b882b68653a25382538053a3726372403165b08230713053203120b4107210321086bab0738073a853a37260724031b370317072307120
private theorem box30328_29_gram70_checked : box30328_29_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram70_run (by decide +kernel)

def box30328_29_gram68 : Tree 12 := .split 5 0x8073875353b742512150 0 7 (91202914284630) box30328_29_gram69 box30328_29_gram70
private theorem box30328_29_gram68_checked : box30328_29_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram66_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram68_run box30328_29_gram68_left_eq box30328_29_gram68_right_eq box30328_29_gram69_checked box30328_29_gram70_checked

def box30328_29_gram66 : Tree 12 := .split 49 0x43b8b370b073b3a0a372321031b7b073b3a03120321031b7b073a372b3a0321031b7b073a372b3a03120321031b7b073a372a072b3a031207210321031b7b073a372a072b3a03270712031207210a372a072b071327071207210a8b572b571a5ba75 0 5 (102453057852047) box30328_29_gram67 box30328_29_gram68
private theorem box30328_29_gram66_checked : box30328_29_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram65_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram66_run box30328_29_gram66_left_eq box30328_29_gram66_right_eq box30328_29_gram67_checked box30328_29_gram68_checked

private def box30328_29_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram65_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_29_gram71_run0 : Option (Grid 12) := box30328_29_gram71_run0Rows.map Grid.ofRows
private theorem box30328_29_gram71_run0_eq : (box30328_29_gram65_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_29_gram71_run0 := by decide +kernel

private theorem box30328_29_gram71_run : box30328_29_gram65_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_29_gram71_run0 :=
  box30328_29_gram71_run0_eq

def box30328_29_gram71 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_29_gram71_checked : box30328_29_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram71_run (by decide +kernel)

def box30328_29_gram65 : Tree 12 := .split 25 0xb052a120b210a072b071a051b073b3a0a370a1207120721071a5b073a072a051a1207210b3a7a372a0723270723071207210 5 7 (-199344004237883) box30328_29_gram66 box30328_29_gram71
private theorem box30328_29_gram65_checked : box30328_29_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram65_run box30328_29_gram65_left_eq box30328_29_gram65_right_eq box30328_29_gram66_checked box30328_29_gram71_checked

def box30328_29_gram61 : Tree 12 := .split 3 0xb052a0512150 0 7 (85577842500922) box30328_29_gram62 box30328_29_gram65
theorem box30328_29_gram61_checked : box30328_29_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram61_run box30328_29_gram61_left_eq box30328_29_gram61_right_eq box30328_29_gram62_checked box30328_29_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
