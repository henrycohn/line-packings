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
private def box30328_28_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram54_right.bind (run row30328Orientation.signs 5 0x7210b0a54251a0512150))).map Grid.toRows)
private def box30328_28_gram64_run0 : Option (Grid 12) := box30328_28_gram64_run0Rows.map Grid.ofRows
private theorem box30328_28_gram64_run0_eq : (box30328_28_gram54_right.bind (run row30328Orientation.signs 5 0x7210b0a54251a0512150)) = box30328_28_gram64_run0 := by decide +kernel

private theorem box30328_28_gram64_run : box30328_28_gram54_right.bind (run row30328Orientation.signs 5 0x7210b0a54251a0512150) = box30328_28_gram64_run0 :=
  box30328_28_gram64_run0_eq

private def box30328_28_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram64_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram64_left : Option (Grid 12) := box30328_28_gram64_leftRows.map Grid.ofRows
private theorem box30328_28_gram64_left_eq : splitChild? row30328Orientation.signs box30328_28_gram64_run0 0 0 0 7 (85142843986937) false = box30328_28_gram64_left := by decide +kernel

private def box30328_28_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram64_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram64_right : Option (Grid 12) := box30328_28_gram64_rightRows.map Grid.ofRows
private theorem box30328_28_gram64_right_eq : splitChild? row30328Orientation.signs box30328_28_gram64_run0 0 0 0 7 (85142843986937) true = box30328_28_gram64_right := by decide +kernel

private def box30328_28_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram64_left.bind (run row30328Orientation.signs 32 0x825382b6865363b8865386baa853a37263725320321065b0b370317053b731b7a8b5b3a0ba70b250a372a0726072b071a05171203120721072b571a5a172b052b271327071207210))).map Grid.toRows)
private def box30328_28_gram65_run0 : Option (Grid 12) := box30328_28_gram65_run0Rows.map Grid.ofRows
private theorem box30328_28_gram65_run0_eq : (box30328_28_gram64_left.bind (run row30328Orientation.signs 32 0x825382b6865363b8865386baa853a37263725320321065b0b370317053b731b7a8b5b3a0ba70b250a372a0726072b071a05171203120721072b571a5a172b052b271327071207210)) = box30328_28_gram65_run0 := by decide +kernel

private def box30328_28_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram65_run0.bind (run row30328Orientation.signs 4 0x825382b6865363b8))).map Grid.toRows)
private def box30328_28_gram65_run32 : Option (Grid 12) := box30328_28_gram65_run32Rows.map Grid.ofRows
private theorem box30328_28_gram65_run32_eq : (box30328_28_gram65_run0.bind (run row30328Orientation.signs 4 0x825382b6865363b8)) = box30328_28_gram65_run32 := by decide +kernel

private theorem box30328_28_gram65_run : box30328_28_gram64_left.bind (run row30328Orientation.signs 36 0x825382b6865363b8865386baa853a37263725320321065b0b370317053b731b7a8b5b3a0ba70b250a372a0726072b071a05171203120721072b571a5a172b052b271327071207210) = box30328_28_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x825382b6865363b8865386baa853a37263725320321065b0b370317053b731b7a8b5b3a0ba70b250a372a0726072b071a05171203120721072b571a5a172b052b271327071207210 box30328_28_gram65_run0_eq (box30328_28_gram65_run32_eq)

private def box30328_28_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram65_run32 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram65_left : Option (Grid 12) := box30328_28_gram65_leftRows.map Grid.ofRows
private theorem box30328_28_gram65_left_eq : splitChild? row30328Orientation.signs box30328_28_gram65_run32 0 0 5 7 (-199090701332286) false = box30328_28_gram65_left := by decide +kernel

private def box30328_28_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram65_run32 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram65_right : Option (Grid 12) := box30328_28_gram65_rightRows.map Grid.ofRows
private theorem box30328_28_gram65_right_eq : splitChild? row30328Orientation.signs box30328_28_gram65_run32 0 0 5 7 (-199090701332286) true = box30328_28_gram65_right := by decide +kernel

private def box30328_28_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram65_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a432438286724271423143b882767483a25382538672a3728732a6b0b410321043b882b68253867263726172a07260728732b07131707120721053b782b672b571a5ba7586728732))).map Grid.toRows)
private def box30328_28_gram66_run0 : Option (Grid 12) := box30328_28_gram66_run0Rows.map Grid.ofRows
private theorem box30328_28_gram66_run0_eq : (box30328_28_gram65_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a432438286724271423143b882767483a25382538672a3728732a6b0b410321043b882b68253867263726172a07260728732b07131707120721053b782b672b571a5ba7586728732)) = box30328_28_gram66_run0 := by decide +kernel

private def box30328_28_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram66_run0.bind (run row30328Orientation.signs 10 0x42a342634361643164a963b8a432438286724271))).map Grid.toRows)
private def box30328_28_gram66_run32 : Option (Grid 12) := box30328_28_gram66_run32Rows.map Grid.ofRows
private theorem box30328_28_gram66_run32_eq : (box30328_28_gram66_run0.bind (run row30328Orientation.signs 10 0x42a342634361643164a963b8a432438286724271)) = box30328_28_gram66_run32 := by decide +kernel

private theorem box30328_28_gram66_run : box30328_28_gram65_left.bind (run row30328Orientation.signs 42 0x42a342634361643164a963b8a432438286724271423143b882767483a25382538672a3728732a6b0b410321043b882b68253867263726172a07260728732b07131707120721053b782b672b571a5ba7586728732) = box30328_28_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x42a342634361643164a963b8a432438286724271423143b882767483a25382538672a3728732a6b0b410321043b882b68253867263726172a07260728732b07131707120721053b782b672b571a5ba7586728732 box30328_28_gram66_run0_eq (box30328_28_gram66_run32_eq)

def box30328_28_gram66 : Tree 12 := .close 42 0x42a342634361643164a963b8a432438286724271423143b882767483a25382538672a3728732a6b0b410321043b882b68253867263726172a07260728732b07131707120721053b782b672b571a5ba7586728732
private theorem box30328_28_gram66_checked : box30328_28_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram66_run (by decide +kernel)

private def box30328_28_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram65_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_28_gram67_run0 : Option (Grid 12) := box30328_28_gram67_run0Rows.map Grid.ofRows
private theorem box30328_28_gram67_run0_eq : (box30328_28_gram65_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_28_gram67_run0 := by decide +kernel

private theorem box30328_28_gram67_run : box30328_28_gram65_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_28_gram67_run0 :=
  box30328_28_gram67_run0_eq

def box30328_28_gram67 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_28_gram67_checked : box30328_28_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram67_run (by decide +kernel)

def box30328_28_gram65 : Tree 12 := .split 36 0x825382b6865363b8865386baa853a37263725320321065b0b370317053b731b7a8b5b3a0ba70b250a372a0726072b071a05171203120721072b571a5a172b052b271327071207210 5 7 (-199090701332286) box30328_28_gram66 box30328_28_gram67
private theorem box30328_28_gram65_checked : box30328_28_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram64_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram65_run box30328_28_gram65_left_eq box30328_28_gram65_right_eq box30328_28_gram66_checked box30328_28_gram67_checked

private def box30328_28_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram64_right.bind (run row30328Orientation.signs 29 0xa120a07272b5b052b210b073a051b3a0a370a120a072721071a5b073a051b3a0a370a1203120a072b052b271721071a5a051a1207120a0727230))).map Grid.toRows)
private def box30328_28_gram68_run0 : Option (Grid 12) := box30328_28_gram68_run0Rows.map Grid.ofRows
private theorem box30328_28_gram68_run0_eq : (box30328_28_gram64_right.bind (run row30328Orientation.signs 29 0xa120a07272b5b052b210b073a051b3a0a370a120a072721071a5b073a051b3a0a370a1203120a072b052b271721071a5a051a1207120a0727230)) = box30328_28_gram68_run0 := by decide +kernel

private theorem box30328_28_gram68_run : box30328_28_gram64_right.bind (run row30328Orientation.signs 29 0xa120a07272b5b052b210b073a051b3a0a370a120a072721071a5b073a051b3a0a370a1203120a072b052b271721071a5a051a1207120a0727230) = box30328_28_gram68_run0 :=
  box30328_28_gram68_run0_eq

private def box30328_28_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram68_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram68_left : Option (Grid 12) := box30328_28_gram68_leftRows.map Grid.ofRows
private theorem box30328_28_gram68_left_eq : splitChild? row30328Orientation.signs box30328_28_gram68_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram68_left := by decide +kernel

private def box30328_28_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram68_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram68_right : Option (Grid 12) := box30328_28_gram68_rightRows.map Grid.ofRows
private theorem box30328_28_gram68_right_eq : splitChild? row30328Orientation.signs box30328_28_gram68_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram68_right := by decide +kernel

private def box30328_28_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram68_left.bind (run row30328Orientation.signs 32 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0b250321031b7b073a372b3a0321031b7a372b3a0321031b7b073a372b3a0321031b7a372b3a0321031b7b073b3a0a370a072b07171207210a8b572b571a5ba75))).map Grid.toRows)
private def box30328_28_gram69_run0 : Option (Grid 12) := box30328_28_gram69_run0Rows.map Grid.ofRows
private theorem box30328_28_gram69_run0_eq : (box30328_28_gram68_left.bind (run row30328Orientation.signs 32 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0b250321031b7b073a372b3a0321031b7a372b3a0321031b7b073a372b3a0321031b7a372b3a0321031b7b073b3a0a370a072b07171207210a8b572b571a5ba75)) = box30328_28_gram69_run0 := by decide +kernel

private def box30328_28_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram69_run0.bind (run row30328Orientation.signs 18 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0))).map Grid.toRows)
private def box30328_28_gram69_run32 : Option (Grid 12) := box30328_28_gram69_run32Rows.map Grid.ofRows
private theorem box30328_28_gram69_run32_eq : (box30328_28_gram69_run0.bind (run row30328Orientation.signs 18 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0)) = box30328_28_gram69_run32 := by decide +kernel

private theorem box30328_28_gram69_run : box30328_28_gram68_left.bind (run row30328Orientation.signs 50 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0b250321031b7b073a372b3a0321031b7a372b3a0321031b7b073a372b3a0321031b7a372b3a0321031b7b073b3a0a370a072b07171207210a8b572b571a5ba75) = box30328_28_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0b250321031b7b073a372b3a0321031b7a372b3a0321031b7b073a372b3a0321031b7a372b3a0321031b7b073b3a0a370a072b07171207210a8b572b571a5ba75 box30328_28_gram69_run0_eq (box30328_28_gram69_run32_eq)

private def box30328_28_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram69_run32 0 0 0 5 (113325084851051) false).map Grid.toRows)
private def box30328_28_gram69_left : Option (Grid 12) := box30328_28_gram69_leftRows.map Grid.ofRows
private theorem box30328_28_gram69_left_eq : splitChild? row30328Orientation.signs box30328_28_gram69_run32 0 0 0 5 (113325084851051) false = box30328_28_gram69_left := by decide +kernel

private def box30328_28_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram69_run32 0 0 0 5 (113325084851051) true).map Grid.toRows)
private def box30328_28_gram69_right : Option (Grid 12) := box30328_28_gram69_rightRows.map Grid.ofRows
private theorem box30328_28_gram69_right_eq : splitChild? row30328Orientation.signs box30328_28_gram69_run32 0 0 0 5 (113325084851051) true = box30328_28_gram69_right := by decide +kernel

private def box30328_28_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram69_left.bind (run row30328Orientation.signs 12 0x321053b731b780738753b3707120312053b7b073b0522150))).map Grid.toRows)
private def box30328_28_gram70_run0 : Option (Grid 12) := box30328_28_gram70_run0Rows.map Grid.ofRows
private theorem box30328_28_gram70_run0_eq : (box30328_28_gram69_left.bind (run row30328Orientation.signs 12 0x321053b731b780738753b3707120312053b7b073b0522150)) = box30328_28_gram70_run0 := by decide +kernel

private theorem box30328_28_gram70_run : box30328_28_gram69_left.bind (run row30328Orientation.signs 12 0x321053b731b780738753b3707120312053b7b073b0522150) = box30328_28_gram70_run0 :=
  box30328_28_gram70_run0_eq

private def box30328_28_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram70_run0 0 0 0 7 (90779292159760) false).map Grid.toRows)
private def box30328_28_gram70_left : Option (Grid 12) := box30328_28_gram70_leftRows.map Grid.ofRows
private theorem box30328_28_gram70_left_eq : splitChild? row30328Orientation.signs box30328_28_gram70_run0 0 0 0 7 (90779292159760) false = box30328_28_gram70_left := by decide +kernel

private def box30328_28_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram70_run0 0 0 0 7 (90779292159760) true).map Grid.toRows)
private def box30328_28_gram70_right : Option (Grid 12) := box30328_28_gram70_rightRows.map Grid.ofRows
private theorem box30328_28_gram70_right_eq : splitChild? row30328Orientation.signs box30328_28_gram70_run0 0 0 0 7 (90779292159760) true = box30328_28_gram70_right := by decide +kernel

private def box30328_28_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram70_left.bind (run row30328Orientation.signs 32 0x634164a943a2a632a4324271748063b87483a253805343828672a37261728052873280324231403143b882b686538253637265b082305320b41032106072b0714031317071207210))).map Grid.toRows)
private def box30328_28_gram71_run0 : Option (Grid 12) := box30328_28_gram71_run0Rows.map Grid.ofRows
private theorem box30328_28_gram71_run0_eq : (box30328_28_gram70_left.bind (run row30328Orientation.signs 32 0x634164a943a2a632a4324271748063b87483a253805343828672a37261728052873280324231403143b882b686538253637265b082305320b41032106072b0714031317071207210)) = box30328_28_gram71_run0 := by decide +kernel

private def box30328_28_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram71_run0.bind (run row30328Orientation.signs 4 0x634164a943a2a632))).map Grid.toRows)
private def box30328_28_gram71_run32 : Option (Grid 12) := box30328_28_gram71_run32Rows.map Grid.ofRows
private theorem box30328_28_gram71_run32_eq : (box30328_28_gram71_run0.bind (run row30328Orientation.signs 4 0x634164a943a2a632)) = box30328_28_gram71_run32 := by decide +kernel

private theorem box30328_28_gram71_run : box30328_28_gram70_left.bind (run row30328Orientation.signs 36 0x634164a943a2a632a4324271748063b87483a253805343828672a37261728052873280324231403143b882b686538253637265b082305320b41032106072b0714031317071207210) = box30328_28_gram71_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x634164a943a2a632a4324271748063b87483a253805343828672a37261728052873280324231403143b882b686538253637265b082305320b41032106072b0714031317071207210 box30328_28_gram71_run0_eq (box30328_28_gram71_run32_eq)

def box30328_28_gram71 : Tree 12 := .close 36 0x634164a943a2a632a4324271748063b87483a253805343828672a37261728052873280324231403143b882b686538253637265b082305320b41032106072b0714031317071207210
private theorem box30328_28_gram71_checked : box30328_28_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram70_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram71_run (by decide +kernel)

private def box30328_28_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram70_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b882767483a8538653873265324231321063b843b882b68653a2538253a3726372617265b08230713053203120321086bab073a853a6726572a3726072317072307210))).map Grid.toRows)
private def box30328_28_gram72_run0 : Option (Grid 12) := box30328_28_gram72_run0Rows.map Grid.ofRows
private theorem box30328_28_gram72_run0_eq : (box30328_28_gram70_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b882767483a8538653873265324231321063b843b882b68653a2538253a3726372617265b08230713053203120321086bab073a853a6726572a3726072317072307210)) = box30328_28_gram72_run0 := by decide +kernel

private def box30328_28_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram72_run0.bind (run row30328Orientation.signs 23 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b88276))).map Grid.toRows)
private def box30328_28_gram72_run32 : Option (Grid 12) := box30328_28_gram72_run32Rows.map Grid.ofRows
private theorem box30328_28_gram72_run32_eq : (box30328_28_gram72_run0.bind (run row30328Orientation.signs 23 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b88276)) = box30328_28_gram72_run32 := by decide +kernel

private theorem box30328_28_gram72_run : box30328_28_gram70_right.bind (run row30328Orientation.signs 55 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b882767483a8538653873265324231321063b843b882b68653a2538253a3726372617265b08230713053203120321086bab073a853a6726572a3726072317072307210) = box30328_28_gram72_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b882767483a8538653873265324231321063b843b882b68653a2538253a3726372617265b08230713053203120321086bab073a853a6726572a3726072317072307210 box30328_28_gram72_run0_eq (box30328_28_gram72_run32_eq)

def box30328_28_gram72 : Tree 12 := .close 55 0x42a34263a25343a25382a37264324361423164a963b8827643a2a48243828672a8328732a632a432427163b882767483a8538653873265324231321063b843b882b68653a2538253a3726372617265b08230713053203120321086bab073a853a6726572a3726072317072307210
private theorem box30328_28_gram72_checked : box30328_28_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram70_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram72_run (by decide +kernel)

def box30328_28_gram70 : Tree 12 := .split 12 0x321053b731b780738753b3707120312053b7b073b0522150 0 7 (90779292159760) box30328_28_gram71 box30328_28_gram72
private theorem box30328_28_gram70_checked : box30328_28_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram69_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram70_run box30328_28_gram70_left_eq box30328_28_gram70_right_eq box30328_28_gram71_checked box30328_28_gram72_checked

private def box30328_28_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram69_right.bind (run row30328Orientation.signs 6 0x8073875353b731b731202150))).map Grid.toRows)
private def box30328_28_gram73_run0 : Option (Grid 12) := box30328_28_gram73_run0Rows.map Grid.ofRows
private theorem box30328_28_gram73_run0_eq : (box30328_28_gram69_right.bind (run row30328Orientation.signs 6 0x8073875353b731b731202150)) = box30328_28_gram73_run0 := by decide +kernel

private theorem box30328_28_gram73_run : box30328_28_gram69_right.bind (run row30328Orientation.signs 6 0x8073875353b731b731202150) = box30328_28_gram73_run0 :=
  box30328_28_gram73_run0_eq

private def box30328_28_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram73_run0 0 0 0 7 (90779292159760) false).map Grid.toRows)
private def box30328_28_gram73_left : Option (Grid 12) := box30328_28_gram73_leftRows.map Grid.ofRows
private theorem box30328_28_gram73_left_eq : splitChild? row30328Orientation.signs box30328_28_gram73_run0 0 0 0 7 (90779292159760) false = box30328_28_gram73_left := by decide +kernel

private def box30328_28_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram73_run0 0 0 0 7 (90779292159760) true).map Grid.toRows)
private def box30328_28_gram73_right : Option (Grid 12) := box30328_28_gram73_rightRows.map Grid.ofRows
private theorem box30328_28_gram73_right_eq : splitChild? row30328Orientation.signs box30328_28_gram73_run0 0 0 0 7 (90779292159760) true = box30328_28_gram73_right := by decide +kernel

private def box30328_28_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram73_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b674838073a2538672a3728732b41082b6a8538653a2538253a372403186ba43b853b7a853a253a372637265b0b3708230321053b761726072b071b370317071207210))).map Grid.toRows)
private def box30328_28_gram74_run0 : Option (Grid 12) := box30328_28_gram74_run0Rows.map Grid.ofRows
private theorem box30328_28_gram74_run0_eq : (box30328_28_gram73_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b674838073a2538672a3728732b41082b6a8538653a2538253a372403186ba43b853b7a853a253a372637265b0b3708230321053b761726072b071b370317071207210)) = box30328_28_gram74_run0 := by decide +kernel

private def box30328_28_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram74_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b67483))).map Grid.toRows)
private def box30328_28_gram74_run32 : Option (Grid 12) := box30328_28_gram74_run32Rows.map Grid.ofRows
private theorem box30328_28_gram74_run32_eq : (box30328_28_gram74_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b67483)) = box30328_28_gram74_run32 := by decide +kernel

private def box30328_28_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram74_run32.bind (run row30328Orientation.signs 7 0x21a5a28442a34263a853a25343a2))).map Grid.toRows)
private def box30328_28_gram74_run64 : Option (Grid 12) := box30328_28_gram74_run64Rows.map Grid.ofRows
private theorem box30328_28_gram74_run64_eq : (box30328_28_gram74_run32.bind (run row30328Orientation.signs 7 0x21a5a28442a34263a853a25343a2)) = box30328_28_gram74_run64 := by decide +kernel

private theorem box30328_28_gram74_run : box30328_28_gram73_left.bind (run row30328Orientation.signs 71 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b674838073a2538672a3728732b41082b6a8538653a2538253a372403186ba43b853b7a853a253a372637265b0b3708230321053b761726072b071b370317071207210) = box30328_28_gram74_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b674838073a2538672a3728732b41082b6a8538653a2538253a372403186ba43b853b7a853a253a372637265b0b3708230321053b761726072b071b370317071207210 box30328_28_gram74_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b67483 box30328_28_gram74_run32_eq (box30328_28_gram74_run64_eq))

def box30328_28_gram74 : Tree 12 := .close 71 0x21a5a28442a34263a853a25343a25382a372a8328532a43264324271436164314231748064a963b882767483a253a4825382438286728052a8328732a632a43242714231403163b843b882b674838073a2538672a3728732b41082b6a8538653a2538253a372403186ba43b853b7a853a253a372637265b0b3708230321053b761726072b071b370317071207210
private theorem box30328_28_gram74_checked : box30328_28_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram74_run (by decide +kernel)

private def box30328_28_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram73_right.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483a2538672a372873282b68653a253b41063b865b086baa85382536572a37263726072403182307130321043b853b772b58073b3703170b2507120b073b3707230))).map Grid.toRows)
private def box30328_28_gram75_run0 : Option (Grid 12) := box30328_28_gram75_run0Rows.map Grid.ofRows
private theorem box30328_28_gram75_run0_eq : (box30328_28_gram73_right.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483a2538672a372873282b68653a253b41063b865b086baa85382536572a37263726072403182307130321043b853b772b58073b3703170b2507120b073b3707230)) = box30328_28_gram75_run0 := by decide +kernel

private def box30328_28_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram75_run0.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483))).map Grid.toRows)
private def box30328_28_gram75_run32 : Option (Grid 12) := box30328_28_gram75_run32Rows.map Grid.ofRows
private theorem box30328_28_gram75_run32_eq : (box30328_28_gram75_run0.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483)) = box30328_28_gram75_run32 := by decide +kernel

private def box30328_28_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram75_run32.bind (run row30328Orientation.signs 12 0xa432436164a963b84263a25343a2538243828672a3726372))).map Grid.toRows)
private def box30328_28_gram75_run64 : Option (Grid 12) := box30328_28_gram75_run64Rows.map Grid.ofRows
private theorem box30328_28_gram75_run64_eq : (box30328_28_gram75_run32.bind (run row30328Orientation.signs 12 0xa432436164a963b84263a25343a2538243828672a3726372)) = box30328_28_gram75_run64 := by decide +kernel

private theorem box30328_28_gram75_run : box30328_28_gram73_right.bind (run row30328Orientation.signs 76 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483a2538672a372873282b68653a253b41063b865b086baa85382536572a37263726072403182307130321043b853b772b58073b3703170b2507120b073b3707230) = box30328_28_gram75_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483a2538672a372873282b68653a253b41063b865b086baa85382536572a37263726072403182307130321043b853b772b58073b3703170b2507120b073b3707230 box30328_28_gram75_run0_eq (run_from_eq row30328Orientation.signs 32 12 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483 box30328_28_gram75_run32_eq (box30328_28_gram75_run64_eq))

def box30328_28_gram75 : Tree 12 := .close 76 0xa432436164a963b84263a25343a2538243828672a372637261728732a632a432643242714231748064a963b88276876574837263a253a4825382438286728052a8328732a6326532a43242714231403163b843b882767483a2538672a372873282b68653a253b41063b865b086baa85382536572a37263726072403182307130321043b853b772b58073b3703170b2507120b073b3707230
private theorem box30328_28_gram75_checked : box30328_28_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram75_run (by decide +kernel)

def box30328_28_gram73 : Tree 12 := .split 6 0x8073875353b731b731202150 0 7 (90779292159760) box30328_28_gram74 box30328_28_gram75
private theorem box30328_28_gram73_checked : box30328_28_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram73_run box30328_28_gram73_left_eq box30328_28_gram73_right_eq box30328_28_gram74_checked box30328_28_gram75_checked

def box30328_28_gram69 : Tree 12 := .split 50 0xb3a0b073a372a072321031b772b5b3a0b250b073a372a072b3a0321031b772b5a372b3a0b250321031b7b073a372b3a0321031b7a372b3a0321031b7b073a372b3a0321031b7a372b3a0321031b7b073b3a0a370a072b07171207210a8b572b571a5ba75 0 5 (113325084851051) box30328_28_gram70 box30328_28_gram73
private theorem box30328_28_gram69_checked : box30328_28_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram68_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram69_run box30328_28_gram69_left_eq box30328_28_gram69_right_eq box30328_28_gram70_checked box30328_28_gram73_checked

private def box30328_28_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram68_right.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a37263724231403182305320b410321086ba43b853b78073a8538753a372a6b065b0b37031705320321053b731b76172607274b1b071b3a0a37071207210a0b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_28_gram76_run0 : Option (Grid 12) := box30328_28_gram76_run0Rows.map Grid.ofRows
private theorem box30328_28_gram76_run0_eq : (box30328_28_gram68_right.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a37263724231403182305320b410321086ba43b853b78073a8538753a372a6b065b0b37031705320321053b731b76172607274b1b071b3a0a37071207210a0b7a8b572b571a5ba75)) = box30328_28_gram76_run0 := by decide +kernel

private def box30328_28_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram76_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a372637242314031))).map Grid.toRows)
private def box30328_28_gram76_run32 : Option (Grid 12) := box30328_28_gram76_run32Rows.map Grid.ofRows
private theorem box30328_28_gram76_run32_eq : (box30328_28_gram76_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a372637242314031)) = box30328_28_gram76_run32 := by decide +kernel

private def box30328_28_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram76_run32.bind (run row30328Orientation.signs 9 0x21a5a28442a34263a853a25343a2a4825382))).map Grid.toRows)
private def box30328_28_gram76_run64 : Option (Grid 12) := box30328_28_gram76_run64Rows.map Grid.ofRows
private theorem box30328_28_gram76_run64_eq : (box30328_28_gram76_run32.bind (run row30328Orientation.signs 9 0x21a5a28442a34263a853a25343a2a4825382)) = box30328_28_gram76_run64 := by decide +kernel

private theorem box30328_28_gram76_run : box30328_28_gram68_right.bind (run row30328Orientation.signs 73 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a37263724231403182305320b410321086ba43b853b78073a8538753a372a6b065b0b37031705320321053b731b76172607274b1b071b3a0a37071207210a0b7a8b572b571a5ba75) = box30328_28_gram76_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a37263724231403182305320b410321086ba43b853b78073a8538753a372a6b065b0b37031705320321053b731b76172607274b1b071b3a0a37071207210a0b7a8b572b571a5ba75 box30328_28_gram76_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a372637242314031 box30328_28_gram76_run32_eq (box30328_28_gram76_run64_eq))

def box30328_28_gram76 : Tree 12 := .close 73 0x21a5a28442a34263a853a25343a2a48253824382a83264714271748064a963b8827687657483a25380538672a37280528732a6326532a43280324271741063b843b882b68653a2538253a37263724231403182305320b410321086ba43b853b78073a8538753a372a6b065b0b37031705320321053b731b76172607274b1b071b3a0a37071207210a0b7a8b572b571a5ba75
private theorem box30328_28_gram76_checked : box30328_28_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram76_run (by decide +kernel)

def box30328_28_gram68 : Tree 12 := .split 29 0xa120a07272b5b052b210b073a051b3a0a370a120a072721071a5b073a051b3a0a370a1203120a072b052b271721071a5a051a1207120a0727230 5 7 (-199090701332286) box30328_28_gram69 box30328_28_gram76
private theorem box30328_28_gram68_checked : box30328_28_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram64_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram68_run box30328_28_gram68_left_eq box30328_28_gram68_right_eq box30328_28_gram69_checked box30328_28_gram76_checked

def box30328_28_gram64 : Tree 12 := .split 5 0x7210b0a54251a0512150 0 7 (85142843986937) box30328_28_gram65 box30328_28_gram68
theorem box30328_28_gram64_checked : box30328_28_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram54_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram64_run box30328_28_gram64_left_eq box30328_28_gram64_right_eq box30328_28_gram65_checked box30328_28_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
