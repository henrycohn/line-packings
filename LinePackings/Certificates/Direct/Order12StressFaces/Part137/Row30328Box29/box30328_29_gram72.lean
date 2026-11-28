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
private def box30328_29_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram60_right.bind (run row30328Orientation.signs 4 0xb0a54251a0512150))).map Grid.toRows)
private def box30328_29_gram72_run0 : Option (Grid 12) := box30328_29_gram72_run0Rows.map Grid.ofRows
private theorem box30328_29_gram72_run0_eq : (box30328_29_gram60_right.bind (run row30328Orientation.signs 4 0xb0a54251a0512150)) = box30328_29_gram72_run0 := by decide +kernel

private theorem box30328_29_gram72_run : box30328_29_gram60_right.bind (run row30328Orientation.signs 4 0xb0a54251a0512150) = box30328_29_gram72_run0 :=
  box30328_29_gram72_run0_eq

private def box30328_29_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram72_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram72_left : Option (Grid 12) := box30328_29_gram72_leftRows.map Grid.ofRows
private theorem box30328_29_gram72_left_eq : splitChild? row30328Orientation.signs box30328_29_gram72_run0 0 0 0 7 (85577842500922) false = box30328_29_gram72_left := by decide +kernel

private def box30328_29_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram72_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram72_right : Option (Grid 12) := box30328_29_gram72_rightRows.map Grid.ofRows
private theorem box30328_29_gram72_right_eq : splitChild? row30328Orientation.signs box30328_29_gram72_run0 0 0 0 7 (85577842500922) true = box30328_29_gram72_right := by decide +kernel

private def box30328_29_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram72_left.bind (run row30328Orientation.signs 20 0xb37031b7b3a0ba70a372a072b071a051327071203120721072b571a5a172b052b271327071207210))).map Grid.toRows)
private def box30328_29_gram73_run0 : Option (Grid 12) := box30328_29_gram73_run0Rows.map Grid.ofRows
private theorem box30328_29_gram73_run0_eq : (box30328_29_gram72_left.bind (run row30328Orientation.signs 20 0xb37031b7b3a0ba70a372a072b071a051327071203120721072b571a5a172b052b271327071207210)) = box30328_29_gram73_run0 := by decide +kernel

private theorem box30328_29_gram73_run : box30328_29_gram72_left.bind (run row30328Orientation.signs 20 0xb37031b7b3a0ba70a372a072b071a051327071203120721072b571a5a172b052b271327071207210) = box30328_29_gram73_run0 :=
  box30328_29_gram73_run0_eq

private def box30328_29_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram73_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram73_left : Option (Grid 12) := box30328_29_gram73_leftRows.map Grid.ofRows
private theorem box30328_29_gram73_left_eq : splitChild? row30328Orientation.signs box30328_29_gram73_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram73_left := by decide +kernel

private def box30328_29_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram73_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram73_right : Option (Grid 12) := box30328_29_gram73_rightRows.map Grid.ofRows
private theorem box30328_29_gram73_right_eq : splitChild? row30328Orientation.signs box30328_29_gram73_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram73_right := by decide +kernel

private def box30328_29_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram73_left.bind (run row30328Orientation.signs 29 0x82b674838672873243b882b686728732b410825382b68653a3726372403165b0b250321043b8607274b1b07131707120721053b772b571a5ba75))).map Grid.toRows)
private def box30328_29_gram74_run0 : Option (Grid 12) := box30328_29_gram74_run0Rows.map Grid.ofRows
private theorem box30328_29_gram74_run0_eq : (box30328_29_gram73_left.bind (run row30328Orientation.signs 29 0x82b674838672873243b882b686728732b410825382b68653a3726372403165b0b250321043b8607274b1b07131707120721053b772b571a5ba75)) = box30328_29_gram74_run0 := by decide +kernel

private theorem box30328_29_gram74_run : box30328_29_gram73_left.bind (run row30328Orientation.signs 29 0x82b674838672873243b882b686728732b410825382b68653a3726372403165b0b250321043b8607274b1b07131707120721053b772b571a5ba75) = box30328_29_gram74_run0 :=
  box30328_29_gram74_run0_eq

private def box30328_29_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram74_run0 0 0 0 5 (113703201419464) false).map Grid.toRows)
private def box30328_29_gram74_left : Option (Grid 12) := box30328_29_gram74_leftRows.map Grid.ofRows
private theorem box30328_29_gram74_left_eq : splitChild? row30328Orientation.signs box30328_29_gram74_run0 0 0 0 5 (113703201419464) false = box30328_29_gram74_left := by decide +kernel

private def box30328_29_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram74_run0 0 0 0 5 (113703201419464) true).map Grid.toRows)
private def box30328_29_gram74_right : Option (Grid 12) := box30328_29_gram74_rightRows.map Grid.ofRows
private theorem box30328_29_gram74_right_eq : splitChild? row30328Orientation.signs box30328_29_gram74_run0 0 0 0 5 (113703201419464) true = box30328_29_gram74_right := by decide +kernel

private def box30328_29_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram74_left.bind (run row30328Orientation.signs 28 0xa43242717461436164a963b88672a3726172a432743242716431a6b071203120721032107483a25343826172b0524271a051423121505320))).map Grid.toRows)
private def box30328_29_gram75_run0 : Option (Grid 12) := box30328_29_gram75_run0Rows.map Grid.ofRows
private theorem box30328_29_gram75_run0_eq : (box30328_29_gram74_left.bind (run row30328Orientation.signs 28 0xa43242717461436164a963b88672a3726172a432743242716431a6b071203120721032107483a25343826172b0524271a051423121505320)) = box30328_29_gram75_run0 := by decide +kernel

private theorem box30328_29_gram75_run : box30328_29_gram74_left.bind (run row30328Orientation.signs 28 0xa43242717461436164a963b88672a3726172a432743242716431a6b071203120721032107483a25343826172b0524271a051423121505320) = box30328_29_gram75_run0 :=
  box30328_29_gram75_run0_eq

def box30328_29_gram75 : Tree 12 := .close 28 0xa43242717461436164a963b88672a3726172a432743242716431a6b071203120721032107483a25343826172b0524271a051423121505320
private theorem box30328_29_gram75_checked : box30328_29_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram75_run (by decide +kernel)

private def box30328_29_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram74_right.bind (run row30328Orientation.signs 21 0x74a2a4324271746164a9a2536172a43274324271a6b071207210321074834382b0524271a05142312150))).map Grid.toRows)
private def box30328_29_gram76_run0 : Option (Grid 12) := box30328_29_gram76_run0Rows.map Grid.ofRows
private theorem box30328_29_gram76_run0_eq : (box30328_29_gram74_right.bind (run row30328Orientation.signs 21 0x74a2a4324271746164a9a2536172a43274324271a6b071207210321074834382b0524271a05142312150)) = box30328_29_gram76_run0 := by decide +kernel

private theorem box30328_29_gram76_run : box30328_29_gram74_right.bind (run row30328Orientation.signs 21 0x74a2a4324271746164a9a2536172a43274324271a6b071207210321074834382b0524271a05142312150) = box30328_29_gram76_run0 :=
  box30328_29_gram76_run0_eq

def box30328_29_gram76 : Tree 12 := .close 21 0x74a2a4324271746164a9a2536172a43274324271a6b071207210321074834382b0524271a05142312150
private theorem box30328_29_gram76_checked : box30328_29_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram76_run (by decide +kernel)

def box30328_29_gram74 : Tree 12 := .split 29 0x82b674838672873243b882b686728732b410825382b68653a3726372403165b0b250321043b8607274b1b07131707120721053b772b571a5ba75 0 5 (113703201419464) box30328_29_gram75 box30328_29_gram76
private theorem box30328_29_gram74_checked : box30328_29_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram74_run box30328_29_gram74_left_eq box30328_29_gram74_right_eq box30328_29_gram75_checked box30328_29_gram76_checked

private def box30328_29_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram73_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_29_gram77_run0 : Option (Grid 12) := box30328_29_gram77_run0Rows.map Grid.ofRows
private theorem box30328_29_gram77_run0_eq : (box30328_29_gram73_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_29_gram77_run0 := by decide +kernel

private theorem box30328_29_gram77_run : box30328_29_gram73_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_29_gram77_run0 :=
  box30328_29_gram77_run0_eq

def box30328_29_gram77 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_29_gram77_checked : box30328_29_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram77_run (by decide +kernel)

def box30328_29_gram73 : Tree 12 := .split 20 0xb37031b7b3a0ba70a372a072b071a051327071203120721072b571a5a172b052b271327071207210 5 7 (-199344004237883) box30328_29_gram74 box30328_29_gram77
private theorem box30328_29_gram73_checked : box30328_29_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram73_run box30328_29_gram73_left_eq box30328_29_gram73_right_eq box30328_29_gram74_checked box30328_29_gram77_checked

private def box30328_29_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram72_right.bind (run row30328Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30328_29_gram78_run0 : Option (Grid 12) := box30328_29_gram78_run0Rows.map Grid.ofRows
private theorem box30328_29_gram78_run0_eq : (box30328_29_gram72_right.bind (run row30328Orientation.signs 1 0x3120)) = box30328_29_gram78_run0 := by decide +kernel

private theorem box30328_29_gram78_run : box30328_29_gram72_right.bind (run row30328Orientation.signs 1 0x3120) = box30328_29_gram78_run0 :=
  box30328_29_gram78_run0_eq

private def box30328_29_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram78_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram78_left : Option (Grid 12) := box30328_29_gram78_leftRows.map Grid.ofRows
private theorem box30328_29_gram78_left_eq : splitChild? row30328Orientation.signs box30328_29_gram78_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram78_left := by decide +kernel

private def box30328_29_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram78_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram78_right : Option (Grid 12) := box30328_29_gram78_rightRows.map Grid.ofRows
private theorem box30328_29_gram78_right_eq : splitChild? row30328Orientation.signs box30328_29_gram78_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram78_right := by decide +kernel

private def box30328_29_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram78_left.bind (run row30328Orientation.signs 8 0xa07274b1a8b572b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram79_run0 : Option (Grid 12) := box30328_29_gram79_run0Rows.map Grid.ofRows
private theorem box30328_29_gram79_run0_eq : (box30328_29_gram78_left.bind (run row30328Orientation.signs 8 0xa07274b1a8b572b5a1b5b2a5b0a5ba75)) = box30328_29_gram79_run0 := by decide +kernel

private theorem box30328_29_gram79_run : box30328_29_gram78_left.bind (run row30328Orientation.signs 8 0xa07274b1a8b572b5a1b5b2a5b0a5ba75) = box30328_29_gram79_run0 :=
  box30328_29_gram79_run0_eq

private def box30328_29_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram79_run0 0 0 0 5 (113703201419464) false).map Grid.toRows)
private def box30328_29_gram79_left : Option (Grid 12) := box30328_29_gram79_leftRows.map Grid.ofRows
private theorem box30328_29_gram79_left_eq : splitChild? row30328Orientation.signs box30328_29_gram79_run0 0 0 0 5 (113703201419464) false = box30328_29_gram79_left := by decide +kernel

private def box30328_29_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram79_run0 0 0 0 5 (113703201419464) true).map Grid.toRows)
private def box30328_29_gram79_right : Option (Grid 12) := box30328_29_gram79_rightRows.map Grid.ofRows
private theorem box30328_29_gram79_right_eq : splitChild? row30328Orientation.signs box30328_29_gram79_run0 0 0 0 5 (113703201419464) true = box30328_29_gram79_right := by decide +kernel

private def box30328_29_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram79_left.bind (run row30328Orientation.signs 23 0x53b780738753b37053b731b7b073b3a0a372a072321031b7b073b3a0a370712031207210321071a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram80_run0 : Option (Grid 12) := box30328_29_gram80_run0Rows.map Grid.ofRows
private theorem box30328_29_gram80_run0_eq : (box30328_29_gram79_left.bind (run row30328Orientation.signs 23 0x53b780738753b37053b731b7b073b3a0a372a072321031b7b073b3a0a370712031207210321071a5b052a0512150)) = box30328_29_gram80_run0 := by decide +kernel

private theorem box30328_29_gram80_run : box30328_29_gram79_left.bind (run row30328Orientation.signs 23 0x53b780738753b37053b731b7b073b3a0a372a072321031b7b073b3a0a370712031207210321071a5b052a0512150) = box30328_29_gram80_run0 :=
  box30328_29_gram80_run0_eq

private def box30328_29_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram80_run0 0 0 0 7 (91202914284630) false).map Grid.toRows)
private def box30328_29_gram80_left : Option (Grid 12) := box30328_29_gram80_leftRows.map Grid.ofRows
private theorem box30328_29_gram80_left_eq : splitChild? row30328Orientation.signs box30328_29_gram80_run0 0 0 0 7 (91202914284630) false = box30328_29_gram80_left := by decide +kernel

private def box30328_29_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram80_run0 0 0 0 7 (91202914284630) true).map Grid.toRows)
private def box30328_29_gram80_right : Option (Grid 12) := box30328_29_gram80_rightRows.map Grid.ofRows
private theorem box30328_29_gram80_right_eq : splitChild? row30328Orientation.signs box30328_29_gram80_run0 0 0 0 7 (91202914284630) true = box30328_29_gram80_right := by decide +kernel

private def box30328_29_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram80_left.bind (run row30328Orientation.signs 32 0x634164a943a2a372a632a4324271748063b87483a253805343828672a37280528732423140315320321043b882b68073a2538672a372873282b6865382536372617265b0823053203120b4107210321086baa853a6726572a3726072b0714031317071207210))).map Grid.toRows)
private def box30328_29_gram81_run0 : Option (Grid 12) := box30328_29_gram81_run0Rows.map Grid.ofRows
private theorem box30328_29_gram81_run0_eq : (box30328_29_gram80_left.bind (run row30328Orientation.signs 32 0x634164a943a2a372a632a4324271748063b87483a253805343828672a37280528732423140315320321043b882b68073a2538672a372873282b6865382536372617265b0823053203120b4107210321086baa853a6726572a3726072b0714031317071207210)) = box30328_29_gram81_run0 := by decide +kernel

private def box30328_29_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram81_run0.bind (run row30328Orientation.signs 19 0x634164a943a2a372a632a4324271748063b87483a253805343828672a3728052873242314031))).map Grid.toRows)
private def box30328_29_gram81_run32 : Option (Grid 12) := box30328_29_gram81_run32Rows.map Grid.ofRows
private theorem box30328_29_gram81_run32_eq : (box30328_29_gram81_run0.bind (run row30328Orientation.signs 19 0x634164a943a2a372a632a4324271748063b87483a253805343828672a3728052873242314031)) = box30328_29_gram81_run32 := by decide +kernel

private theorem box30328_29_gram81_run : box30328_29_gram80_left.bind (run row30328Orientation.signs 51 0x634164a943a2a372a632a4324271748063b87483a253805343828672a37280528732423140315320321043b882b68073a2538672a372873282b6865382536372617265b0823053203120b4107210321086baa853a6726572a3726072b0714031317071207210) = box30328_29_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x634164a943a2a372a632a4324271748063b87483a253805343828672a37280528732423140315320321043b882b68073a2538672a372873282b6865382536372617265b0823053203120b4107210321086baa853a6726572a3726072b0714031317071207210 box30328_29_gram81_run0_eq (box30328_29_gram81_run32_eq)

def box30328_29_gram81 : Tree 12 := .close 51 0x634164a943a2a372a632a4324271748063b87483a253805343828672a37280528732423140315320321043b882b68073a2538672a372873282b6865382536372617265b0823053203120b4107210321086baa853a6726572a3726072b0714031317071207210
private theorem box30328_29_gram81_checked : box30328_29_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram80_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram81_run (by decide +kernel)

private def box30328_29_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram80_right.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b680738653a253a372637287326532403165b053203120b4107210321086ba43b8a853a2538253a372637260724031823071305320312072103210b073317072307120))).map Grid.toRows)
private def box30328_29_gram82_run0 : Option (Grid 12) := box30328_29_gram82_run0Rows.map Grid.ofRows
private theorem box30328_29_gram82_run0_eq : (box30328_29_gram80_right.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b680738653a253a372637287326532403165b053203120b4107210321086ba43b8a853a2538253a372637260724031823071305320312072103210b073317072307120)) = box30328_29_gram82_run0 := by decide +kernel

private def box30328_29_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram82_run0.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b68073))).map Grid.toRows)
private def box30328_29_gram82_run32 : Option (Grid 12) := box30328_29_gram82_run32Rows.map Grid.ofRows
private theorem box30328_29_gram82_run32_eq : (box30328_29_gram82_run0.bind (run row30328Orientation.signs 32 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b68073)) = box30328_29_gram82_run32 := by decide +kernel

private def box30328_29_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram82_run32.bind (run row30328Orientation.signs 21 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a4326432427142317480))).map Grid.toRows)
private def box30328_29_gram82_run64 : Option (Grid 12) := box30328_29_gram82_run64Rows.map Grid.ofRows
private theorem box30328_29_gram82_run64_eq : (box30328_29_gram82_run32.bind (run row30328Orientation.signs 21 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a4326432427142317480)) = box30328_29_gram82_run64 := by decide +kernel

private theorem box30328_29_gram82_run : box30328_29_gram80_right.bind (run row30328Orientation.signs 85 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b680738653a253a372637287326532403165b053203120b4107210321086ba43b8a853a2538253a372637260724031823071305320312072103210b073317072307120) = box30328_29_gram82_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b680738653a253a372637287326532403165b053203120b4107210321086ba43b8a853a2538253a372637260724031823071305320312072103210b073317072307120 box30328_29_gram82_run0_eq (run_from_eq row30328Orientation.signs 32 21 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b68073 box30328_29_gram82_run32_eq (box30328_29_gram82_run64_eq))

def box30328_29_gram82 : Tree 12 := .close 85 0xa432436164a963b84263a25343a2538243828672a372637261728732a6328532a432643242714231748064a963b882768765748372638653438280528732a6326532a43242714231403163b843b8827674838653a25382538053a37287326532b41063b843b882b680738653a253a372637287326532403165b053203120b4107210321086ba43b8a853a2538253a372637260724031823071305320312072103210b073317072307120
private theorem box30328_29_gram82_checked : box30328_29_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram80_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram82_run (by decide +kernel)

def box30328_29_gram80 : Tree 12 := .split 23 0x53b780738753b37053b731b7b073b3a0a372a072321031b7b073b3a0a370712031207210321071a5b052a0512150 0 7 (91202914284630) box30328_29_gram81 box30328_29_gram82
private theorem box30328_29_gram80_checked : box30328_29_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram80_run box30328_29_gram80_left_eq box30328_29_gram80_right_eq box30328_29_gram81_checked box30328_29_gram82_checked

private def box30328_29_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram79_right.bind (run row30328Orientation.signs 15 0x8073875353b731b771a5b073b3a0a370712031203210a0b5b052a0512150))).map Grid.toRows)
private def box30328_29_gram83_run0 : Option (Grid 12) := box30328_29_gram83_run0Rows.map Grid.ofRows
private theorem box30328_29_gram83_run0_eq : (box30328_29_gram79_right.bind (run row30328Orientation.signs 15 0x8073875353b731b771a5b073b3a0a370712031203210a0b5b052a0512150)) = box30328_29_gram83_run0 := by decide +kernel

private theorem box30328_29_gram83_run : box30328_29_gram79_right.bind (run row30328Orientation.signs 15 0x8073875353b731b771a5b073b3a0a370712031203210a0b5b052a0512150) = box30328_29_gram83_run0 :=
  box30328_29_gram83_run0_eq

private def box30328_29_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram83_run0 0 0 0 7 (91202914284630) false).map Grid.toRows)
private def box30328_29_gram83_left : Option (Grid 12) := box30328_29_gram83_leftRows.map Grid.ofRows
private theorem box30328_29_gram83_left_eq : splitChild? row30328Orientation.signs box30328_29_gram83_run0 0 0 0 7 (91202914284630) false = box30328_29_gram83_left := by decide +kernel

private def box30328_29_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram83_run0 0 0 0 7 (91202914284630) true).map Grid.toRows)
private def box30328_29_gram83_right : Option (Grid 12) := box30328_29_gram83_rightRows.map Grid.ofRows
private theorem box30328_29_gram83_right_eq : splitChild? row30328Orientation.signs box30328_29_gram83_run0 0 0 0 7 (91202914284630) true = box30328_29_gram83_right := by decide +kernel

private def box30328_29_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram83_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a632a4324271748063b8748343828672a372805287324271423182b674838073a2538672873282b68653403186ba43b8a8538253a372637265b08230321053b761726072b071b370317071207210))).map Grid.toRows)
private def box30328_29_gram84_run0 : Option (Grid 12) := box30328_29_gram84_run0Rows.map Grid.ofRows
private theorem box30328_29_gram84_run0_eq : (box30328_29_gram83_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a632a4324271748063b8748343828672a372805287324271423182b674838073a2538672873282b68653403186ba43b8a8538253a372637265b08230321053b761726072b071b370317071207210)) = box30328_29_gram84_run0 := by decide +kernel

private def box30328_29_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram84_run0.bind (run row30328Orientation.signs 11 0x42a34263436164a9a632a4324271748063b874834382))).map Grid.toRows)
private def box30328_29_gram84_run32 : Option (Grid 12) := box30328_29_gram84_run32Rows.map Grid.ofRows
private theorem box30328_29_gram84_run32_eq : (box30328_29_gram84_run0.bind (run row30328Orientation.signs 11 0x42a34263436164a9a632a4324271748063b874834382)) = box30328_29_gram84_run32 := by decide +kernel

private theorem box30328_29_gram84_run : box30328_29_gram83_left.bind (run row30328Orientation.signs 43 0x42a34263436164a9a632a4324271748063b8748343828672a372805287324271423182b674838073a2538672873282b68653403186ba43b8a8538253a372637265b08230321053b761726072b071b370317071207210) = box30328_29_gram84_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x42a34263436164a9a632a4324271748063b8748343828672a372805287324271423182b674838073a2538672873282b68653403186ba43b8a8538253a372637265b08230321053b761726072b071b370317071207210 box30328_29_gram84_run0_eq (box30328_29_gram84_run32_eq)

def box30328_29_gram84 : Tree 12 := .close 43 0x42a34263436164a9a632a4324271748063b8748343828672a372805287324271423182b674838073a2538672873282b68653403186ba43b8a8538253a372637265b08230321053b761726072b071b370317071207210
private theorem box30328_29_gram84_checked : box30328_29_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram83_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram84_run (by decide +kernel)

private def box30328_29_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram83_right.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b67483a25386728732b41082b68653403163b843b886baa8538253a3726372617282307130321053b772b565b0b3703170b250712031b7b0736072b37071507230))).map Grid.toRows)
private def box30328_29_gram85_run0 : Option (Grid 12) := box30328_29_gram85_run0Rows.map Grid.ofRows
private theorem box30328_29_gram85_run0_eq : (box30328_29_gram83_right.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b67483a25386728732b41082b68653403163b843b886baa8538253a3726372617282307130321053b772b565b0b3703170b250712031b7b0736072b37071507230)) = box30328_29_gram85_run0 := by decide +kernel

private def box30328_29_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram85_run0.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b6))).map Grid.toRows)
private def box30328_29_gram85_run32 : Option (Grid 12) := box30328_29_gram85_run32Rows.map Grid.ofRows
private theorem box30328_29_gram85_run32_eq : (box30328_29_gram85_run0.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b6)) = box30328_29_gram85_run32 := by decide +kernel

private def box30328_29_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram85_run32.bind (run row30328Orientation.signs 1 0x7641))).map Grid.toRows)
private def box30328_29_gram85_run64 : Option (Grid 12) := box30328_29_gram85_run64Rows.map Grid.ofRows
private theorem box30328_29_gram85_run64_eq : (box30328_29_gram85_run32.bind (run row30328Orientation.signs 1 0x7641)) = box30328_29_gram85_run64 := by decide +kernel

private theorem box30328_29_gram85_run : box30328_29_gram83_right.bind (run row30328Orientation.signs 65 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b67483a25386728732b41082b68653403163b843b886baa8538253a3726372617282307130321053b772b565b0b3703170b250712031b7b0736072b37071507230) = box30328_29_gram85_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b67483a25386728732b41082b68653403163b843b886baa8538253a3726372617282307130321053b772b565b0b3703170b250712031b7b0736072b37071507230 box30328_29_gram85_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b6 box30328_29_gram85_run32_eq (box30328_29_gram85_run64_eq))

def box30328_29_gram85 : Tree 12 := .close 65 0x764164a9617474a2a632a43242717461436164a963b87482438286728732a632a432643242716431423163b882767483a25343828672a37287324271423143b882b67483a25386728732b41082b68653403163b843b886baa8538253a3726372617282307130321053b772b565b0b3703170b250712031b7b0736072b37071507230
private theorem box30328_29_gram85_checked : box30328_29_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram85_run (by decide +kernel)

def box30328_29_gram83 : Tree 12 := .split 15 0x8073875353b731b771a5b073b3a0a370712031203210a0b5b052a0512150 0 7 (91202914284630) box30328_29_gram84 box30328_29_gram85
private theorem box30328_29_gram83_checked : box30328_29_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram83_run box30328_29_gram83_left_eq box30328_29_gram83_right_eq box30328_29_gram84_checked box30328_29_gram85_checked

def box30328_29_gram79 : Tree 12 := .split 8 0xa07274b1a8b572b5a1b5b2a5b0a5ba75 0 5 (113703201419464) box30328_29_gram80 box30328_29_gram83
private theorem box30328_29_gram79_checked : box30328_29_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram79_run box30328_29_gram79_left_eq box30328_29_gram79_right_eq box30328_29_gram80_checked box30328_29_gram83_checked

private def box30328_29_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram78_right.bind (run row30328Orientation.signs 32 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b41032108073a853875365b0b3703170531053b731b765726072b071b3a0721072b571a5a372a172a072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram86_run0 : Option (Grid 12) := box30328_29_gram86_run0Rows.map Grid.ofRows
private theorem box30328_29_gram86_run0_eq : (box30328_29_gram78_right.bind (run row30328Orientation.signs 32 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b41032108073a853875365b0b3703170531053b731b765726072b071b3a0721072b571a5a372a172a072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75)) = box30328_29_gram86_run0 := by decide +kernel

private def box30328_29_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram86_run0.bind (run row30328Orientation.signs 32 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b4103210))).map Grid.toRows)
private def box30328_29_gram86_run32 : Option (Grid 12) := box30328_29_gram86_run32Rows.map Grid.ofRows
private theorem box30328_29_gram86_run32_eq : (box30328_29_gram86_run0.bind (run row30328Orientation.signs 32 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b4103210)) = box30328_29_gram86_run32 := by decide +kernel

private def box30328_29_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram86_run32.bind (run row30328Orientation.signs 2 0x42a34263))).map Grid.toRows)
private def box30328_29_gram86_run64 : Option (Grid 12) := box30328_29_gram86_run64Rows.map Grid.ofRows
private theorem box30328_29_gram86_run64_eq : (box30328_29_gram86_run32.bind (run row30328Orientation.signs 2 0x42a34263)) = box30328_29_gram86_run64 := by decide +kernel

private theorem box30328_29_gram86_run : box30328_29_gram78_right.bind (run row30328Orientation.signs 66 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b41032108073a853875365b0b3703170531053b731b765726072b071b3a0721072b571a5a372a172a072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75) = box30328_29_gram86_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b41032108073a853875365b0b3703170531053b731b765726072b071b3a0721072b571a5a372a172a072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75 box30328_29_gram86_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b4103210 box30328_29_gram86_run32_eq (box30328_29_gram86_run64_eq))

def box30328_29_gram86 : Tree 12 := .close 66 0x42a34263a2534361643164a9a482538243826172a832a632a4324271423163b882767483a2538672a372873243b882b68653a2538253a3726372865082305320b41032108073a853875365b0b3703170531053b731b765726072b071b3a0721072b571a5a372a172a072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75
private theorem box30328_29_gram86_checked : box30328_29_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram78_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram86_run (by decide +kernel)

def box30328_29_gram78 : Tree 12 := .split 1 0x3120 5 7 (-199344004237883) box30328_29_gram79 box30328_29_gram86
private theorem box30328_29_gram78_checked : box30328_29_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram78_run box30328_29_gram78_left_eq box30328_29_gram78_right_eq box30328_29_gram79_checked box30328_29_gram86_checked

def box30328_29_gram72 : Tree 12 := .split 4 0xb0a54251a0512150 0 7 (85577842500922) box30328_29_gram73 box30328_29_gram78
theorem box30328_29_gram72_checked : box30328_29_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram72_run box30328_29_gram72_left_eq box30328_29_gram72_right_eq box30328_29_gram73_checked box30328_29_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
