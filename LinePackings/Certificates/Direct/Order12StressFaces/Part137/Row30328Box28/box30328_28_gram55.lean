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
private def box30328_28_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram54_left.bind (run row30328Orientation.signs 3 0x4251a0512150))).map Grid.toRows)
private def box30328_28_gram55_run0 : Option (Grid 12) := box30328_28_gram55_run0Rows.map Grid.ofRows
private theorem box30328_28_gram55_run0_eq : (box30328_28_gram54_left.bind (run row30328Orientation.signs 3 0x4251a0512150)) = box30328_28_gram55_run0 := by decide +kernel

private theorem box30328_28_gram55_run : box30328_28_gram54_left.bind (run row30328Orientation.signs 3 0x4251a0512150) = box30328_28_gram55_run0 :=
  box30328_28_gram55_run0_eq

private def box30328_28_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram55_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram55_left : Option (Grid 12) := box30328_28_gram55_leftRows.map Grid.ofRows
private theorem box30328_28_gram55_left_eq : splitChild? row30328Orientation.signs box30328_28_gram55_run0 0 0 0 7 (85142843986937) false = box30328_28_gram55_left := by decide +kernel

private def box30328_28_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram55_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram55_right : Option (Grid 12) := box30328_28_gram55_rightRows.map Grid.ofRows
private theorem box30328_28_gram55_right_eq : splitChild? row30328Orientation.signs box30328_28_gram55_run0 0 0 0 7 (85142843986937) true = box30328_28_gram55_right := by decide +kernel

private def box30328_28_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram55_left.bind (run row30328Orientation.signs 32 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0b37063703170b250532071203120b410321053b731b7b3a0ba70a3726372a072607274b1b071a051721072b571a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_28_gram56_run0 : Option (Grid 12) := box30328_28_gram56_run0Rows.map Grid.ofRows
private theorem box30328_28_gram56_run0_eq : (box30328_28_gram55_left.bind (run row30328Orientation.signs 32 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0b37063703170b250532071203120b410321053b731b7b3a0ba70a3726372a072607274b1b071a051721072b571a5b073b3a2a372a172b052b271327071207210)) = box30328_28_gram56_run0 := by decide +kernel

private def box30328_28_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram56_run0.bind (run row30328Orientation.signs 32 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0))).map Grid.toRows)
private def box30328_28_gram56_run32 : Option (Grid 12) := box30328_28_gram56_run32Rows.map Grid.ofRows
private theorem box30328_28_gram56_run32_eq : (box30328_28_gram56_run0.bind (run row30328Orientation.signs 32 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0)) = box30328_28_gram56_run32 := by decide +kernel

private def box30328_28_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram56_run32.bind (run row30328Orientation.signs 32 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271))).map Grid.toRows)
private def box30328_28_gram56_run64 : Option (Grid 12) := box30328_28_gram56_run64Rows.map Grid.ofRows
private theorem box30328_28_gram56_run64_eq : (box30328_28_gram56_run32.bind (run row30328Orientation.signs 32 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271)) = box30328_28_gram56_run64 := by decide +kernel

private def box30328_28_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram56_run64.bind (run row30328Orientation.signs 15 0x64a94276617474a243a2a4327432423164a9426343a24382a43264314231))).map Grid.toRows)
private def box30328_28_gram56_run96 : Option (Grid 12) := box30328_28_gram56_run96Rows.map Grid.ofRows
private theorem box30328_28_gram56_run96_eq : (box30328_28_gram56_run64.bind (run row30328Orientation.signs 15 0x64a94276617474a243a2a4327432423164a9426343a24382a43264314231)) = box30328_28_gram56_run96 := by decide +kernel

private theorem box30328_28_gram56_run : box30328_28_gram55_left.bind (run row30328Orientation.signs 111 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0b37063703170b250532071203120b410321053b731b7b3a0ba70a3726372a072607274b1b071a051721072b571a5b073b3a2a372a172b052b271327071207210) = box30328_28_gram56_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0b37063703170b250532071203120b410321053b731b7b3a0ba70a3726372a072607274b1b071a051721072b571a5b073b3a2a372a172b052b271327071207210 box30328_28_gram56_run0_eq (run_from_eq row30328Orientation.signs 32 47 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0 box30328_28_gram56_run32_eq (run_from_eq row30328Orientation.signs 32 15 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271 box30328_28_gram56_run64_eq (box30328_28_gram56_run96_eq)))

private def box30328_28_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram56_run96 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram56_left : Option (Grid 12) := box30328_28_gram56_leftRows.map Grid.ofRows
private theorem box30328_28_gram56_left_eq : splitChild? row30328Orientation.signs box30328_28_gram56_run96 0 0 5 7 (-199090701332286) false = box30328_28_gram56_left := by decide +kernel

private def box30328_28_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram56_run96 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram56_right : Option (Grid 12) := box30328_28_gram56_rightRows.map Grid.ofRows
private theorem box30328_28_gram56_right_eq : splitChild? row30328Orientation.signs box30328_28_gram56_run96 0 0 5 7 (-199090701332286) true = box30328_28_gram56_right := by decide +kernel

private def box30328_28_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram56_left.bind (run row30328Orientation.signs 6 0x43a243626342647142717461))).map Grid.toRows)
private def box30328_28_gram57_run0 : Option (Grid 12) := box30328_28_gram57_run0Rows.map Grid.ofRows
private theorem box30328_28_gram57_run0_eq : (box30328_28_gram56_left.bind (run row30328Orientation.signs 6 0x43a243626342647142717461)) = box30328_28_gram57_run0 := by decide +kernel

private theorem box30328_28_gram57_run : box30328_28_gram56_left.bind (run row30328Orientation.signs 6 0x43a243626342647142717461) = box30328_28_gram57_run0 :=
  box30328_28_gram57_run0_eq

def box30328_28_gram57 : Tree 12 := .close 6 0x43a243626342647142717461
private theorem box30328_28_gram57_checked : box30328_28_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram57_run (by decide +kernel)

private def box30328_28_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram56_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram58_run0 : Option (Grid 12) := box30328_28_gram58_run0Rows.map Grid.ofRows
private theorem box30328_28_gram58_run0_eq : (box30328_28_gram56_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram58_run0 := by decide +kernel

private theorem box30328_28_gram58_run : box30328_28_gram56_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram58_run0 :=
  box30328_28_gram58_run0_eq

def box30328_28_gram58 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram58_checked : box30328_28_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram58_run (by decide +kernel)

def box30328_28_gram56 : Tree 12 := .split 111 0x64a94276617474a243a2a4327432423164a9426343a24382a4326431423164a9426343a24382a432427164314231748064a943a24382a43242714031748063b882b67483807343828672a37287324231403182b680534382867287324271423143b882b674838073825386728732b410321043b882b6865382536372617265324031a6b065b053203120b4107210321063b843b882b68653b071403165b0b37063703170b250532071203120b410321053b731b7b3a0ba70a3726372a072607274b1b071a051721072b571a5b073b3a2a372a172b052b271327071207210 5 7 (-199090701332286) box30328_28_gram57 box30328_28_gram58
private theorem box30328_28_gram56_checked : box30328_28_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram56_run box30328_28_gram56_left_eq box30328_28_gram56_right_eq box30328_28_gram57_checked box30328_28_gram58_checked

private def box30328_28_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram55_right.bind (run row30328Orientation.signs 18 0xb073b3a0b052b271a1207120721071a5b073a051a1207120b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_28_gram59_run0 : Option (Grid 12) := box30328_28_gram59_run0Rows.map Grid.ofRows
private theorem box30328_28_gram59_run0_eq : (box30328_28_gram55_right.bind (run row30328Orientation.signs 18 0xb073b3a0b052b271a1207120721071a5b073a051a1207120b3a2a372a072327072307210)) = box30328_28_gram59_run0 := by decide +kernel

private theorem box30328_28_gram59_run : box30328_28_gram55_right.bind (run row30328Orientation.signs 18 0xb073b3a0b052b271a1207120721071a5b073a051a1207120b3a2a372a072327072307210) = box30328_28_gram59_run0 :=
  box30328_28_gram59_run0_eq

private def box30328_28_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram59_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram59_left : Option (Grid 12) := box30328_28_gram59_leftRows.map Grid.ofRows
private theorem box30328_28_gram59_left_eq : splitChild? row30328Orientation.signs box30328_28_gram59_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram59_left := by decide +kernel

private def box30328_28_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram59_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram59_right : Option (Grid 12) := box30328_28_gram59_rightRows.map Grid.ofRows
private theorem box30328_28_gram59_right_eq : splitChild? row30328Orientation.signs box30328_28_gram59_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram59_right := by decide +kernel

private def box30328_28_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram59_left.bind (run row30328Orientation.signs 21 0x312043b853b731b780738753b37053b7b073b3a0a372a07274b1b071327071207210a8b572b571a5ba75))).map Grid.toRows)
private def box30328_28_gram60_run0 : Option (Grid 12) := box30328_28_gram60_run0Rows.map Grid.ofRows
private theorem box30328_28_gram60_run0_eq : (box30328_28_gram59_left.bind (run row30328Orientation.signs 21 0x312043b853b731b780738753b37053b7b073b3a0a372a07274b1b071327071207210a8b572b571a5ba75)) = box30328_28_gram60_run0 := by decide +kernel

private theorem box30328_28_gram60_run : box30328_28_gram59_left.bind (run row30328Orientation.signs 21 0x312043b853b731b780738753b37053b7b073b3a0a372a07274b1b071327071207210a8b572b571a5ba75) = box30328_28_gram60_run0 :=
  box30328_28_gram60_run0_eq

private def box30328_28_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram60_run0 0 0 0 7 (90779292159760) false).map Grid.toRows)
private def box30328_28_gram60_left : Option (Grid 12) := box30328_28_gram60_leftRows.map Grid.ofRows
private theorem box30328_28_gram60_left_eq : splitChild? row30328Orientation.signs box30328_28_gram60_run0 0 0 0 7 (90779292159760) false = box30328_28_gram60_left := by decide +kernel

private def box30328_28_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram60_run0 0 0 0 7 (90779292159760) true).map Grid.toRows)
private def box30328_28_gram60_right : Option (Grid 12) := box30328_28_gram60_rightRows.map Grid.ofRows
private theorem box30328_28_gram60_right_eq : splitChild? row30328Orientation.signs box30328_28_gram60_run0 0 0 0 7 (90779292159760) true = box30328_28_gram60_right := by decide +kernel

private def box30328_28_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram60_left.bind (run row30328Orientation.signs 32 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b882b674838073a253805343a2867287328032427174107210321082b68653a2538253a372637265b0823071305320312032106072b07142314031317071207210))).map Grid.toRows)
private def box30328_28_gram61_run0 : Option (Grid 12) := box30328_28_gram61_run0Rows.map Grid.ofRows
private theorem box30328_28_gram61_run0_eq : (box30328_28_gram60_left.bind (run row30328Orientation.signs 32 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b882b674838073a253805343a2867287328032427174107210321082b68653a2538253a372637265b0823071305320312032106072b07142314031317071207210)) = box30328_28_gram61_run0 := by decide +kernel

private def box30328_28_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram61_run0.bind (run row30328Orientation.signs 27 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b8))).map Grid.toRows)
private def box30328_28_gram61_run32 : Option (Grid 12) := box30328_28_gram61_run32Rows.map Grid.ofRows
private theorem box30328_28_gram61_run32_eq : (box30328_28_gram61_run0.bind (run row30328Orientation.signs 27 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b8)) = box30328_28_gram61_run32 := by decide +kernel

private theorem box30328_28_gram61_run : box30328_28_gram60_left.bind (run row30328Orientation.signs 59 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b882b674838073a253805343a2867287328032427174107210321082b68653a2538253a372637265b0823071305320312032106072b07142314031317071207210) = box30328_28_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b882b674838073a253805343a2867287328032427174107210321082b68653a2538253a372637265b0823071305320312032106072b07142314031317071207210 box30328_28_gram61_run0_eq (box30328_28_gram61_run32_eq)

def box30328_28_gram61 : Tree 12 := .close 59 0x7641746064a9617474a2a632a432427142314031748064a963b843a243828672a372617280528732a632a432427142314031748063b882b674838073a253805343a2867287328032427174107210321082b68653a2538253a372637265b0823071305320312032106072b07142314031317071207210
private theorem box30328_28_gram61_checked : box30328_28_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram61_run (by decide +kernel)

private def box30328_28_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram60_right.bind (run row30328Orientation.signs 32 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231403174107210321063b843b882b68653a2538253a3726372403165b08230713053203120b410321086bab073a853a6726572a372617260724031317072307210))).map Grid.toRows)
private def box30328_28_gram62_run0 : Option (Grid 12) := box30328_28_gram62_run0Rows.map Grid.ofRows
private theorem box30328_28_gram62_run0_eq : (box30328_28_gram60_right.bind (run row30328Orientation.signs 32 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231403174107210321063b843b882b68653a2538253a3726372403165b08230713053203120b410321086bab073a853a6726572a372617260724031317072307210)) = box30328_28_gram62_run0 := by decide +kernel

private def box30328_28_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram62_run0.bind (run row30328Orientation.signs 32 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231))).map Grid.toRows)
private def box30328_28_gram62_run32 : Option (Grid 12) := box30328_28_gram62_run32Rows.map Grid.ofRows
private theorem box30328_28_gram62_run32_eq : (box30328_28_gram62_run0.bind (run row30328Orientation.signs 32 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231)) = box30328_28_gram62_run32 := by decide +kernel

private def box30328_28_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram62_run32.bind (run row30328Orientation.signs 9 0x43a243624361423164a9426343a24382a632))).map Grid.toRows)
private def box30328_28_gram62_run64 : Option (Grid 12) := box30328_28_gram62_run64Rows.map Grid.ofRows
private theorem box30328_28_gram62_run64_eq : (box30328_28_gram62_run32.bind (run row30328Orientation.signs 9 0x43a243624361423164a9426343a24382a632)) = box30328_28_gram62_run64 := by decide +kernel

private theorem box30328_28_gram62_run : box30328_28_gram60_right.bind (run row30328Orientation.signs 73 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231403174107210321063b843b882b68653a2538253a3726372403165b08230713053203120b410321086bab073a853a6726572a372617260724031317072307210) = box30328_28_gram62_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231403174107210321063b843b882b68653a2538253a3726372403165b08230713053203120b410321086bab073a853a6726572a372617260724031317072307210 box30328_28_gram62_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231 box30328_28_gram62_run32_eq (box30328_28_gram62_run64_eq))

def box30328_28_gram62 : Tree 12 := .close 73 0x43a243624361423164a9426343a24382a632a432643242714231748064a963b882768653a25343a24382a37280528732a6326532a4324271748063b882b6748380738653805343a280528732653242714231403174107210321063b843b882b68653a2538253a3726372403165b08230713053203120b410321086bab073a853a6726572a372617260724031317072307210
private theorem box30328_28_gram62_checked : box30328_28_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram62_run (by decide +kernel)

def box30328_28_gram60 : Tree 12 := .split 21 0x312043b853b731b780738753b37053b7b073b3a0a372a07274b1b071327071207210a8b572b571a5ba75 0 7 (90779292159760) box30328_28_gram61 box30328_28_gram62
private theorem box30328_28_gram60_checked : box30328_28_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram60_run box30328_28_gram60_left_eq box30328_28_gram60_right_eq box30328_28_gram61_checked box30328_28_gram62_checked

private def box30328_28_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram59_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_28_gram63_run0 : Option (Grid 12) := box30328_28_gram63_run0Rows.map Grid.ofRows
private theorem box30328_28_gram63_run0_eq : (box30328_28_gram59_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_28_gram63_run0 := by decide +kernel

private theorem box30328_28_gram63_run : box30328_28_gram59_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_28_gram63_run0 :=
  box30328_28_gram63_run0_eq

def box30328_28_gram63 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_28_gram63_checked : box30328_28_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram59_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram63_run (by decide +kernel)

def box30328_28_gram59 : Tree 12 := .split 18 0xb073b3a0b052b271a1207120721071a5b073a051a1207120b3a2a372a072327072307210 5 7 (-199090701332286) box30328_28_gram60 box30328_28_gram63
private theorem box30328_28_gram59_checked : box30328_28_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram55_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram59_run box30328_28_gram59_left_eq box30328_28_gram59_right_eq box30328_28_gram60_checked box30328_28_gram63_checked

def box30328_28_gram55 : Tree 12 := .split 3 0x4251a0512150 0 7 (85142843986937) box30328_28_gram56 box30328_28_gram59
theorem box30328_28_gram55_checked : box30328_28_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram55_run box30328_28_gram55_left_eq box30328_28_gram55_right_eq box30328_28_gram56_checked box30328_28_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
