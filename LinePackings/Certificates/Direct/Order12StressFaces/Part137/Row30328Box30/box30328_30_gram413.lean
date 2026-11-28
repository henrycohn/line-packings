module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram393_right.bind (run row30328Orientation.signs 3 0x637232707230))).map Grid.toRows)
private def box30328_30_gram413_run0 : Option (Grid 12) := box30328_30_gram413_run0Rows.map Grid.ofRows
private theorem box30328_30_gram413_run0_eq : (box30328_30_gram393_right.bind (run row30328Orientation.signs 3 0x637232707230)) = box30328_30_gram413_run0 := by decide +kernel

private theorem box30328_30_gram413_run : box30328_30_gram393_right.bind (run row30328Orientation.signs 3 0x637232707230) = box30328_30_gram413_run0 :=
  box30328_30_gram413_run0_eq

private def box30328_30_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram413_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram413_left : Option (Grid 12) := box30328_30_gram413_leftRows.map Grid.ofRows
private theorem box30328_30_gram413_left_eq : splitChild? row30328Orientation.signs box30328_30_gram413_run0 0 0 0 5 (130922616308685) false = box30328_30_gram413_left := by decide +kernel

private def box30328_30_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram413_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram413_right : Option (Grid 12) := box30328_30_gram413_rightRows.map Grid.ofRows
private theorem box30328_30_gram413_right_eq : splitChild? row30328Orientation.signs box30328_30_gram413_run0 0 0 0 5 (130922616308685) true = box30328_30_gram413_right := by decide +kernel

private def box30328_30_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram413_left.bind (run row30328Orientation.signs 32 0xb052b210b073b3a0b073a372a172a072b052b3a072a032a0b210b073a072a051b3a0a372a172b052b2a072a032a0a05171a5b073a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_30_gram414_run0 : Option (Grid 12) := box30328_30_gram414_run0Rows.map Grid.ofRows
private theorem box30328_30_gram414_run0_eq : (box30328_30_gram413_left.bind (run row30328Orientation.signs 32 0xb052b210b073b3a0b073a372a172a072b052b3a072a032a0b210b073a072a051b3a0a372a172b052b2a072a032a0a05171a5b073a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150)) = box30328_30_gram414_run0 := by decide +kernel

private def box30328_30_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram414_run0.bind (run row30328Orientation.signs 10 0xb052b210b073b3a0b073a372a172a072b052b3a0))).map Grid.toRows)
private def box30328_30_gram414_run32 : Option (Grid 12) := box30328_30_gram414_run32Rows.map Grid.ofRows
private theorem box30328_30_gram414_run32_eq : (box30328_30_gram414_run0.bind (run row30328Orientation.signs 10 0xb052b210b073b3a0b073a372a172a072b052b3a0)) = box30328_30_gram414_run32 := by decide +kernel

private theorem box30328_30_gram414_run : box30328_30_gram413_left.bind (run row30328Orientation.signs 42 0xb052b210b073b3a0b073a372a172a072b052b3a072a032a0b210b073a072a051b3a0a372a172b052b2a072a032a0a05171a5b073a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150) = box30328_30_gram414_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xb052b210b073b3a0b073a372a172a072b052b3a072a032a0b210b073a072a051b3a0a372a172b052b2a072a032a0a05171a5b073a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150 box30328_30_gram414_run0_eq (box30328_30_gram414_run32_eq)

private def box30328_30_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram414_run32 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram414_left : Option (Grid 12) := box30328_30_gram414_leftRows.map Grid.ofRows
private theorem box30328_30_gram414_left_eq : splitChild? row30328Orientation.signs box30328_30_gram414_run32 0 0 5 7 (-179766600094222) false = box30328_30_gram414_left := by decide +kernel

private def box30328_30_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram414_run32 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram414_right : Option (Grid 12) := box30328_30_gram414_rightRows.map Grid.ofRows
private theorem box30328_30_gram414_right_eq : splitChild? row30328Orientation.signs box30328_30_gram414_run32 0 0 5 7 (-179766600094222) true = box30328_30_gram414_right := by decide +kernel

private def box30328_30_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram414_left.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b6865332a063b880738753a372a07286a032a053b772b58073a8538753b3706370b25053b7b073a3726052b3a032a065a7a8b5ba75a6726572a372a072537032707250))).map Grid.toRows)
private def box30328_30_gram415_run0 : Option (Grid 12) := box30328_30_gram415_run0Rows.map Grid.ofRows
private theorem box30328_30_gram415_run0_eq : (box30328_30_gram414_left.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b6865332a063b880738753a372a07286a032a053b772b58073a8538753b3706370b25053b7b073a3726052b3a032a065a7a8b5ba75a6726572a372a072537032707250)) = box30328_30_gram415_run0 := by decide +kernel

private def box30328_30_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram415_run0.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b68653))).map Grid.toRows)
private def box30328_30_gram415_run32 : Option (Grid 12) := box30328_30_gram415_run32Rows.map Grid.ofRows
private theorem box30328_30_gram415_run32_eq : (box30328_30_gram415_run0.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b68653)) = box30328_30_gram415_run32 := by decide +kernel

private def box30328_30_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram415_run32.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_30_gram415_run64 : Option (Grid 12) := box30328_30_gram415_run64Rows.map Grid.ofRows
private theorem box30328_30_gram415_run64_eq : (box30328_30_gram415_run32.bind (run row30328Orientation.signs 1 0x7063)) = box30328_30_gram415_run64 := by decide +kernel

private theorem box30328_30_gram415_run : box30328_30_gram414_left.bind (run row30328Orientation.signs 65 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b6865332a063b880738753a372a07286a032a053b772b58073a8538753b3706370b25053b7b073a3726052b3a032a065a7a8b5ba75a6726572a372a072537032707250) = box30328_30_gram415_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b6865332a063b880738753a372a07286a032a053b772b58073a8538753b3706370b25053b7b073a3726052b3a032a065a7a8b5ba75a6726572a372a072537032707250 box30328_30_gram415_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b68653 box30328_30_gram415_run32_eq (box30328_30_gram415_run64_eq))

def box30328_30_gram415 : Tree 12 := .close 65 0x706360526370763063b86587b387867587656073657272608730652063b8607386538052652063b882b6607386536370652063b8607386538250823063b880b6865332a063b880738753a372a07286a032a053b772b58073a8538753b3706370b25053b7b073a3726052b3a032a065a7a8b5ba75a6726572a372a072537032707250
private theorem box30328_30_gram415_checked : box30328_30_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram415_run (by decide +kernel)

private def box30328_30_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram414_right.bind (run row30328Orientation.signs 32 0xa853a372a8b0807387535310321053b731b7b3a0a372321031b7b073b3a0a372321031b7b3a0a3723210a8b731b7b073b3a08753a672a372a072607232a0721053b765a771a5ba75b073a372b3a032a0))).map Grid.toRows)
private def box30328_30_gram416_run0 : Option (Grid 12) := box30328_30_gram416_run0Rows.map Grid.ofRows
private theorem box30328_30_gram416_run0_eq : (box30328_30_gram414_right.bind (run row30328Orientation.signs 32 0xa853a372a8b0807387535310321053b731b7b3a0a372321031b7b073b3a0a372321031b7b3a0a3723210a8b731b7b073b3a08753a672a372a072607232a0721053b765a771a5ba75b073a372b3a032a0)) = box30328_30_gram416_run0 := by decide +kernel

private def box30328_30_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram416_run0.bind (run row30328Orientation.signs 8 0xa853a372a8b0807387535310321053b7))).map Grid.toRows)
private def box30328_30_gram416_run32 : Option (Grid 12) := box30328_30_gram416_run32Rows.map Grid.ofRows
private theorem box30328_30_gram416_run32_eq : (box30328_30_gram416_run0.bind (run row30328Orientation.signs 8 0xa853a372a8b0807387535310321053b7)) = box30328_30_gram416_run32 := by decide +kernel

private theorem box30328_30_gram416_run : box30328_30_gram414_right.bind (run row30328Orientation.signs 40 0xa853a372a8b0807387535310321053b731b7b3a0a372321031b7b073b3a0a372321031b7b3a0a3723210a8b731b7b073b3a08753a672a372a072607232a0721053b765a771a5ba75b073a372b3a032a0) = box30328_30_gram416_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa853a372a8b0807387535310321053b731b7b3a0a372321031b7b073b3a0a372321031b7b3a0a3723210a8b731b7b073b3a08753a672a372a072607232a0721053b765a771a5ba75b073a372b3a032a0 box30328_30_gram416_run0_eq (box30328_30_gram416_run32_eq)

private def box30328_30_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram416_run32 0 0 0 7 (114081575582837) false).map Grid.toRows)
private def box30328_30_gram416_left : Option (Grid 12) := box30328_30_gram416_leftRows.map Grid.ofRows
private theorem box30328_30_gram416_left_eq : splitChild? row30328Orientation.signs box30328_30_gram416_run32 0 0 0 7 (114081575582837) false = box30328_30_gram416_left := by decide +kernel

private def box30328_30_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram416_run32 0 0 0 7 (114081575582837) true).map Grid.toRows)
private def box30328_30_gram416_right : Option (Grid 12) := box30328_30_gram416_rightRows.map Grid.ofRows
private theorem box30328_30_gram416_right_eq : splitChild? row30328Orientation.signs box30328_30_gram416_run32 0 0 0 7 (114081575582837) true = box30328_30_gram416_right := by decide +kernel

private def box30328_30_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram416_left.bind (run row30328Orientation.signs 25 0x8563856253626352653263b882b6658386538253637265b082305320321063b853b7b0736572607286a0b370317071207210))).map Grid.toRows)
private def box30328_30_gram417_run0 : Option (Grid 12) := box30328_30_gram417_run0Rows.map Grid.ofRows
private theorem box30328_30_gram417_run0_eq : (box30328_30_gram416_left.bind (run row30328Orientation.signs 25 0x8563856253626352653263b882b6658386538253637265b082305320321063b853b7b0736572607286a0b370317071207210)) = box30328_30_gram417_run0 := by decide +kernel

private theorem box30328_30_gram417_run : box30328_30_gram416_left.bind (run row30328Orientation.signs 25 0x8563856253626352653263b882b6658386538253637265b082305320321063b853b7b0736572607286a0b370317071207210) = box30328_30_gram417_run0 :=
  box30328_30_gram417_run0_eq

def box30328_30_gram417 : Tree 12 := .close 25 0x8563856253626352653263b882b6658386538253637265b082305320321063b853b7b0736572607286a0b370317071207210
private theorem box30328_30_gram417_checked : box30328_30_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram416_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram417_run (by decide +kernel)

private def box30328_30_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram416_right.bind (run row30328Orientation.signs 30 0x327672b56385b26565838563865363727632653272a05320321063b8865365b086a063703170712063b853b7b07380733172a072607286a0b3707230))).map Grid.toRows)
private def box30328_30_gram418_run0 : Option (Grid 12) := box30328_30_gram418_run0Rows.map Grid.ofRows
private theorem box30328_30_gram418_run0_eq : (box30328_30_gram416_right.bind (run row30328Orientation.signs 30 0x327672b56385b26565838563865363727632653272a05320321063b8865365b086a063703170712063b853b7b07380733172a072607286a0b3707230)) = box30328_30_gram418_run0 := by decide +kernel

private theorem box30328_30_gram418_run : box30328_30_gram416_right.bind (run row30328Orientation.signs 30 0x327672b56385b26565838563865363727632653272a05320321063b8865365b086a063703170712063b853b7b07380733172a072607286a0b3707230) = box30328_30_gram418_run0 :=
  box30328_30_gram418_run0_eq

def box30328_30_gram418 : Tree 12 := .close 30 0x327672b56385b26565838563865363727632653272a05320321063b8865365b086a063703170712063b853b7b07380733172a072607286a0b3707230
private theorem box30328_30_gram418_checked : box30328_30_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram416_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram418_run (by decide +kernel)

def box30328_30_gram416 : Tree 12 := .split 40 0xa853a372a8b0807387535310321053b731b7b3a0a372321031b7b073b3a0a372321031b7b3a0a3723210a8b731b7b073b3a08753a672a372a072607232a0721053b765a771a5ba75b073a372b3a032a0 0 7 (114081575582837) box30328_30_gram417 box30328_30_gram418
private theorem box30328_30_gram416_checked : box30328_30_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram414_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram416_run box30328_30_gram416_left_eq box30328_30_gram416_right_eq box30328_30_gram417_checked box30328_30_gram418_checked

def box30328_30_gram414 : Tree 12 := .split 42 0xb052b210b073b3a0b073a372a172a072b052b3a072a032a0b210b073a072a051b3a0a372a172b052b2a072a032a0a05171a5b073a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150 5 7 (-179766600094222) box30328_30_gram415 box30328_30_gram416
private theorem box30328_30_gram414_checked : box30328_30_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram413_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram414_run box30328_30_gram414_left_eq box30328_30_gram414_right_eq box30328_30_gram415_checked box30328_30_gram416_checked

private def box30328_30_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram413_right.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b052a051b2a0a0b5b0a5a372a172b052a051b2a071a5b0a5a172a05171a5a17271a5a672a172a072b0523270725071502150))).map Grid.toRows)
private def box30328_30_gram419_run0 : Option (Grid 12) := box30328_30_gram419_run0Rows.map Grid.ofRows
private theorem box30328_30_gram419_run0_eq : (box30328_30_gram413_right.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b052a051b2a0a0b5b0a5a372a172b052a051b2a071a5b0a5a172a05171a5a17271a5a672a172a072b0523270725071502150)) = box30328_30_gram419_run0 := by decide +kernel

private def box30328_30_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram419_run0.bind (run row30328Orientation.signs 27 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5))).map Grid.toRows)
private def box30328_30_gram419_run32 : Option (Grid 12) := box30328_30_gram419_run32Rows.map Grid.ofRows
private theorem box30328_30_gram419_run32_eq : (box30328_30_gram419_run0.bind (run row30328Orientation.signs 27 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5)) = box30328_30_gram419_run32 := by decide +kernel

private theorem box30328_30_gram419_run : box30328_30_gram413_right.bind (run row30328Orientation.signs 59 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b052a051b2a0a0b5b0a5a372a172b052a051b2a071a5b0a5a172a05171a5a17271a5a672a172a072b0523270725071502150) = box30328_30_gram419_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b052a051b2a0a0b5b0a5a372a172b052a051b2a071a5b0a5a172a05171a5a17271a5a672a172a072b0523270725071502150 box30328_30_gram419_run0_eq (box30328_30_gram419_run32_eq)

private def box30328_30_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram419_run32 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram419_left : Option (Grid 12) := box30328_30_gram419_leftRows.map Grid.ofRows
private theorem box30328_30_gram419_left_eq : splitChild? row30328Orientation.signs box30328_30_gram419_run32 0 0 5 7 (-179766600094222) false = box30328_30_gram419_left := by decide +kernel

private def box30328_30_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram419_run32 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram419_right : Option (Grid 12) := box30328_30_gram419_rightRows.map Grid.ofRows
private theorem box30328_30_gram419_right_eq : splitChild? row30328Orientation.signs box30328_30_gram419_run32 0 0 5 7 (-179766600094222) true = box30328_30_gram419_right := by decide +kernel

private def box30328_30_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram419_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram420_run0 : Option (Grid 12) := box30328_30_gram420_run0Rows.map Grid.ofRows
private theorem box30328_30_gram420_run0_eq : (box30328_30_gram419_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram420_run0 := by decide +kernel

private theorem box30328_30_gram420_run : box30328_30_gram419_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram420_run0 :=
  box30328_30_gram420_run0_eq

def box30328_30_gram420 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram420_checked : box30328_30_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram419_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram420_run (by decide +kernel)

private def box30328_30_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram419_right.bind (run row30328Orientation.signs 32 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b8825386a0825082308073a853875332a0a8b7a3b753b7b3706370b0a58753b0526052a051a1b0b3a0b21053b765a7a0b5b0a5ba756572a372b052a051a1b0b2a032a0))).map Grid.toRows)
private def box30328_30_gram421_run0 : Option (Grid 12) := box30328_30_gram421_run0Rows.map Grid.ofRows
private theorem box30328_30_gram421_run0_eq : (box30328_30_gram419_right.bind (run row30328Orientation.signs 32 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b8825386a0825082308073a853875332a0a8b7a3b753b7b3706370b0a58753b0526052a051a1b0b3a0b21053b765a7a0b5b0a5ba756572a372b052a051a1b0b2a032a0)) = box30328_30_gram421_run0 := by decide +kernel

private def box30328_30_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram421_run0.bind (run row30328Orientation.signs 22 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b88253))).map Grid.toRows)
private def box30328_30_gram421_run32 : Option (Grid 12) := box30328_30_gram421_run32Rows.map Grid.ofRows
private theorem box30328_30_gram421_run32_eq : (box30328_30_gram421_run0.bind (run row30328Orientation.signs 22 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b88253)) = box30328_30_gram421_run32 := by decide +kernel

private theorem box30328_30_gram421_run : box30328_30_gram419_right.bind (run row30328Orientation.signs 54 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b8825386a0825082308073a853875332a0a8b7a3b753b7b3706370b0a58753b0526052a051a1b0b3a0b21053b765a7a0b5b0a5ba756572a372b052a051a1b0b2a032a0) = box30328_30_gram421_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b8825386a0825082308073a853875332a0a8b7a3b753b7b3706370b0a58753b0526052a051a1b0b3a0b21053b765a7a0b5b0a5ba756572a372b052a051a1b0b2a032a0 box30328_30_gram421_run0_eq (box30328_30_gram421_run32_eq)

def box30328_30_gram421 : Tree 12 := .close 54 0x8520827680738653805287308276876580528730652082b6607386538052652063b882b66073865363b8825386a0825082308073a853875332a0a8b7a3b753b7b3706370b0a58753b0526052a051a1b0b3a0b21053b765a7a0b5b0a5ba756572a372b052a051a1b0b2a032a0
private theorem box30328_30_gram421_checked : box30328_30_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram419_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram421_run (by decide +kernel)

def box30328_30_gram419 : Tree 12 := .split 59 0xa0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5a372b052a051a1b0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b052a051b2a0a0b5b0a5a372a172b052a051b2a071a5b0a5a172a05171a5a17271a5a672a172a072b0523270725071502150 5 7 (-179766600094222) box30328_30_gram420 box30328_30_gram421
private theorem box30328_30_gram419_checked : box30328_30_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram413_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram419_run box30328_30_gram419_left_eq box30328_30_gram419_right_eq box30328_30_gram420_checked box30328_30_gram421_checked

def box30328_30_gram413 : Tree 12 := .split 3 0x637232707230 0 5 (130922616308685) box30328_30_gram414 box30328_30_gram419
theorem box30328_30_gram413_checked : box30328_30_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram393_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram413_run box30328_30_gram413_left_eq box30328_30_gram413_right_eq box30328_30_gram414_checked box30328_30_gram419_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
