module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram489_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram490_run0 : Option (Grid 12) := box30328_22_gram490_run0Rows.map Grid.ofRows
private theorem box30328_22_gram490_run0_eq : (box30328_22_gram489_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram490_run0 := by decide +kernel

private theorem box30328_22_gram490_run : box30328_22_gram489_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram490_run0 :=
  box30328_22_gram490_run0_eq

private def box30328_22_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram490_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram490_left : Option (Grid 12) := box30328_22_gram490_leftRows.map Grid.ofRows
private theorem box30328_22_gram490_left_eq : splitChild? row30328Orientation.signs box30328_22_gram490_run0 0 0 0 7 (139583736444561) false = box30328_22_gram490_left := by decide +kernel

private def box30328_22_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram490_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram490_right : Option (Grid 12) := box30328_22_gram490_rightRows.map Grid.ofRows
private theorem box30328_22_gram490_right_eq : splitChild? row30328Orientation.signs box30328_22_gram490_run0 0 0 0 7 (139583736444561) true = box30328_22_gram490_right := by decide +kernel

private theorem box30328_22_gram491_run : box30328_22_gram490_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram490_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram490_left

private def box30328_22_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram490_left 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram491_left : Option (Grid 12) := box30328_22_gram491_leftRows.map Grid.ofRows
private theorem box30328_22_gram491_left_eq : splitChild? row30328Orientation.signs box30328_22_gram490_left 0 0 5 7 (-145365376474197) false = box30328_22_gram491_left := by decide +kernel

private def box30328_22_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram490_left 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram491_right : Option (Grid 12) := box30328_22_gram491_rightRows.map Grid.ofRows
private theorem box30328_22_gram491_right_eq : splitChild? row30328Orientation.signs box30328_22_gram490_left 0 0 5 7 (-145365376474197) true = box30328_22_gram491_right := by decide +kernel

private def box30328_22_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram491_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram492_run0 : Option (Grid 12) := box30328_22_gram492_run0Rows.map Grid.ofRows
private theorem box30328_22_gram492_run0_eq : (box30328_22_gram491_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_22_gram492_run0 := by decide +kernel

private theorem box30328_22_gram492_run : box30328_22_gram491_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_22_gram492_run0 :=
  box30328_22_gram492_run0_eq

private def box30328_22_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram492_run0 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram492_left : Option (Grid 12) := box30328_22_gram492_leftRows.map Grid.ofRows
private theorem box30328_22_gram492_left_eq : splitChild? row30328Orientation.signs box30328_22_gram492_run0 0 0 0 5 (128174959840615) false = box30328_22_gram492_left := by decide +kernel

private def box30328_22_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram492_run0 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram492_right : Option (Grid 12) := box30328_22_gram492_rightRows.map Grid.ofRows
private theorem box30328_22_gram492_right_eq : splitChild? row30328Orientation.signs box30328_22_gram492_run0 0 0 0 5 (128174959840615) true = box30328_22_gram492_right := by decide +kernel

private def box30328_22_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram492_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_22_gram493_run0 : Option (Grid 12) := box30328_22_gram493_run0Rows.map Grid.ofRows
private theorem box30328_22_gram493_run0_eq : (box30328_22_gram492_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_22_gram493_run0 := by decide +kernel

private theorem box30328_22_gram493_run : box30328_22_gram492_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_22_gram493_run0 :=
  box30328_22_gram493_run0_eq

private def box30328_22_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram493_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram493_left : Option (Grid 12) := box30328_22_gram493_leftRows.map Grid.ofRows
private theorem box30328_22_gram493_left_eq : splitChild? row30328Orientation.signs box30328_22_gram493_run0 0 0 0 7 (128174959840615) false = box30328_22_gram493_left := by decide +kernel

private def box30328_22_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram493_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram493_right : Option (Grid 12) := box30328_22_gram493_rightRows.map Grid.ofRows
private theorem box30328_22_gram493_right_eq : splitChild? row30328Orientation.signs box30328_22_gram493_run0 0 0 0 7 (128174959840615) true = box30328_22_gram493_right := by decide +kernel

private def box30328_22_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram493_left.bind (run row30328Orientation.signs 32 0x76838673875387a28762a8328650a8b782b686738753a25382538053a372637282305320321063b853b7b3a031708650721071a56572a372a1723172a0726072b052b271b071327031207210b0a771a5a17272a07120))).map Grid.toRows)
private def box30328_22_gram494_run0 : Option (Grid 12) := box30328_22_gram494_run0Rows.map Grid.ofRows
private theorem box30328_22_gram494_run0_eq : (box30328_22_gram493_left.bind (run row30328Orientation.signs 32 0x76838673875387a28762a8328650a8b782b686738753a25382538053a372637282305320321063b853b7b3a031708650721071a56572a372a1723172a0726072b052b271b071327031207210b0a771a5a17272a07120)) = box30328_22_gram494_run0 := by decide +kernel

private def box30328_22_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram494_run0.bind (run row30328Orientation.signs 11 0x76838673875387a28762a8328650a8b782b686738753))).map Grid.toRows)
private def box30328_22_gram494_run32 : Option (Grid 12) := box30328_22_gram494_run32Rows.map Grid.ofRows
private theorem box30328_22_gram494_run32_eq : (box30328_22_gram494_run0.bind (run row30328Orientation.signs 11 0x76838673875387a28762a8328650a8b782b686738753)) = box30328_22_gram494_run32 := by decide +kernel

private theorem box30328_22_gram494_run : box30328_22_gram493_left.bind (run row30328Orientation.signs 43 0x76838673875387a28762a8328650a8b782b686738753a25382538053a372637282305320321063b853b7b3a031708650721071a56572a372a1723172a0726072b052b271b071327031207210b0a771a5a17272a07120) = box30328_22_gram494_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x76838673875387a28762a8328650a8b782b686738753a25382538053a372637282305320321063b853b7b3a031708650721071a56572a372a1723172a0726072b052b271b071327031207210b0a771a5a17272a07120 box30328_22_gram494_run0_eq (box30328_22_gram494_run32_eq)

def box30328_22_gram494 : Tree 12 := .close 43 0x76838673875387a28762a8328650a8b782b686738753a25382538053a372637282305320321063b853b7b3a031708650721071a56572a372a1723172a0726072b052b271b071327031207210b0a771a5a17272a07120
private theorem box30328_22_gram494_checked : box30328_22_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram493_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram494_run (by decide +kernel)

private def box30328_22_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram493_right.bind (run row30328Orientation.signs 32 0x763063b860b880b66073865380536372b05265b05310b210321063b853b7b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230))).map Grid.toRows)
private def box30328_22_gram495_run0 : Option (Grid 12) := box30328_22_gram495_run0Rows.map Grid.ofRows
private theorem box30328_22_gram495_run0_eq : (box30328_22_gram493_right.bind (run row30328Orientation.signs 32 0x763063b860b880b66073865380536372b05265b05310b210321063b853b7b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230)) = box30328_22_gram495_run0 := by decide +kernel

private def box30328_22_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram495_run0.bind (run row30328Orientation.signs 11 0x763063b860b880b66073865380536372b05265b05310))).map Grid.toRows)
private def box30328_22_gram495_run32 : Option (Grid 12) := box30328_22_gram495_run32Rows.map Grid.ofRows
private theorem box30328_22_gram495_run32_eq : (box30328_22_gram495_run0.bind (run row30328Orientation.signs 11 0x763063b860b880b66073865380536372b05265b05310)) = box30328_22_gram495_run32 := by decide +kernel

private theorem box30328_22_gram495_run : box30328_22_gram493_right.bind (run row30328Orientation.signs 43 0x763063b860b880b66073865380536372b05265b05310b210321063b853b7b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230) = box30328_22_gram495_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b860b880b66073865380536372b05265b05310b210321063b853b7b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230 box30328_22_gram495_run0_eq (box30328_22_gram495_run32_eq)

def box30328_22_gram495 : Tree 12 := .close 43 0x763063b860b880b66073865380536372b05265b05310b210321063b853b7b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a072327072507230
private theorem box30328_22_gram495_checked : box30328_22_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram493_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram495_run (by decide +kernel)

def box30328_22_gram493 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (128174959840615) box30328_22_gram494 box30328_22_gram495
private theorem box30328_22_gram493_checked : box30328_22_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram492_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram493_run box30328_22_gram493_left_eq box30328_22_gram493_right_eq box30328_22_gram494_checked box30328_22_gram495_checked

private def box30328_22_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram492_right.bind (run row30328Orientation.signs 7 0xb0523120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_22_gram496_run0 : Option (Grid 12) := box30328_22_gram496_run0Rows.map Grid.ofRows
private theorem box30328_22_gram496_run0_eq : (box30328_22_gram492_right.bind (run row30328Orientation.signs 7 0xb0523120b210a0b5b0a5b0522150)) = box30328_22_gram496_run0 := by decide +kernel

private theorem box30328_22_gram496_run : box30328_22_gram492_right.bind (run row30328Orientation.signs 7 0xb0523120b210a0b5b0a5b0522150) = box30328_22_gram496_run0 :=
  box30328_22_gram496_run0_eq

private def box30328_22_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram496_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram496_left : Option (Grid 12) := box30328_22_gram496_leftRows.map Grid.ofRows
private theorem box30328_22_gram496_left_eq : splitChild? row30328Orientation.signs box30328_22_gram496_run0 0 0 0 7 (128174959840615) false = box30328_22_gram496_left := by decide +kernel

private def box30328_22_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram496_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram496_right : Option (Grid 12) := box30328_22_gram496_rightRows.map Grid.ofRows
private theorem box30328_22_gram496_right_eq : splitChild? row30328Orientation.signs box30328_22_gram496_run0 0 0 0 7 (128174959840615) true = box30328_22_gram496_right := by decide +kernel

private def box30328_22_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram496_left.bind (run row30328Orientation.signs 32 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372a0726072b05272a0b37031705310b210321053b7b0733172a051b3a032a071a5b073a372a172a072b052b271b3a072a0327071a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_22_gram497_run0 : Option (Grid 12) := box30328_22_gram497_run0Rows.map Grid.ofRows
private theorem box30328_22_gram497_run0_eq : (box30328_22_gram496_left.bind (run row30328Orientation.signs 32 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372a0726072b05272a0b37031705310b210321053b7b0733172a051b3a032a071a5b073a372a172a072b052b271b3a072a0327071a5a372a172a07272a032707120)) = box30328_22_gram497_run0 := by decide +kernel

private def box30328_22_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram497_run0.bind (run row30328Orientation.signs 28 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372))).map Grid.toRows)
private def box30328_22_gram497_run32 : Option (Grid 12) := box30328_22_gram497_run32Rows.map Grid.ofRows
private theorem box30328_22_gram497_run32_eq : (box30328_22_gram497_run0.bind (run row30328Orientation.signs 28 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372)) = box30328_22_gram497_run32 := by decide +kernel

private theorem box30328_22_gram497_run : box30328_22_gram496_left.bind (run row30328Orientation.signs 60 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372a0726072b05272a0b37031705310b210321053b7b0733172a051b3a032a071a5b073a372a172a072b052b271b3a072a0327071a5a372a172a07272a032707120) = box30328_22_gram497_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372a0726072b05272a0b37031705310b210321053b7b0733172a051b3a032a071a5b073a372a172a072b052b271b3a072a0327071a5a372a172a07272a032707120 box30328_22_gram497_run0_eq (box30328_22_gram497_run32_eq)

def box30328_22_gram497 : Tree 12 := .close 60 0x60b880b68073865363726072876286a072a063b882b68073a8538753a2538253a6728650823053103210a8b753b7b073807387536572a372a0726072b05272a0b37031705310b210321053b7b0733172a051b3a032a071a5b073a372a172a072b052b271b3a072a0327071a5a372a172a07272a032707120
private theorem box30328_22_gram497_checked : box30328_22_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram496_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram497_run (by decide +kernel)

private def box30328_22_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram496_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0317086505310321063b853b7b073317265a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a072327072507230))).map Grid.toRows)
private def box30328_22_gram498_run0 : Option (Grid 12) := box30328_22_gram498_run0Rows.map Grid.ofRows
private theorem box30328_22_gram498_run0_eq : (box30328_22_gram496_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0317086505310321063b853b7b073317265a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a072327072507230)) = box30328_22_gram498_run0 := by decide +kernel

private def box30328_22_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram498_run0.bind (run row30328Orientation.signs 5 0x7632321063b886536372))).map Grid.toRows)
private def box30328_22_gram498_run32 : Option (Grid 12) := box30328_22_gram498_run32Rows.map Grid.ofRows
private theorem box30328_22_gram498_run32_eq : (box30328_22_gram498_run0.bind (run row30328Orientation.signs 5 0x7632321063b886536372)) = box30328_22_gram498_run32 := by decide +kernel

private theorem box30328_22_gram498_run : box30328_22_gram496_right.bind (run row30328Orientation.signs 37 0x7632321063b88653637265b0317086505310321063b853b7b073317265a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a072327072507230) = box30328_22_gram498_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x7632321063b88653637265b0317086505310321063b853b7b073317265a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a072327072507230 box30328_22_gram498_run0_eq (box30328_22_gram498_run32_eq)

def box30328_22_gram498 : Tree 12 := .close 37 0x7632321063b88653637265b0317086505310321063b853b7b073317265a0b3a072a032a0865071a5a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a072327072507230
private theorem box30328_22_gram498_checked : box30328_22_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram496_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram498_run (by decide +kernel)

def box30328_22_gram496 : Tree 12 := .split 7 0xb0523120b210a0b5b0a5b0522150 0 7 (128174959840615) box30328_22_gram497 box30328_22_gram498
private theorem box30328_22_gram496_checked : box30328_22_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram492_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram496_run box30328_22_gram496_left_eq box30328_22_gram496_right_eq box30328_22_gram497_checked box30328_22_gram498_checked

def box30328_22_gram492 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (128174959840615) box30328_22_gram493 box30328_22_gram496
private theorem box30328_22_gram492_checked : box30328_22_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram491_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram492_run box30328_22_gram492_left_eq box30328_22_gram492_right_eq box30328_22_gram493_checked box30328_22_gram496_checked

private def box30328_22_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram491_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram499_run0 : Option (Grid 12) := box30328_22_gram499_run0Rows.map Grid.ofRows
private theorem box30328_22_gram499_run0_eq : (box30328_22_gram491_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_22_gram499_run0 := by decide +kernel

private theorem box30328_22_gram499_run : box30328_22_gram491_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_22_gram499_run0 :=
  box30328_22_gram499_run0_eq

private def box30328_22_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram499_run0 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram499_left : Option (Grid 12) := box30328_22_gram499_leftRows.map Grid.ofRows
private theorem box30328_22_gram499_left_eq : splitChild? row30328Orientation.signs box30328_22_gram499_run0 0 0 0 5 (128174959840615) false = box30328_22_gram499_left := by decide +kernel

private def box30328_22_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram499_run0 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram499_right : Option (Grid 12) := box30328_22_gram499_rightRows.map Grid.ofRows
private theorem box30328_22_gram499_right_eq : splitChild? row30328Orientation.signs box30328_22_gram499_run0 0 0 0 5 (128174959840615) true = box30328_22_gram499_right := by decide +kernel

private def box30328_22_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram499_left.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_22_gram500_run0 : Option (Grid 12) := box30328_22_gram500_run0Rows.map Grid.ofRows
private theorem box30328_22_gram500_run0_eq : (box30328_22_gram499_left.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150)) = box30328_22_gram500_run0 := by decide +kernel

private theorem box30328_22_gram500_run : box30328_22_gram499_left.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150) = box30328_22_gram500_run0 :=
  box30328_22_gram500_run0_eq

private def box30328_22_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram500_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram500_left : Option (Grid 12) := box30328_22_gram500_leftRows.map Grid.ofRows
private theorem box30328_22_gram500_left_eq : splitChild? row30328Orientation.signs box30328_22_gram500_run0 0 0 0 7 (128174959840615) false = box30328_22_gram500_left := by decide +kernel

private def box30328_22_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram500_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram500_right : Option (Grid 12) := box30328_22_gram500_rightRows.map Grid.ofRows
private theorem box30328_22_gram500_right_eq : splitChild? row30328Orientation.signs box30328_22_gram500_run0 0 0 0 7 (128174959840615) true = box30328_22_gram500_right := by decide +kernel

private def box30328_22_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram500_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_22_gram501_run0 : Option (Grid 12) := box30328_22_gram501_run0Rows.map Grid.ofRows
private theorem box30328_22_gram501_run0_eq : (box30328_22_gram500_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_22_gram501_run0 := by decide +kernel

private theorem box30328_22_gram501_run : box30328_22_gram500_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_22_gram501_run0 :=
  box30328_22_gram501_run0_eq

def box30328_22_gram501 : Tree 12 := .close 3 0x517071507120
private theorem box30328_22_gram501_checked : box30328_22_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram500_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram501_run (by decide +kernel)

private def box30328_22_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram500_right.bind (run row30328Orientation.signs 27 0x76536372653253705320321063b853b731b7b3a5b1a5a175a37272a086507120531053a7a07380736572a3723172a072607232707230))).map Grid.toRows)
private def box30328_22_gram502_run0 : Option (Grid 12) := box30328_22_gram502_run0Rows.map Grid.ofRows
private theorem box30328_22_gram502_run0_eq : (box30328_22_gram500_right.bind (run row30328Orientation.signs 27 0x76536372653253705320321063b853b731b7b3a5b1a5a175a37272a086507120531053a7a07380736572a3723172a072607232707230)) = box30328_22_gram502_run0 := by decide +kernel

private theorem box30328_22_gram502_run : box30328_22_gram500_right.bind (run row30328Orientation.signs 27 0x76536372653253705320321063b853b731b7b3a5b1a5a175a37272a086507120531053a7a07380736572a3723172a072607232707230) = box30328_22_gram502_run0 :=
  box30328_22_gram502_run0_eq

def box30328_22_gram502 : Tree 12 := .close 27 0x76536372653253705320321063b853b731b7b3a5b1a5a175a37272a086507120531053a7a07380736572a3723172a072607232707230
private theorem box30328_22_gram502_checked : box30328_22_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram500_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram502_run (by decide +kernel)

def box30328_22_gram500 : Tree 12 := .split 6 0x721071a5a1b7712031202150 0 7 (128174959840615) box30328_22_gram501 box30328_22_gram502
private theorem box30328_22_gram500_checked : box30328_22_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram499_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram500_run box30328_22_gram500_left_eq box30328_22_gram500_right_eq box30328_22_gram501_checked box30328_22_gram502_checked

private def box30328_22_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram499_right.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_22_gram503_run0 : Option (Grid 12) := box30328_22_gram503_run0Rows.map Grid.ofRows
private theorem box30328_22_gram503_run0_eq : (box30328_22_gram499_right.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150)) = box30328_22_gram503_run0 := by decide +kernel

private theorem box30328_22_gram503_run : box30328_22_gram499_right.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150) = box30328_22_gram503_run0 :=
  box30328_22_gram503_run0_eq

private def box30328_22_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram503_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram503_left : Option (Grid 12) := box30328_22_gram503_leftRows.map Grid.ofRows
private theorem box30328_22_gram503_left_eq : splitChild? row30328Orientation.signs box30328_22_gram503_run0 0 0 0 7 (128174959840615) false = box30328_22_gram503_left := by decide +kernel

private def box30328_22_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram503_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram503_right : Option (Grid 12) := box30328_22_gram503_rightRows.map Grid.ofRows
private theorem box30328_22_gram503_right_eq : splitChild? row30328Orientation.signs box30328_22_gram503_run0 0 0 0 7 (128174959840615) true = box30328_22_gram503_right := by decide +kernel

private def box30328_22_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram503_left.bind (run row30328Orientation.signs 32 0x865363727632653272515370715071305310321063b853b78675657272a0b3703170b310b0a7a2b5b1a5a1753172a072b052a05172a03270b2107210a1b7b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_22_gram504_run0 : Option (Grid 12) := box30328_22_gram504_run0Rows.map Grid.ofRows
private theorem box30328_22_gram504_run0_eq : (box30328_22_gram503_left.bind (run row30328Orientation.signs 32 0x865363727632653272515370715071305310321063b853b78675657272a0b3703170b310b0a7a2b5b1a5a1753172a072b052a05172a03270b2107210a1b7b0a771a5a172a07272a07120)) = box30328_22_gram504_run0 := by decide +kernel

private def box30328_22_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram504_run0.bind (run row30328Orientation.signs 5 0x86536372763265327251))).map Grid.toRows)
private def box30328_22_gram504_run32 : Option (Grid 12) := box30328_22_gram504_run32Rows.map Grid.ofRows
private theorem box30328_22_gram504_run32_eq : (box30328_22_gram504_run0.bind (run row30328Orientation.signs 5 0x86536372763265327251)) = box30328_22_gram504_run32 := by decide +kernel

private theorem box30328_22_gram504_run : box30328_22_gram503_left.bind (run row30328Orientation.signs 37 0x865363727632653272515370715071305310321063b853b78675657272a0b3703170b310b0a7a2b5b1a5a1753172a072b052a05172a03270b2107210a1b7b0a771a5a172a07272a07120) = box30328_22_gram504_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x865363727632653272515370715071305310321063b853b78675657272a0b3703170b310b0a7a2b5b1a5a1753172a072b052a05172a03270b2107210a1b7b0a771a5a172a07272a07120 box30328_22_gram504_run0_eq (box30328_22_gram504_run32_eq)

def box30328_22_gram504 : Tree 12 := .close 37 0x865363727632653272515370715071305310321063b853b78675657272a0b3703170b310b0a7a2b5b1a5a1753172a072b052a05172a03270b2107210a1b7b0a771a5a172a07272a07120
private theorem box30328_22_gram504_checked : box30328_22_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram503_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram504_run (by decide +kernel)

private def box30328_22_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram503_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_22_gram505_run0 : Option (Grid 12) := box30328_22_gram505_run0Rows.map Grid.ofRows
private theorem box30328_22_gram505_run0_eq : (box30328_22_gram503_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230)) = box30328_22_gram505_run0 := by decide +kernel

private def box30328_22_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram505_run0.bind (run row30328Orientation.signs 10 0x763063b8b3a586536572a3726372607272a032a0))).map Grid.toRows)
private def box30328_22_gram505_run32 : Option (Grid 12) := box30328_22_gram505_run32Rows.map Grid.ofRows
private theorem box30328_22_gram505_run32_eq : (box30328_22_gram505_run0.bind (run row30328Orientation.signs 10 0x763063b8b3a586536572a3726372607272a032a0)) = box30328_22_gram505_run32 := by decide +kernel

private theorem box30328_22_gram505_run : box30328_22_gram503_right.bind (run row30328Orientation.signs 42 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230) = box30328_22_gram505_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230 box30328_22_gram505_run0_eq (box30328_22_gram505_run32_eq)

def box30328_22_gram505 : Tree 12 := .close 42 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7a2b5b3a5b1a571a5b275a175a372a172a072607272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230
private theorem box30328_22_gram505_checked : box30328_22_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram503_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram505_run (by decide +kernel)

def box30328_22_gram503 : Tree 12 := .split 8 0x71a5a1b772a071203120a0b5b0522150 0 7 (128174959840615) box30328_22_gram504 box30328_22_gram505
private theorem box30328_22_gram503_checked : box30328_22_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram499_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram503_run box30328_22_gram503_left_eq box30328_22_gram503_right_eq box30328_22_gram504_checked box30328_22_gram505_checked

def box30328_22_gram499 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (128174959840615) box30328_22_gram500 box30328_22_gram503
private theorem box30328_22_gram499_checked : box30328_22_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram491_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram499_run box30328_22_gram499_left_eq box30328_22_gram499_right_eq box30328_22_gram500_checked box30328_22_gram503_checked

def box30328_22_gram491 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram492 box30328_22_gram499
private theorem box30328_22_gram491_checked : box30328_22_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram490_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram491_run box30328_22_gram491_left_eq box30328_22_gram491_right_eq box30328_22_gram492_checked box30328_22_gram499_checked

private def box30328_22_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram490_right.bind (run row30328Orientation.signs 10 0xa07272a06372a07272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_22_gram506_run0 : Option (Grid 12) := box30328_22_gram506_run0Rows.map Grid.ofRows
private theorem box30328_22_gram506_run0_eq : (box30328_22_gram490_right.bind (run row30328Orientation.signs 10 0xa07272a06372a07272a6a0738073a67232707230)) = box30328_22_gram506_run0 := by decide +kernel

private theorem box30328_22_gram506_run : box30328_22_gram490_right.bind (run row30328Orientation.signs 10 0xa07272a06372a07272a6a0738073a67232707230) = box30328_22_gram506_run0 :=
  box30328_22_gram506_run0_eq

private def box30328_22_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram506_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram506_left : Option (Grid 12) := box30328_22_gram506_leftRows.map Grid.ofRows
private theorem box30328_22_gram506_left_eq : splitChild? row30328Orientation.signs box30328_22_gram506_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram506_left := by decide +kernel

private def box30328_22_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram506_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram506_right : Option (Grid 12) := box30328_22_gram506_rightRows.map Grid.ofRows
private theorem box30328_22_gram506_right_eq : splitChild? row30328Orientation.signs box30328_22_gram506_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram506_right := by decide +kernel

private def box30328_22_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram506_left.bind (run row30328Orientation.signs 32 0x70636370763063b88653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a0327063b8a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_22_gram507_run0 : Option (Grid 12) := box30328_22_gram507_run0Rows.map Grid.ofRows
private theorem box30328_22_gram507_run0_eq : (box30328_22_gram506_left.bind (run row30328Orientation.signs 32 0x70636370763063b88653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a0327063b8a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572)) = box30328_22_gram507_run0 := by decide +kernel

private def box30328_22_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram507_run0.bind (run row30328Orientation.signs 10 0x70636370763063b88653b3a06370865065205320))).map Grid.toRows)
private def box30328_22_gram507_run32 : Option (Grid 12) := box30328_22_gram507_run32Rows.map Grid.ofRows
private theorem box30328_22_gram507_run32_eq : (box30328_22_gram507_run0.bind (run row30328Orientation.signs 10 0x70636370763063b88653b3a06370865065205320)) = box30328_22_gram507_run32 := by decide +kernel

private theorem box30328_22_gram507_run : box30328_22_gram506_left.bind (run row30328Orientation.signs 42 0x70636370763063b88653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a0327063b8a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572) = box30328_22_gram507_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x70636370763063b88653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a0327063b8a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572 box30328_22_gram507_run0_eq (box30328_22_gram507_run32_eq)

def box30328_22_gram507 : Tree 12 := .close 42 0x70636370763063b88653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a0327063b8a0b56572a372b052b3a0b2a072a08650a0b5a372b052605272a03270b210b2a7b0a7b0a5ba756572
private theorem box30328_22_gram507_checked : box30328_22_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram506_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram507_run (by decide +kernel)

private def box30328_22_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram506_right.bind (run row30328Orientation.signs 30 0x763063b8b387867587658730652060738052823063b882b6b3a08650b0a58073a372a072b0526052327065a7b3a7b2a7b2a687b5ba75a672657272a0))).map Grid.toRows)
private def box30328_22_gram508_run0 : Option (Grid 12) := box30328_22_gram508_run0Rows.map Grid.ofRows
private theorem box30328_22_gram508_run0_eq : (box30328_22_gram506_right.bind (run row30328Orientation.signs 30 0x763063b8b387867587658730652060738052823063b882b6b3a08650b0a58073a372a072b0526052327065a7b3a7b2a7b2a687b5ba75a672657272a0)) = box30328_22_gram508_run0 := by decide +kernel

private theorem box30328_22_gram508_run : box30328_22_gram506_right.bind (run row30328Orientation.signs 30 0x763063b8b387867587658730652060738052823063b882b6b3a08650b0a58073a372a072b0526052327065a7b3a7b2a7b2a687b5ba75a672657272a0) = box30328_22_gram508_run0 :=
  box30328_22_gram508_run0_eq

def box30328_22_gram508 : Tree 12 := .close 30 0x763063b8b387867587658730652060738052823063b882b6b3a08650b0a58073a372a072b0526052327065a7b3a7b2a7b2a687b5ba75a672657272a0
private theorem box30328_22_gram508_checked : box30328_22_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram506_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram508_run (by decide +kernel)

def box30328_22_gram506 : Tree 12 := .split 10 0xa07272a06372a07272a6a0738073a67232707230 5 7 (-145365376474197) box30328_22_gram507 box30328_22_gram508
private theorem box30328_22_gram506_checked : box30328_22_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram490_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram506_run box30328_22_gram506_left_eq box30328_22_gram506_right_eq box30328_22_gram507_checked box30328_22_gram508_checked

def box30328_22_gram490 : Tree 12 := .split 1 0x2150 0 7 (139583736444561) box30328_22_gram491 box30328_22_gram506
theorem box30328_22_gram490_checked : box30328_22_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram489_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram490_run box30328_22_gram490_left_eq box30328_22_gram490_right_eq box30328_22_gram491_checked box30328_22_gram506_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
